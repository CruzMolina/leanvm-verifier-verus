//! Independent Formal Verification of `leanEthereum/leanVM`'s Rust Verifier (`crates/verifier`)
//! in Verus (Z3/SMT backend, zero Lean 4 kernel overlap).
//!
//! Covers all 13 modules (`error`, `field`, `hash`, `merkle`, `multilinear`, `ring_switch`,
//! `transcript`, `da`, `bytecode`, `keccak`, `whir`, `layout`, `bus`, and top-level `lib.rs`)
//! with `#![forbid(unsafe_code)]`, zero `admit()`, zero `assume()`, and zero `external_body`,
//! plus end-to-end machine-checked `<==>` functional refinement against `protocol_spec.rs`.

#![forbid(unsafe_code)]

pub mod bus;
pub mod bytecode;
pub mod da;
pub mod error;
pub mod field;
pub mod hash;
pub mod keccak;
pub mod layout;
pub mod merkle;
pub mod multilinear;
pub mod protocol_spec;
pub mod ring_switch;
pub mod transcript;
pub mod whir;

pub use bus::{N_TREES as N_BUS_TREES, bus_grinding_bits};
pub use bytecode::Bytecode;
pub use error::VerifierError;
pub use field::{E, K};
pub use hash::Digest;
pub use layout::{
    MAX_LOG_BYTECODE, MAX_LOG_MEMORY, MAX_STACKED_LOG, MAX_TABLE_LOG, MIN_LOG_MEMORY, MIN_STACKED_LOG, TAG,
    min_execution_stacked_log,
};
pub use merkle::MerklePath;
pub use multilinear::stack_offsets;
pub use transcript::{RATE_SCALARS, Read, SECURITY_BITS, grinding_bits};
pub use whir::{
    BATCH_GRINDING_BITS, FOLD_GRINDING_BITS, INITIAL_FOLDING_FACTOR, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE,
    OOD_GRINDING_BITS, QUERY_GRINDING_BITS, RESIDUAL_MAX_LOG, RS_DOMAIN_INITIAL_REDUCTION_FACTOR,
    RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, SUBSEQUENT_FOLDING_FACTOR, Subspace, WhirConfig, derive_config,
    subspace_roots, whir_queries_vec,
};

use vstd::prelude::*;
use crate::bus::{
    ColumnClaim, N_TREES, bus_result_matches_spec, table_sumcheck, verify_bus_balance,
};
use crate::error::require;
use crate::field::{e_zero, pow2, powers};
use crate::hash::{ROUNDS, STATE_LANES, u64_to_le_seq, write_u64_le};
use crate::keccak::{KeccakShape, verify_keccak};
use crate::layout::{
    GLOBAL_COLUMN_BASES, KECCAK_MIN_STEPS_LOG, KECCAK_OUT, Layout, MEMORY_0, MEMORY_1, N_TABLES,
    OP_KECCAK, QKECCAK, TABLE_WIDTHS, build_layout, committed_lanes, layout_matches_spec,
    placement_spec_view,
};
use crate::multilinear::{
    Placement, dot, dot_spec, lemma_pow2_add_ml, lemma_pow2_mono, lemma_pow2_u64_shift,
    mle_eval_spec, multilinear_eval_k,
};
use crate::protocol_spec::{
    SpecColumnClaim, SpecKeccakShape, SpecLayout, SpecStackClaim, SpecStackWeight, SpecState,
    lemma_spec_powers_eq, spec_build_layout, spec_collect_table_claims, spec_column_claim_on_stack,
    spec_committed_lanes, spec_digest_from_halves, spec_digest_halves, spec_fiat_shamir_iv,
    spec_filter_map_on_stack, spec_form_zero, spec_global_column_base, spec_grinding_bits,
    spec_keccak_slot_bits, spec_lift_k, spec_powers, spec_read_ood, spec_read_scalars,
    spec_ring_switch, spec_sample, spec_samples, spec_sponge_init, spec_table_sumcheck,
    spec_verify_bus_balance, spec_verify_execution, spec_verify_keccak, spec_verify_keccak_batch,
    spec_verify_stacked_opening, spec_verify_whir,
};
use crate::ring_switch::ring_switch_transcript;
use crate::transcript::Transcript;
use crate::whir::{StackClaim, StackClaimWeight, read_ood_point, verify_whir};

verus! {

/// The stacked opening's batching is accounted for up to this many claims, the ring-switched one included.
pub const MAX_STACKED_CLAIMS: usize = 512;

pub open spec fn column_claims_view(cs: Seq<ColumnClaim>) -> Seq<SpecColumnClaim> {
    Seq::new(cs.len(), |i: int| cs[i].spec_view())
}

pub open spec fn stack_claims_view(cs: Seq<StackClaim>) -> Seq<SpecStackClaim> {
    Seq::new(cs.len(), |i: int| cs[i].spec_view())
}

pub open spec fn table_evals_view(evals: Seq<(Vec<E>, Vec<E>)>) -> Seq<(Seq<E>, Seq<E>)> {
    Seq::new(evals.len(), |i: int| (evals[i].0@, evals[i].1@))
}

proof fn lemma_words_le_bytes_eq(words: Seq<u64>)
    ensures
        Seq::new(8 * words.len(), |i: int| crate::hash::u64_to_le_byte_spec(words[i / 8], (i % 8) as nat))
            =~= crate::protocol_spec::spec_words_le_bytes(words),
    decreases words.len(),
{
    let lhs = Seq::new(8 * words.len(), |i: int| crate::hash::u64_to_le_byte_spec(words[i / 8], (i % 8) as nat));
    let rhs = crate::protocol_spec::spec_words_le_bytes(words);
    if words.len() > 0 {
        let prefix = words.subrange(0, words.len() - 1);
        lemma_words_le_bytes_eq(prefix);
        let p_lhs = Seq::new(8 * prefix.len(), |i: int| crate::hash::u64_to_le_byte_spec(prefix[i / 8], (i % 8) as nat));
        let last_bs = u64_to_le_seq(words[words.len() - 1]);
        assert(rhs =~= p_lhs + last_bs);
        assert(lhs.len() == rhs.len());
        assert forall|i: int| 0 <= i < lhs.len() implies lhs[i] == rhs[i] by {
            if i < 8 * prefix.len() {
                assert(i / 8 < prefix.len());
                assert(prefix[i / 8] == words[i / 8]);
                assert(rhs[i] == p_lhs[i]);
            } else {
                let k = i - 8 * prefix.len();
                assert(0 <= k < 8);
                assert(i / 8 == words.len() - 1 && i % 8 == k);
                assert(rhs[i] == last_bs[k]);
            }
        };
    }
}

proof fn lemma_bytecode_fiat_shamir_iv_eq_spec(bytecode: &Bytecode)
    requires
        bytecode.wf(),
    ensures
        bytecode.fiat_shamir_iv.0@ == spec_fiat_shamir_iv(bytecode.raw_words_spec()),
{
    assert(crate::bytecode::TAG@ =~= crate::protocol_spec::spec_version_tag());
    lemma_words_le_bytes_eq(bytecode.raw_words@);
    assert(crate::bytecode::bytecode_iv_preimage_spec(bytecode.raw_words@) =~=
        crate::protocol_spec::spec_version_tag() + crate::protocol_spec::spec_words_le_bytes(bytecode.raw_words@));
}

proof fn lemma_spec_filter_map_snoc(xs: Seq<SpecColumnClaim>, x: SpecColumnClaim, sl: SpecLayout)
    ensures
        spec_filter_map_on_stack(xs.push(x), sl) =~=
            spec_filter_map_on_stack(xs, sl) + match spec_column_claim_on_stack(x, sl) {
                Some(sc) => seq![sc],
                None => Seq::empty(),
            },
    decreases xs.len(),
{
    reveal_with_fuel(spec_filter_map_on_stack, 2);
    let p = xs.push(x);
    if xs.len() == 0 {
        assert(p =~= seq![x]);
        assert(p.subrange(1, p.len() as int) =~= Seq::<SpecColumnClaim>::empty());
    } else {
        let xs_tail = xs.subrange(1, xs.len() as int);
        assert(p[0] == xs[0]);
        assert(p.subrange(1, p.len() as int) =~= xs_tail.push(x));
        lemma_spec_filter_map_snoc(xs_tail, x, sl);
    }
}

/// Discharge every claim on the committed stack in one WHIR opening.
fn verify_stacked_opening(
    transcript: &mut Transcript,
    root: Digest,
    stack_log: usize,
    lanes: usize,
    log_inv_rate: usize,
    claims: &[StackClaim],
) -> (res: Result<(), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        lanes <= 64,
        forall|i: int| 0 <= i < claims@.len() ==> (#[trigger] claims@[i]).wf(stack_log),
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> final(transcript).sponge.ground is None,
        old(transcript).checked ==> (
            match spec_verify_stacked_opening(
                root.0@,
                stack_log as nat,
                lanes as nat,
                log_inv_rate as nat,
                stack_claims_view(claims@),
                old(transcript).spec_state(),
            ) {
                None => res is Err,
                Some(exp_st) => res is Ok && final(transcript).spec_state() == exp_st,
            }
        ),
{
    proof { reveal(spec_verify_stacked_opening); }
    require(claims.len() <= MAX_STACKED_CLAIMS, VerifierError::StackedClaims)?;
    let mut values: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < claims.len()
        invariant
            0 <= i <= claims.len(),
            values.len() == i,
            forall|k: int| 0 <= k < i ==> values@[k] == claims@[k].value,
        decreases claims.len() - i,
    {
        values.push(claims[i].value);
        i = i + 1;
    }
    let chal = transcript.sample();
    let scales = powers(chal, claims.len());
    let target = dot(scales.as_slice(), values.as_slice());
    proof {
        lemma_spec_powers_eq(chal, claims.len() as nat);
        assert(scales@ =~= spec_powers(chal, claims.len() as nat));
        assert(values@ =~= Seq::new(stack_claims_view(claims@).len(), |k: int| stack_claims_view(claims@)[k].value));
    }
    verify_whir(
        transcript,
        stack_log,
        lanes,
        log_inv_rate,
        target,
        root,
        claims,
        scales.as_slice(),
    )
}

/// An OOD sample, read right after its commitment: a grind of `bits`, a point `z` of `vars`
/// committed variables, then the committed multilinear value at `z`.
fn read_ood(transcript: &mut Transcript, vars: usize, bits: u32) -> (res: Result<StackClaim, VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        vars >= 1,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().wf(vars)
        ),
        old(transcript).checked ==> (
            match spec_read_ood(vars as nat, bits as nat, old(transcript).spec_state()) {
                None => res is Err,
                Some((exp_z, exp_v, exp_st)) =>
                    res is Ok &&
                    res.unwrap().spec_view() == (SpecStackClaim {
                        weight: SpecStackWeight::Eq { point: exp_z },
                        value: exp_v,
                    }) &&
                    final(transcript).spec_state() == exp_st,
            }
        ),
{
    let (z, value) = read_ood_point(transcript, vars, bits)?;
    Ok(StackClaim {
        weight: StackClaimWeight::Eq { point: z },
        value,
    })
}

/// What a walk of the proof leaves behind, for a prover that proves this verification in turn.
pub struct Summary {
    pub log_memory: usize,
    pub table_rows: Vec<u64>,
    pub log_inv_rate: usize,
    pub bytecode_point: Vec<E>,
    pub keccak_scalars_start: usize,
    pub keccak_scalars_end: usize,
    pub read: Read,
}

fn build_keccak_batch_statement(log_steps: usize, depth: usize, log_inv_rate: usize) -> (out: [u8; 32])
    ensures
        out@ == u64_to_le_seq(log_steps as u64)
            + u64_to_le_seq(depth as u64)
            + u64_to_le_seq(log_inv_rate as u64)
            + u64_to_le_seq(0u64),
{
    let mut statement: [u8; 32] = [0u8; 32];
    let b0 = write_u64_le(log_steps as u64);
    let b1 = write_u64_le(depth as u64);
    let b2 = write_u64_le(log_inv_rate as u64);
    let mut bi: usize = 0;
    while bi < 8
        invariant
            0 <= bi <= 8,
            b0@ == u64_to_le_seq(log_steps as u64),
            b1@ == u64_to_le_seq(depth as u64),
            b2@ == u64_to_le_seq(log_inv_rate as u64),
            forall|k: int| 0 <= k < bi ==> (
                statement@[k] == b0@[k] &&
                statement@[8 + k] == b1@[k] &&
                statement@[16 + k] == b2@[k]
            ),
            forall|k: int| 24 <= k < 32 ==> statement@[k] == 0u8,
        decreases 8 - bi,
    {
        statement[bi] = b0[bi];
        statement[8 + bi] = b1[bi];
        statement[16 + bi] = b2[bi];
        bi = bi + 1;
    }
    proof {
        let z = u64_to_le_seq(0u64);
        assert forall|k: int| 0 <= k < 8 implies z[k] == 0u8 by {
            let s = (8 * k) as u64;
            assert(((0u64 >> s) & 0xFFu64) as u8 == 0u8) by (bit_vector);
        };
        let exp = b0@ + b1@ + b2@ + z;
        assert(statement@.len() == exp.len());
        assert forall|i: int| 0 <= i < 32 implies statement@[i] == exp[i] by {
            if i < 8 {}
            else if i < 16 { assert(statement@[8 + (i - 8)] == b1@[i - 8]); }
            else if i < 24 { assert(statement@[16 + (i - 16)] == b2@[i - 16]); }
            else { assert(z[i - 24] == 0u8); }
        };
        assert(statement@ =~= exp);
    }
    statement
}

/// Verify a standalone batch of `2^log_steps` Keccak permutations, committing a state every `depth` rounds.
/// Proven panic-free AND exact `<==>` functional refinement of `spec_verify_keccak_batch`!
#[verifier::rlimit(20)]
pub fn verify_keccak_batch(
    fiat_shamir_iv: &[u8; 32],
    log_steps: usize,
    depth: usize,
    log_inv_rate: usize,
    proof: &[u8],
) -> (res: Result<(), VerifierError>)
    ensures
        res is Ok <==> spec_verify_keccak_batch(
            fiat_shamir_iv@,
            log_steps as nat,
            depth as nat,
            log_inv_rate as nat,
            proof@,
        ),
{
    proof { reveal(spec_verify_keccak_batch); }
    require(
        log_steps >= KECCAK_MIN_STEPS_LOG && log_steps <= MAX_STACKED_LOG && depth > 0 && depth <= ROUNDS && ROUNDS % depth == 0,
        VerifierError::CommittedSize,
    )?;
    let shape = KeccakShape { log_steps, depth };
    let sb = shape.slot_bits();
    let stack_log = log_steps + sb;
    require(
        stack_log >= MIN_STACKED_LOG && stack_log <= MAX_STACKED_LOG,
        VerifierError::CommittedSize,
    )?;
    let statement = build_keccak_batch_statement(log_steps, depth, log_inv_rate);
    let mut transcript = Transcript::new(proof, Digest(*fiat_shamir_iv), Digest(statement), true);
    let halves = transcript.next_scalars(2)?;
    let root = Digest::from_halves(halves[0], halves[1]);
    proof {
        assert(root.0@ =~= spec_digest_from_halves(halves@[0], halves@[1]));
    }
    let ood = read_ood(&mut transcript, stack_log, OOD_GRINDING_BITS)?;
    transcript.grind_check(grinding_bits(log_steps as u128))?;
    let instance = transcript.samples(log_steps);
    let output = transcript.next_scalars(STATE_LANES)?;
    let openings = verify_keccak(&mut transcript, shape, instance.as_slice(), output.as_slice())?;
    let (in_point, slices) = openings.inputs;
    let (rs_target, rs_coeffs) = ring_switch_transcript(slices.as_slice(), BATCH_GRINDING_BITS, &mut transcript)?;
    let mut claims: Vec<StackClaim> = Vec::new();
    let rs_claim = StackClaim {
        weight: StackClaimWeight::RingSwitch {
            point: in_point,
            coefficients: rs_coeffs,
        },
        value: rs_target,
    };
    let ghost rs_view = rs_claim.spec_view();
    claims.push(rs_claim);
    let ghost out_claims_spec: Seq<SpecStackClaim> = match openings.spec_view().output_claim {
        Some((out_point, word)) => seq![SpecStackClaim {
            weight: SpecStackWeight::Eq { point: out_point },
            value: word,
        }],
        None => Seq::empty(),
    };
    match openings.outputs {
        Some((out_point, word)) => {
            claims.push(StackClaim {
                weight: StackClaimWeight::Eq { point: out_point },
                value: word,
            });
        }
        None => {}
    }
    let ghost ood_view = ood.spec_view();
    claims.push(ood);
    let states: u64 = (STATE_LANES * shape.segments()) as u64;
    proof {
        assert(stack_claims_view(claims@) =~= seq![rs_view] + out_claims_spec + seq![ood_view]);
        lemma_pow2_u64_shift(log_steps as nat);
        lemma_pow2_u64_shift(sb as nat);
        lemma_pow2_add_ml(log_steps as nat, sb as nat);
        lemma_pow2_u64_shift(stack_log as nat);
        assert((states as nat) <= pow2(sb as nat));
        assert((states as nat) * pow2(log_steps as nat) <= pow2(stack_log as nat)) by (nonlinear_arith)
            requires (states as nat) <= pow2(sb as nat), pow2(stack_log as nat) == pow2(log_steps as nat) * pow2(sb as nat);
        assert(((states << (log_steps as u64)) as nat) == (states as nat) * pow2(log_steps as nat)) by {
            // `states <= 600` and `log_steps <= 25` (since `log_steps + sb <= 30` and `sb >= 5`), so no u64 overflow:
            lemma_pow2_mono(log_steps as nat, 25);
            lemma_pow2_u64_shift(25);
            assert((1u64 << 25u64) == 33_554_432u64) by (bit_vector);
            let ls = log_steps as u64;
            let p2: u64 = 1u64 << ls;
            assert((states << ls) == mul(states, p2)) by (bit_vector)
                requires states <= 600u64, ls <= 25u64, p2 == (1u64 << ls);
        };
    }
    let lanes = committed_lanes(states << (log_steps as u64), stack_log);
    verify_stacked_opening(&mut transcript, root, stack_log, lanes, log_inv_rate, claims.as_slice())?;
    let _read = transcript.finish()?;
    Ok(())
}

fn parse_announced_header(
    transcript: &mut Transcript,
) -> (res: Result<(u64, Vec<u64>, u64), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().1.len() == N_TABLES &&
            res.unwrap().2 >= (MIN_LOG_INV_RATE as u64) &&
            res.unwrap().2 <= (MAX_LOG_INV_RATE as u64)
        ),
        match spec_read_scalars(old(transcript).spec_state(), 2 + (N_TABLES as nat)) {
            None => res is Err,
            Some((announced, st1)) => {
                let high_ok = forall|i: int| 0 <= i < announced.len() ==> announced[i].c1 == 0u64;
                let log_inv = announced[(1 + N_TABLES) as int].c0 as nat;
                let rate_ok = (MIN_LOG_INV_RATE as nat) <= log_inv && log_inv <= (MAX_LOG_INV_RATE as nat);
                if !(high_ok && rate_ok) {
                    res is Err
                } else {
                    res is Ok &&
                    final(transcript).spec_state() == st1 &&
                    res.unwrap().0 == announced[0].c0 &&
                    res.unwrap().2 == announced[(1 + N_TABLES) as int].c0 &&
                    Seq::new(N_TABLES as nat, |i: int| res.unwrap().1@[i] as nat) ==
                        Seq::new(N_TABLES as nat, |i: int| announced[1 + i].c0 as nat)
                }
            }
        },
{
    let announced = transcript.next_scalars(2 + N_TABLES)?;
    let mut high_zero = true;
    let mut ai: usize = 0;
    while ai < announced.len()
        invariant
            0 <= ai <= announced.len() == 2 + N_TABLES,
            high_zero <==> forall|k: int| 0 <= k < ai ==> announced@[k].c1 == 0u64,
        decreases announced.len() - ai,
    {
        if announced[ai].c1 != 0 {
            high_zero = false;
        }
        ai = ai + 1;
    }
    require(high_zero, VerifierError::AnnouncedHighLimb)?;
    let log_memory = announced[0].c0;
    let mut table_rows: Vec<u64> = Vec::new();
    let mut ti: usize = 0;
    while ti < N_TABLES
        invariant
            0 <= ti <= N_TABLES,
            announced.len() == 2 + N_TABLES,
            table_rows.len() == ti,
            forall|k: int| 0 <= k < ti ==> table_rows@[k] == announced@[1 + k].c0,
        decreases N_TABLES - ti,
    {
        table_rows.push(announced[1 + ti].c0);
        ti = ti + 1;
    }
    let log_inverse_rate = announced[1 + N_TABLES].c0;
    require(
        log_inverse_rate >= (MIN_LOG_INV_RATE as u64) && log_inverse_rate <= (MAX_LOG_INV_RATE as u64),
        VerifierError::PcsInverseRate,
    )?;
    proof {
        assert(Seq::new(N_TABLES as nat, |i: int| table_rows@[i] as nat) =~=
            Seq::new(N_TABLES as nat, |i: int| announced@[1 + i].c0 as nat));
    }
    Ok((log_memory, table_rows, log_inverse_rate))
}

fn append_table_claims(
    claims: &mut Vec<ColumnClaim>,
    evaluations: &[(Vec<E>, Vec<E>)],
    layout: &Layout,
)
    requires
        layout.wf(),
        evaluations.len() == N_TABLES,
        forall|k: int| 0 <= k < N_TABLES ==> (
            evaluations@[k].0.len() == layout.table_log_heights@[k] &&
            evaluations@[k].1.len() == TABLE_WIDTHS[k]
        ),
        forall|i: int| 0 <= i < old(claims)@.len() ==> old(claims)@[i].wf(layout),
    ensures
        forall|i: int| 0 <= i < final(claims)@.len() ==> final(claims)@[i].wf(layout),
        column_claims_view(final(claims)@) ==
            column_claims_view(old(claims)@) + spec_collect_table_claims(table_evals_view(evaluations@), 0),
{
    let ghost init_view = column_claims_view(claims@);
    let ghost evals_view = table_evals_view(evaluations@);
    let mut tab: usize = 0;
    proof {
        assert(init_view + spec_collect_table_claims(evals_view, 0) =~=
            column_claims_view(claims@) + spec_collect_table_claims(evals_view, 0));
    }
    while tab < N_TABLES
        invariant
            0 <= tab <= N_TABLES,
            layout.wf(),
            evaluations.len() == N_TABLES,
            evals_view == table_evals_view(evaluations@),
            forall|k: int| 0 <= k < N_TABLES ==> (
                evaluations@[k].0.len() == layout.table_log_heights@[k] &&
                evaluations@[k].1.len() == TABLE_WIDTHS[k]
            ),
            forall|i: int| 0 <= i < claims@.len() ==> claims@[i].wf(layout),
            init_view + spec_collect_table_claims(evals_view, 0) ==
                column_claims_view(claims@) + spec_collect_table_claims(evals_view, tab as nat),
        decreases N_TABLES - tab,
    {
        let base = GLOBAL_COLUMN_BASES[tab];
        let pt = &evaluations[tab].0;
        let vals = &evaluations[tab].1;
        let ghost before_tab_view = column_claims_view(claims@);
        let ghost here_spec = Seq::new(vals.len() as nat, |loc: int| SpecColumnClaim {
            column: (base as nat) + (loc as nat),
            point: pt@,
            value: vals@[loc],
        });
        proof {
            assert(base as nat == spec_global_column_base(tab as nat));
            assert(spec_collect_table_claims(evals_view, tab as nat) =~=
                here_spec + spec_collect_table_claims(evals_view, (tab + 1) as nat));
        }
        let mut loc: usize = 0;
        while loc < vals.len()
            invariant
                0 <= loc <= vals.len() == TABLE_WIDTHS[tab as int],
                tab < N_TABLES,
                base == GLOBAL_COLUMN_BASES[tab as int],
                pt.len() == layout.table_log_heights@[tab as int],
                layout.wf(),
                here_spec == Seq::new(vals.len() as nat, |l: int| SpecColumnClaim {
                    column: (base as nat) + (l as nat),
                    point: pt@,
                    value: vals@[l],
                }),
                forall|i: int| 0 <= i < claims@.len() ==> claims@[i].wf(layout),
                column_claims_view(claims@) == before_tab_view + here_spec.subrange(0, loc as int),
            decreases vals.len() - loc,
        {
            let mut pt_copy: Vec<E> = Vec::new();
            let mut pi: usize = 0;
            while pi < pt.len()
                invariant
                    0 <= pi <= pt.len(),
                    pt_copy.len() == pi,
                    pt_copy@ == pt@.subrange(0, pi as int),
                decreases pt.len() - pi,
            {
                pt_copy.push(pt[pi]);
                pi = pi + 1;
            }
            proof {
                assert(pt_copy@ =~= pt@);
            }
            let c = ColumnClaim {
                column: base + loc,
                point: pt_copy,
                value: vals[loc],
            };
            let ghost prev_view = column_claims_view(claims@);
            claims.push(c);
            proof {
                assert(column_claims_view(claims@) =~= prev_view.push(here_spec[loc as int]));
                assert(here_spec.subrange(0, (loc + 1) as int) =~= here_spec.subrange(0, loc as int).push(here_spec[loc as int]));
                assert(column_claims_view(claims@) =~= before_tab_view + here_spec.subrange(0, (loc + 1) as int));
            }
            loc = loc + 1;
        }
        proof {
            assert(here_spec.subrange(0, vals.len() as int) =~= here_spec);
            assert(before_tab_view + (here_spec + spec_collect_table_claims(evals_view, (tab + 1) as nat)) =~=
                (before_tab_view + here_spec) + spec_collect_table_claims(evals_view, (tab + 1) as nat));
        }
        tab = tab + 1;
    }
    proof {
        assert(column_claims_view(claims@) + Seq::<SpecColumnClaim>::empty() =~= column_claims_view(claims@));
    }
}

fn append_public_input_claims(
    claims: &mut Vec<ColumnClaim>,
    transcript: &mut Transcript,
    pub_digest: Digest,
    layout: &Layout,
) -> (res: Result<(), VerifierError>)
    requires
        layout.wf(),
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        forall|i: int| 0 <= i < old(claims)@.len() ==> old(claims)@[i].wf(layout),
    ensures
        res is Ok,
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        final(transcript).sponge.ground is None,
        forall|i: int| 0 <= i < final(claims)@.len() ==> final(claims)@[i].wf(layout),
        ({
            let (pub_chal, st1) = spec_sample(old(transcript).spec_state());
            let (first, second) = spec_digest_halves(pub_digest.0@);
            let pub_pt = seq![pub_chal] + Seq::new((layout.log_memory - 1) as nat, |_i: int| e_zero());
            let val0 = mle_eval_spec(seq![E { c0: first.c0, c1: 0 }, E { c0: second.c0, c1: 0 }], seq![pub_chal]);
            let val1 = mle_eval_spec(seq![E { c0: first.c1, c1: 0 }, E { c0: second.c1, c1: 0 }], seq![pub_chal]);
            let pub_claims = seq![
                SpecColumnClaim { column: MEMORY_0 as nat, point: pub_pt, value: val0 },
                SpecColumnClaim { column: MEMORY_1 as nat, point: pub_pt, value: val1 },
            ];
            final(transcript).spec_state() == st1 &&
            column_claims_view(final(claims)@) == column_claims_view(old(claims)@) + pub_claims
        }),
{
    let public_challenge = transcript.sample();
    let (first, second) = pub_digest.halves();
    let mem_vars = layout.log_memory;
    let mut public_point0: Vec<E> = Vec::new();
    let mut public_point1: Vec<E> = Vec::new();
    public_point0.push(public_challenge);
    public_point1.push(public_challenge);
    let mut pvi: usize = 1;
    while pvi < mem_vars
        invariant
            1 <= pvi <= mem_vars == layout.log_memory,
            public_point0.len() == pvi,
            public_point1.len() == pvi,
            public_point0@ == seq![public_challenge] + Seq::new((pvi - 1) as nat, |_i: int| e_zero()),
            public_point1@ == seq![public_challenge] + Seq::new((pvi - 1) as nat, |_i: int| e_zero()),
        decreases mem_vars - pvi,
    {
        public_point0.push(E::ZERO);
        public_point1.push(E::ZERO);
        proof {
            assert(public_point0@ =~= seq![public_challenge] + Seq::new(pvi as nat, |_i: int| e_zero()));
            assert(public_point1@ =~= seq![public_challenge] + Seq::new(pvi as nat, |_i: int| e_zero()));
        }
        pvi = pvi + 1;
    }
    let ch_arr: [E; 1] = [public_challenge];
    let pair0: [K; 2] = [K(first.c0), K(second.c0)];
    let pair1: [K; 2] = [K(first.c1), K(second.c1)];
    proof {
        reveal_with_fuel(pow2, 2);
        assert(pow2(1) == 2);
        assert(ch_arr@ =~= seq![public_challenge]);
        assert(Seq::new(pair0@.len(), |i: int| E { c0: pair0@[i].0, c1: 0u64 }) =~=
            seq![E { c0: first.c0, c1: 0u64 }, E { c0: second.c0, c1: 0u64 }]);
        assert(Seq::new(pair1@.len(), |i: int| E { c0: pair1@[i].0, c1: 0u64 }) =~=
            seq![E { c0: first.c1, c1: 0u64 }, E { c0: second.c1, c1: 0u64 }]);
        assert(pub_digest.words_spec() =~= crate::protocol_spec::spec_digest_words(pub_digest.0@));
        assert((first, second) == spec_digest_halves(pub_digest.0@));
    }
    let val0 = multilinear_eval_k(pair0.as_slice(), ch_arr.as_slice())?;
    let val1 = multilinear_eval_k(pair1.as_slice(), ch_arr.as_slice())?;
    let ghost prev_view = column_claims_view(claims@);
    claims.push(ColumnClaim { column: MEMORY_0, point: public_point0, value: val0 });
    claims.push(ColumnClaim { column: MEMORY_1, point: public_point1, value: val1 });
    proof {
        let pub_pt = seq![public_challenge] + Seq::new((layout.log_memory - 1) as nat, |_i: int| e_zero());
        let pub_claims = seq![
            SpecColumnClaim { column: MEMORY_0 as nat, point: pub_pt, value: val0 },
            SpecColumnClaim { column: MEMORY_1 as nat, point: pub_pt, value: val1 },
        ];
        assert(column_claims_view(claims@) =~= prev_view + pub_claims);
    }
    Ok(())
}

fn extract_keccak_output(keccak_vals: &[E]) -> (out: Vec<E>)
    requires
        keccak_vals.len() == TABLE_WIDTHS[OP_KECCAK as int],
    ensures
        out.len() == STATE_LANES,
        out@ == keccak_vals@.subrange(KECCAK_OUT as int, (KECCAK_OUT + STATE_LANES) as int),
{
    let mut keccak_out: Vec<E> = Vec::new();
    let mut ki: usize = 0;
    while ki < STATE_LANES
        invariant
            0 <= ki <= STATE_LANES,
            keccak_vals.len() == TABLE_WIDTHS[OP_KECCAK as int],
            keccak_out.len() == ki,
            keccak_out@ == keccak_vals@.subrange(KECCAK_OUT as int, (KECCAK_OUT + ki) as int),
        decreases STATE_LANES - ki,
    {
        keccak_out.push(keccak_vals[KECCAK_OUT + ki]);
        ki = ki + 1;
    }
    keccak_out
}

fn collect_stack_claims(
    qkeccak_placement: Placement,
    in_pt: Vec<E>,
    rs_coeffs: Vec<E>,
    rs_target: E,
    claims: &[ColumnClaim],
    layout: &Layout,
    ood: StackClaim,
    Ghost(sl): Ghost<SpecLayout>,
) -> (stack_claims: Vec<StackClaim>)
    requires
        layout.wf(),
        layout_matches_spec(*layout, sl),
        layout.placements@[QKECCAK as int] == Some(qkeccak_placement),
        in_pt.len() == qkeccak_placement.variables,
        rs_coeffs.len() == 64,
        ood.wf(layout.stack_log),
        forall|i: int| 0 <= i < claims@.len() ==> claims@[i].wf(layout),
    ensures
        forall|i: int| 0 <= i < stack_claims@.len() ==> (#[trigger] stack_claims@[i]).wf(layout.stack_log),
        ({
            let rs_claim = SpecStackClaim {
                weight: SpecStackWeight::PlacedRingSwitch {
                    placement: sl.placements[QKECCAK as int].unwrap(),
                    point: in_pt@,
                    coefficients: rs_coeffs@,
                },
                value: rs_target,
            };
            stack_claims_view(stack_claims@) ==
                seq![rs_claim] + spec_filter_map_on_stack(column_claims_view(claims@), sl) + seq![ood.spec_view()]
        }),
{
    proof {
        assert(crate::layout::placement_opt_match(layout.placements@[QKECCAK as int], sl.placements[QKECCAK as int]));
        assert(sl.placements[QKECCAK as int] == Some(placement_spec_view(qkeccak_placement)));
    }
    let mut stack_claims: Vec<StackClaim> = Vec::new();
    let rs_c = StackClaim {
        weight: StackClaimWeight::PlacedRingSwitch {
            placement: qkeccak_placement,
            point: in_pt,
            coefficients: rs_coeffs,
        },
        value: rs_target,
    };
    let ghost rs_view = rs_c.spec_view();
    stack_claims.push(rs_c);
    proof {
        assert(column_claims_view(claims@).subrange(0, 0) =~= Seq::<SpecColumnClaim>::empty());
        assert(stack_claims_view(stack_claims@) =~= seq![rs_view] + spec_filter_map_on_stack(column_claims_view(claims@).subrange(0, 0), sl));
    }
    let mut ci: usize = 0;
    while ci < claims.len()
        invariant
            0 <= ci <= claims.len(),
            layout.wf(),
            layout_matches_spec(*layout, sl),
            forall|i: int| 0 <= i < claims@.len() ==> claims@[i].wf(layout),
            forall|i: int| 0 <= i < stack_claims@.len() ==> (#[trigger] stack_claims@[i]).wf(layout.stack_log),
            stack_claims_view(stack_claims@) ==
                seq![rs_view] + spec_filter_map_on_stack(column_claims_view(claims@).subrange(0, ci as int), sl),
        decreases claims.len() - ci,
    {
        let ghost prev_sc = stack_claims_view(stack_claims@);
        let ghost pref = column_claims_view(claims@).subrange(0, ci as int);
        let ghost cur = claims@[ci as int].spec_view();
        match claims[ci].on_stack(layout, Ghost(sl)) {
            Some(sc) => {
                stack_claims.push(sc);
                proof {
                    lemma_spec_filter_map_snoc(pref, cur, sl);
                    assert(column_claims_view(claims@).subrange(0, (ci + 1) as int) =~= pref.push(cur));
                    assert(stack_claims_view(stack_claims@) =~= prev_sc + seq![sc.spec_view()]);
                }
            }
            None => {
                proof {
                    lemma_spec_filter_map_snoc(pref, cur, sl);
                    assert(column_claims_view(claims@).subrange(0, (ci + 1) as int) =~= pref.push(cur));
                    assert(stack_claims_view(stack_claims@) =~= prev_sc + Seq::<SpecStackClaim>::empty());
                }
            }
        }
        ci = ci + 1;
    }
    let ghost ood_view = ood.spec_view();
    let ghost before_ood = stack_claims_view(stack_claims@);
    stack_claims.push(ood);
    proof {
        assert(column_claims_view(claims@).subrange(0, claims.len() as int) =~= column_claims_view(claims@));
        assert(stack_claims_view(stack_claims@) =~= before_ood + seq![ood_view]);
    }
    stack_claims
}

/// Complete single-pass walk of a leanVM execution proof (shared by `verify_execution` and `replay_unchecked`).
/// Formally verified panic-free, overflow-free, and exact `<==>` functional refinement of `spec_verify_execution`
/// when `checked == true`!
#[verifier::rlimit(25)]
fn walk(
    bytecode: &Bytecode,
    public_input: &[u8; 32],
    proof: &[u8],
    checked: bool,
) -> (res: Result<Summary, VerifierError>)
    requires
        bytecode.wf(),
    ensures
        checked ==> (res is Ok <==> spec_verify_execution(bytecode.raw_words_spec(), public_input@, proof@)),
{
    proof {
        reveal(spec_verify_execution);
        lemma_bytecode_fiat_shamir_iv_eq_spec(bytecode);
    }
    let pub_digest = Digest(*public_input);
    let mut transcript = Transcript::new(proof, bytecode.fiat_shamir_iv, pub_digest, checked);

    // 1] memory log-size, table row counts, and log-inv-rate in WHIR
    let (log_memory, table_rows, log_inverse_rate) = parse_announced_header(&mut transcript)?;
    let layout = build_layout(bytecode, log_memory, table_rows.as_slice())?;
    let ghost spec_layout = spec_build_layout(
        bytecode.len as nat,
        log_memory as nat,
        Seq::new(N_TABLES as nat, |i: int| table_rows@[i] as nat),
    ).unwrap();
    require(
        layout.stack_log >= MIN_STACKED_LOG && layout.stack_log <= MAX_STACKED_LOG,
        VerifierError::CommittedSize,
    )?;

    // 2] parse WHIR commitment: one Merkle root and its OOD sample.
    let halves = transcript.next_scalars(2)?;
    let root = Digest::from_halves(halves[0], halves[1]);
    proof {
        assert(root.0@ =~= spec_digest_from_halves(halves@[0], halves@[1]));
    }
    let ood = read_ood(&mut transcript, layout.stack_log, OOD_GRINDING_BITS)?;

    // 3] Bus: batched GKR over push, pull, count trees + leaf decomposition.
    let ghost st_bus = transcript.spec_state();
    let bus = verify_bus_balance(&layout, &mut transcript, Ghost(spec_layout))?;
    let ghost spec_bus_forms = match spec_verify_bus_balance(spec_layout, st_bus) {
        Some((sbr, _)) => sbr.forms,
        None => Seq::new(N_TABLES as nat, |_t: int|
            seq![spec_form_zero(), spec_form_zero(), spec_form_zero()]
        ),
    };

    // 4] Back-loaded table sumcheck across all 6 tables (`n_constraints == 2`, `N_TREES == 3`, `n_powers == 5`).
    let n_constraints: usize = 2;
    let n_powers: usize = n_constraints + N_TREES;
    transcript.grind_check(grinding_bits((n_powers - 1) as u128))?;
    let xi = transcript.sample();
    let xi_powers = powers(xi, n_powers);
    let mut constraint_powers: Vec<E> = Vec::new();
    constraint_powers.push(xi_powers[0]);
    constraint_powers.push(xi_powers[1]);
    let mut form_powers: Vec<E> = Vec::new();
    form_powers.push(xi_powers[2]);
    form_powers.push(xi_powers[3]);
    form_powers.push(xi_powers[4]);
    proof {
        lemma_spec_powers_eq(xi, 5);
        assert(xi_powers@ =~= spec_powers(xi, 5));
        assert(constraint_powers@ =~= spec_powers(xi, 5).subrange(0, 2));
        assert(form_powers@ =~= spec_powers(xi, 5).subrange(2, 5));
    }
    let target = dot(form_powers.as_slice(), bus.totals.as_slice());
    proof {
        assert(Seq::new(N_TABLES as nat, |i: int| layout.table_log_heights@[i] as nat) =~= spec_layout.table_log_heights);
    }
    let ghost st_ts = transcript.spec_state();
    let evaluations = table_sumcheck(
        layout.tables.as_slice(),
        layout.table_log_heights.as_slice(),
        bus.forms.as_slice(),
        constraint_powers.as_slice(),
        form_powers.as_slice(),
        bus.point.as_slice(),
        target,
        &mut transcript,
        Ghost(spec_bus_forms),
    )?;
    proof {
        if checked {
            let sbr = spec_verify_bus_balance(spec_layout, st_bus).unwrap().0;
            assert(column_claims_view(bus.claims@) =~= sbr.claims);
            let exp_rows = spec_table_sumcheck(
                spec_layout.table_log_heights,
                spec_bus_forms,
                constraint_powers@,
                form_powers@,
                bus.point@,
                target,
                st_ts,
            ).unwrap().0;
            assert(table_evals_view(evaluations@) =~= exp_rows);
        }
    }

    let mut claims = bus.claims;
    append_table_claims(&mut claims, evaluations.as_slice(), &layout);

    // 5] Bind the 256-bit public input to `MEMORY_0` and `MEMORY_1`.
    append_public_input_claims(&mut claims, &mut transcript, pub_digest, &layout)?;

    // 6] KECCAK validity by GKR over its rounds.
    let keccak_pt = &evaluations[OP_KECCAK].0;
    let keccak_out = extract_keccak_output(evaluations[OP_KECCAK].1.as_slice());
    let keccak_scalars_start = transcript.scalars_read();
    let openings = verify_keccak(&mut transcript, layout.keccak, keccak_pt.as_slice(), keccak_out.as_slice())?;
    let keccak_scalars_end = transcript.scalars_read();
    let ghost pre_out_claims = column_claims_view(claims@);
    let ghost out_claims_spec: Seq<SpecColumnClaim> = match openings.spec_view().output_claim {
        Some((out_pt, out_val)) => seq![SpecColumnClaim { column: QKECCAK as nat, point: out_pt, value: out_val }],
        None => Seq::empty(),
    };
    match openings.outputs {
        Some((out_pt, out_val)) => {
            claims.push(ColumnClaim {
                column: QKECCAK,
                point: out_pt,
                value: out_val,
            });
        }
        None => {}
    }
    proof {
        assert(column_claims_view(claims@) =~= pre_out_claims + out_claims_spec);
    }

    // 7] Ring-switching + batched WHIR stacked opening.
    let (in_pt, slices) = openings.inputs;
    let (rs_target, rs_coeffs) = ring_switch_transcript(slices.as_slice(), BATCH_GRINDING_BITS, &mut transcript)?;
    let qkeccak_placement = match layout.placements[QKECCAK] {
        Some(p) => p,
        None => Placement { variables: 0, index: 0 }, // unreachable by `layout.wf()`
    };
    let stack_claims = collect_stack_claims(
        qkeccak_placement,
        in_pt,
        rs_coeffs,
        rs_target,
        claims.as_slice(),
        &layout,
        ood,
        Ghost(spec_layout),
    );
    verify_stacked_opening(
        &mut transcript,
        root,
        layout.stack_log,
        layout.stack_lanes,
        log_inverse_rate as usize,
        stack_claims.as_slice(),
    )?;

    // 8] Verify the bus's deferred bytecode evaluation claim against the prepared bytecode.
    if transcript.checked() {
        let ev = layout.bytecode.evaluate(bus.bytecode_point.as_slice())?;
        proof {
            assert(crate::bytecode::lift_k_seq(bytecode.raw_words@) =~= spec_lift_k(bytecode.raw_words_spec()));
        }
        require(ev.eq_e(bus.bytecode_value), VerifierError::BytecodeValue)?;
    }
    let read = transcript.finish()?;
    Ok(Summary {
        log_memory: layout.log_memory,
        table_rows,
        log_inv_rate: log_inverse_rate as usize,
        bytecode_point: bus.bytecode_point,
        keccak_scalars_start,
        keccak_scalars_end,
        read,
    })
}

/// Verify that `proof` shows an execution of `bytecode` on the 256-bit `public_input`.
/// Machine-checked exact `<==>` functional refinement of `spec_verify_execution`!
pub fn verify_execution(
    bytecode: &Bytecode,
    public_input: &[u8; 32],
    proof: &[u8],
) -> (res: Result<Summary, VerifierError>)
    requires
        bytecode.wf(),
    ensures
        res is Ok <==> spec_verify_execution(bytecode.raw_words_spec(), public_input@, proof@),
{
    walk(bytecode, public_input, proof, true)
}

/// Replay a proof to extract its `Summary` without verifying checks (for recursion witnesses).
pub fn replay_unchecked(
    bytecode: &Bytecode,
    public_input: &[u8; 32],
    proof: &[u8],
) -> (res: Result<Summary, VerifierError>)
    requires
        bytecode.wf(),
{
    walk(bytecode, public_input, proof, false)
}

} // verus!
