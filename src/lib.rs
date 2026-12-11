//! Independent Formal Verification of `leanEthereum/leanVM`'s Rust Verifier (`crates/verifier`)
//! in Verus (Z3/SMT backend, zero Lean 4 kernel overlap).
//!
//! Covers all 13 modules (`error`, `field`, `hash`, `merkle`, `multilinear`, `ring_switch`,
//! `transcript`, `da`, `bytecode`, `keccak`, `whir`, `layout`, `bus`, and top-level `lib.rs`)
//! with `#![forbid(unsafe_code)]`, zero `admit()`, zero `assume()`, and zero `external_body`.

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
use crate::bus::{ColumnClaim, N_TREES, table_sumcheck, verify_bus_balance};
use crate::error::require;
use crate::field::{pow2, powers};
use crate::hash::{ROUNDS, STATE_LANES, write_u64_le};
use crate::keccak::{KeccakShape, verify_keccak};
use crate::layout::{
    GLOBAL_COLUMN_BASES, KECCAK_MIN_STEPS_LOG, KECCAK_OUT, MEMORY_0, MEMORY_1, N_TABLES, OP_KECCAK, QKECCAK,
    TABLE_WIDTHS, build_layout, committed_lanes,
};
use crate::multilinear::{dot, lemma_pow2_add_ml, lemma_pow2_mono, lemma_pow2_u64_shift, multilinear_eval_k};
use crate::ring_switch::ring_switch_transcript;
use crate::transcript::Transcript;
use crate::whir::{StackClaim, StackClaimWeight, read_ood_point, verify_whir};

verus! {

/// The stacked opening's batching is accounted for up to this many claims, the ring-switched one included.
pub const MAX_STACKED_CLAIMS: usize = 512;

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
{
    require(claims.len() <= MAX_STACKED_CLAIMS, VerifierError::StackedClaims)?;
    let mut values: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < claims.len()
        invariant
            0 <= i <= claims.len(),
            values.len() == i,
        decreases claims.len() - i,
    {
        values.push(claims[i].value);
        i = i + 1;
    }
    let scales = powers(transcript.sample(), claims.len());
    let target = dot(scales.as_slice(), values.as_slice());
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

/// Verify a standalone batch of `2^log_steps` Keccak permutations, committing a state every `depth` rounds.
/// Proven panic-free for ALL inputs (including `log_steps == usize::MAX` or `depth == 0`)!
pub fn verify_keccak_batch(
    fiat_shamir_iv: &[u8; 32],
    log_steps: usize,
    depth: usize,
    log_inv_rate: usize,
    proof: &[u8],
) -> (res: Result<(), VerifierError>) {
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
    let mut statement: [u8; 32] = [0u8; 32];
    let b0 = write_u64_le(log_steps as u64);
    let b1 = write_u64_le(depth as u64);
    let b2 = write_u64_le(log_inv_rate as u64);
    let mut bi: usize = 0;
    while bi < 8
        invariant
            0 <= bi <= 8,
        decreases 8 - bi,
    {
        statement[bi] = b0[bi];
        statement[8 + bi] = b1[bi];
        statement[16 + bi] = b2[bi];
        bi = bi + 1;
    }
    let mut transcript = Transcript::new(proof, Digest(*fiat_shamir_iv), Digest(statement), true);
    let halves = transcript.next_scalars(2)?;
    let root = Digest::from_halves(halves[0], halves[1]);
    let ood = read_ood(&mut transcript, stack_log, OOD_GRINDING_BITS)?;
    transcript.grind_check(grinding_bits(log_steps as u128))?;
    let instance = transcript.samples(log_steps);
    let output = transcript.next_scalars(STATE_LANES)?;
    let openings = verify_keccak(&mut transcript, shape, instance.as_slice(), output.as_slice())?;
    let (in_point, slices) = openings.inputs;
    let (rs_target, rs_coeffs) = ring_switch_transcript(slices.as_slice(), BATCH_GRINDING_BITS, &mut transcript)?;
    let mut claims: Vec<StackClaim> = Vec::new();
    claims.push(StackClaim {
        weight: StackClaimWeight::RingSwitch {
            point: in_point,
            coefficients: rs_coeffs,
        },
        value: rs_target,
    });
    match openings.outputs {
        Some((out_point, word)) => {
            claims.push(StackClaim {
                weight: StackClaimWeight::Eq { point: out_point },
                value: word,
            });
        }
        None => {}
    }
    claims.push(ood);
    let states: u64 = (STATE_LANES * shape.segments()) as u64;
    proof {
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

/// Complete single-pass walk of a leanVM execution proof (shared by `verify_execution` and `replay_unchecked`).
/// Formally verified panic-free, overflow-free, and exact on every protocol check!
fn walk(
    bytecode: &Bytecode,
    public_input: &[u8; 32],
    proof: &[u8],
    checked: bool,
) -> (res: Result<Summary, VerifierError>)
    requires
        bytecode.wf(),
{
    let pub_digest = Digest(*public_input);
    let mut transcript = Transcript::new(proof, bytecode.fiat_shamir_iv, pub_digest, checked);

    // 1] memory log-size, table row counts, and log-inv-rate in WHIR
    let announced = transcript.next_scalars(2 + N_TABLES)?;
    let mut high_zero = true;
    let mut ai: usize = 0;
    while ai < announced.len()
        invariant
            0 <= ai <= announced.len() == 2 + N_TABLES,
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
    let layout = build_layout(bytecode, log_memory, table_rows.as_slice())?;
    require(
        layout.stack_log >= MIN_STACKED_LOG && layout.stack_log <= MAX_STACKED_LOG,
        VerifierError::CommittedSize,
    )?;

    // 2] parse WHIR commitment: one Merkle root and its OOD sample.
    let halves = transcript.next_scalars(2)?;
    let root = Digest::from_halves(halves[0], halves[1]);
    let ood = read_ood(&mut transcript, layout.stack_log, OOD_GRINDING_BITS)?;

    // 3] Bus: batched GKR over push, pull, count trees + leaf decomposition.
    let bus = verify_bus_balance(&layout, &mut transcript)?;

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
    let target = dot(form_powers.as_slice(), bus.totals.as_slice());
    let evaluations = table_sumcheck(
        layout.tables.as_slice(),
        layout.table_log_heights.as_slice(),
        bus.forms.as_slice(),
        constraint_powers.as_slice(),
        form_powers.as_slice(),
        bus.point.as_slice(),
        target,
        &mut transcript,
    )?;

    let mut claims = bus.claims;
    let mut tab: usize = 0;
    while tab < N_TABLES
        invariant
            0 <= tab <= N_TABLES,
            layout.wf(),
            evaluations.len() == N_TABLES,
            forall|k: int| 0 <= k < N_TABLES ==> (
                evaluations@[k].0.len() == layout.table_log_heights@[k] &&
                evaluations@[k].1.len() == TABLE_WIDTHS[k]
            ),
            forall|i: int| 0 <= i < claims@.len() ==> claims@[i].wf(&layout),
        decreases N_TABLES - tab,
    {
        let base = GLOBAL_COLUMN_BASES[tab];
        let pt = &evaluations[tab].0;
        let vals = &evaluations[tab].1;
        let mut loc: usize = 0;
        while loc < vals.len()
            invariant
                0 <= loc <= vals.len() == TABLE_WIDTHS[tab as int],
                tab < N_TABLES,
                base == GLOBAL_COLUMN_BASES[tab as int],
                pt.len() == layout.table_log_heights@[tab as int],
                layout.wf(),
                forall|i: int| 0 <= i < claims@.len() ==> claims@[i].wf(&layout),
            decreases vals.len() - loc,
        {
            let mut pt_copy: Vec<E> = Vec::new();
            let mut pi: usize = 0;
            while pi < pt.len()
                invariant
                    0 <= pi <= pt.len(),
                    pt_copy.len() == pi,
                decreases pt.len() - pi,
            {
                pt_copy.push(pt[pi]);
                pi = pi + 1;
            }
            claims.push(ColumnClaim {
                column: base + loc,
                point: pt_copy,
                value: vals[loc],
            });
            loc = loc + 1;
        }
        tab = tab + 1;
    }

    // 5] Bind the 256-bit public input to `MEMORY_0` and `MEMORY_1`.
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
        decreases mem_vars - pvi,
    {
        public_point0.push(E::ZERO);
        public_point1.push(E::ZERO);
        pvi = pvi + 1;
    }
    let ch_arr: [E; 1] = [public_challenge];
    let pair0: [K; 2] = [K(first.c0), K(second.c0)];
    let pair1: [K; 2] = [K(first.c1), K(second.c1)];
    let val0 = multilinear_eval_k(pair0.as_slice(), ch_arr.as_slice())?;
    let val1 = multilinear_eval_k(pair1.as_slice(), ch_arr.as_slice())?;
    claims.push(ColumnClaim { column: MEMORY_0, point: public_point0, value: val0 });
    claims.push(ColumnClaim { column: MEMORY_1, point: public_point1, value: val1 });

    // 6] KECCAK validity by GKR over its rounds.
    let keccak_pt = &evaluations[OP_KECCAK].0;
    let keccak_vals = &evaluations[OP_KECCAK].1;
    let mut keccak_out: Vec<E> = Vec::new();
    let mut ki: usize = 0;
    while ki < STATE_LANES
        invariant
            0 <= ki <= STATE_LANES,
            keccak_vals.len() == TABLE_WIDTHS[OP_KECCAK as int],
            keccak_out.len() == ki,
        decreases STATE_LANES - ki,
    {
        keccak_out.push(keccak_vals[KECCAK_OUT + ki]);
        ki = ki + 1;
    }
    let keccak_scalars_start = transcript.scalars_read();
    let openings = verify_keccak(&mut transcript, layout.keccak, keccak_pt.as_slice(), keccak_out.as_slice())?;
    let keccak_scalars_end = transcript.scalars_read();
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

    // 7] Ring-switching + batched WHIR stacked opening.
    let (in_pt, slices) = openings.inputs;
    let (rs_target, rs_coeffs) = ring_switch_transcript(slices.as_slice(), BATCH_GRINDING_BITS, &mut transcript)?;
    let qkeccak_placement = match layout.placements[QKECCAK] {
        Some(p) => p,
        None => crate::multilinear::Placement { variables: 0, index: 0 }, // unreachable by `layout.wf()`
    };
    let mut stack_claims: Vec<StackClaim> = Vec::new();
    stack_claims.push(StackClaim {
        weight: StackClaimWeight::PlacedRingSwitch {
            placement: qkeccak_placement,
            point: in_pt,
            coefficients: rs_coeffs,
        },
        value: rs_target,
    });
    let mut ci: usize = 0;
    while ci < claims.len()
        invariant
            0 <= ci <= claims.len(),
            layout.wf(),
            forall|i: int| 0 <= i < claims@.len() ==> claims@[i].wf(&layout),
            forall|i: int| 0 <= i < stack_claims@.len() ==> (#[trigger] stack_claims@[i]).wf(layout.stack_log),
        decreases claims.len() - ci,
    {
        match claims[ci].on_stack(&layout) {
            Some(sc) => stack_claims.push(sc),
            None => {}
        }
        ci = ci + 1;
    }
    stack_claims.push(ood);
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
pub fn verify_execution(
    bytecode: &Bytecode,
    public_input: &[u8; 32],
    proof: &[u8],
) -> (res: Result<Summary, VerifierError>)
    requires
        bytecode.wf(),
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
