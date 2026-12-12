//! Independent clean-room mathematical protocol specification of `leanEthereum/leanVM`'s verifier,
//! mirroring `formal/Statement/Verifier/*.lean` (`Transcript`, `Multilinear`, `RingSwitch`,
//! `Whir`, `Keccak`, `Layout`, `Bus`, and `Lib`) in pure Verus `spec fn`s.
//!
//! Zero executable code, zero proof escapes (`admit`/`assume`/`external_body`), and zero
//! dependencies on any protocol implementation module (`transcript`, `ring_switch`, `keccak`,
//! `whir`, `layout`, `bus`, `lib`). Each executable verifier module proves exact `<==>`
//! functional refinement against the pure mathematical functions in this file.

use vstd::prelude::*;
use crate::field::{
    E, K, e_add_spec, e_frob_spec, e_mul_spec, e_one, e_pow_spec, e_zero, k_add_spec, k_mul_spec,
    k_pow_spec, lemma_e_add_comm, lemma_e_add_zero, lemma_e_mul_assoc, lemma_e_mul_comm,
    lemma_e_mul_one, lemma_e_mul_zero, pow2,
};
use crate::hash::{
    KECCAK_PI, KECCAK_RC, KECCAK_RHO, ROUNDS, STATE_LANES, keccak_f_spec, keccak_hash_spec,
    keccak_pi_spec, u64_from_le_seq, u64_to_le_seq,
};
use crate::merkle::{hash_leaf_spec, hash_pair_spec};
use crate::multilinear::{
    dot_spec, e_sum_spec, eq_eval_spec, eq_kernel_spec, index_mle_spec, mle_eval_spec,
    padding_weight_spec, poly_eval_spec,
};

verus! {

// ============================================================================
// Section 1: Pure Protocol Constants & Arithmetic Helpers
// ============================================================================

pub const SPEC_DS_OBSERVE: u64 = 1;
pub const SPEC_DS_POW_NONCE: u64 = 4;
pub const SPEC_RATE_SCALARS: usize = 4;
pub const SPEC_SECURITY_BITS: usize = 125;

pub const SPEC_BUS_BITS: usize = 4;
pub const SPEC_N_TREES: usize = 3;
pub const SPEC_N_TABLES: usize = 6;
pub const SPEC_MAX_STACKED_CLAIMS: usize = 512;

pub const SPEC_NUM_GLOBAL_COLUMNS: usize = 5;
pub const SPEC_MEMORY_0: usize = 0;
pub const SPEC_MEMORY_1: usize = 1;
pub const SPEC_MEMORY_FINAL_COUNTERS: usize = 2;
pub const SPEC_BYTECODE_FINAL_COUNTERS: usize = 3;
pub const SPEC_QKECCAK: usize = 4;

pub const SPEC_OP_XOR: usize = 0;
pub const SPEC_OP_MUL: usize = 1;
pub const SPEC_OP_SET: usize = 2;
pub const SPEC_OP_DEREF: usize = 3;
pub const SPEC_OP_JUMP: usize = 4;
pub const SPEC_OP_KECCAK: usize = 5;

pub const SPEC_MIN_LOG_MEMORY: usize = 1;
pub const SPEC_MAX_LOG_MEMORY: usize = 30;
pub const SPEC_MAX_LOG_BYTECODE: usize = 30;
pub const SPEC_MAX_TABLE_LOG: usize = 30;
pub const SPEC_MIN_STACKED_LOG: usize = 16;
pub const SPEC_MAX_STACKED_LOG: usize = 30;

pub const SPEC_WHIR_INITIAL_FOLD: usize = 6;
pub const SPEC_WHIR_SUBSEQUENT_FOLD: usize = 4;
pub const SPEC_WHIR_INITIAL_REDUCTION: usize = 3;
pub const SPEC_WHIR_SUBSEQUENT_REDUCTION: usize = 1;
pub const SPEC_WHIR_RESIDUAL_MAX_LOG: usize = 5;
pub const SPEC_WHIR_QUERY_GRINDING_BITS: usize = 17;
pub const SPEC_WHIR_FOLD_GRINDING_BITS: usize = 7;
pub const SPEC_WHIR_BATCH_GRINDING_BITS: usize = 13;
pub const SPEC_WHIR_OOD_GRINDING_BITS: usize = 15;
pub const SPEC_WHIR_MIN_LOG_INV_RATE: usize = 1;
pub const SPEC_WHIR_MAX_LOG_INV_RATE: usize = 4;

pub const SPEC_KECCAK_DEPTH: usize = 12;
pub const SPEC_KECCAK_MIN_STEPS_LOG: usize = 9;
pub const SPEC_KECCAK_BITS: usize = 1600;
pub const SPEC_KECCAK_LOCAL_BITS: usize = 11;
pub const SPEC_KECCAK_LANE_BITS: usize = 5;
pub const SPEC_KECCAK_EMBED_BITS: usize = 24;
pub const SPEC_KECCAK_PRODUCT_BITS: usize = 47;
pub const SPEC_K_BITS: usize = 64;
pub const SPEC_KECCAK_IN: usize = 15;
pub const SPEC_KECCAK_OUT: usize = 40;
pub const SPEC_KECCAK_CNT: usize = 65;
pub const SPEC_KECCAK_CNT_BC: usize = 91;

/// Least `k` with `n <= 2^k` (and `0` for `n <= 1`).
pub open spec fn spec_log2_ceil(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + spec_log2_ceil(((n + 1) / 2) as nat)
    }
}

/// Exact `k` with `n == 2^k`, or `None` if `n` is not a power of two.
pub open spec fn spec_log2_strict(n: nat) -> Option<nat> {
    if n == 0 {
        None
    } else {
        let k = spec_log2_ceil(n);
        if pow2(k) == n { Some(k) } else { None }
    }
}

/// Exact grinding bits matching `LeanVM.Protocol.Compile.grindingBits`.
pub open spec fn spec_grinding_bits(numerator: nat) -> nat {
    let log_ceil = spec_log2_ceil(numerator);
    let slack: nat = (128 - (SPEC_SECURITY_BITS as nat)) as nat;
    if log_ceil > slack { (log_ceil - slack) as nat } else { 0 }
}

pub open spec fn spec_gpow(index: nat) -> E {
    e_pow_spec(E::GEN, index)
}

pub open spec fn spec_sep_state() -> E {
    e_one()
}

pub open spec fn spec_sep_mem() -> E {
    E::GEN
}

pub open spec fn spec_sep_bytecode() -> E {
    e_pow_spec(E::GEN, 2)
}

pub open spec fn spec_powers_from(acc: E, base: E, count: nat) -> Seq<E>
    decreases count,
{
    if count == 0 {
        Seq::empty()
    } else {
        seq![acc] + spec_powers_from(e_mul_spec(acc, base), base, (count - 1) as nat)
    }
}

pub open spec fn spec_powers(base: E, count: nat) -> Seq<E> {
    spec_powers_from(e_one(), base, count)
}

pub open spec fn spec_prod_e(xs: Seq<E>) -> E
    decreases xs.len(),
{
    if xs.len() == 0 {
        e_one()
    } else {
        e_mul_spec(spec_prod_e(xs.subrange(0, xs.len() - 1)), xs[xs.len() - 1])
    }
}

pub open spec fn spec_lift_k(words: Seq<u64>) -> Seq<E> {
    Seq::new(words.len(), |i: int| E { c0: words[i], c1: 0u64 })
}

pub open spec fn spec_selector_point(selector: nat, len: nat) -> Seq<E> {
    Seq::new(len, |bit: int|
        if ((selector / pow2(bit as nat)) % 2) == 1 { e_one() } else { e_zero() }
    )
}

pub open spec fn spec_digest_words(d: Seq<u8>) -> Seq<u64> {
    Seq::new(4, |i: int| u64_from_le_seq(d, 8 * i))
}

pub open spec fn spec_digest_from_halves(first: E, second: E) -> Seq<u8> {
    u64_to_le_seq(first.c0) + u64_to_le_seq(first.c1) + u64_to_le_seq(second.c0) + u64_to_le_seq(second.c1)
}

pub open spec fn spec_digest_halves(d: Seq<u8>) -> (E, E) {
    let w = spec_digest_words(d);
    (E { c0: w[0], c1: w[1] }, E { c0: w[2], c1: w[3] })
}

pub open spec fn spec_version_tag() -> Seq<u8> {
    seq![108u8, 101u8, 97u8, 110u8, 118u8, 109u8, 45u8, 118u8, 49u8] // b"leanvm-v1"
}

pub open spec fn spec_words_le_bytes(words: Seq<u64>) -> Seq<u8>
    decreases words.len(),
{
    if words.len() == 0 {
        Seq::empty()
    } else {
        spec_words_le_bytes(words.subrange(0, words.len() - 1)) + u64_to_le_seq(words[words.len() - 1])
    }
}

pub open spec fn spec_fiat_shamir_iv(bytecode_words: Seq<u64>) -> Seq<u8> {
    keccak_hash_spec(spec_version_tag() + spec_words_le_bytes(bytecode_words))
}

// ============================================================================
// Section 2: Duplex Sponge, Proof Transport, Grinding, Sumcheck & Merkle
// ============================================================================

pub struct SpecSponge {
    pub state: Seq<u64>,
    pub pending: Seq<(E, u64)>,
    pub ground: Option<E>,
}

pub struct SpecState {
    pub sponge: SpecSponge,
    pub proof: Seq<u8>,
}

pub open spec fn spec_seed_input(iv: Seq<u8>, pub_in: Seq<u8>) -> Seq<u64> {
    let iv_w = spec_digest_words(iv);
    let pi_w = spec_digest_words(pub_in);
    Seq::new(25, |i: int|
        if i < 4 { iv_w[i] }
        else if i < 8 { pi_w[i - 4] }
        else { 0u64 }
    )
}

#[verifier::opaque]
pub open spec fn spec_sponge_init(iv: Seq<u8>, pub_in: Seq<u8>) -> SpecSponge {
    SpecSponge {
        state: keccak_f_spec(spec_seed_input(iv, pub_in)),
        pending: Seq::empty(),
        ground: None,
    }
}

pub open spec fn spec_duplex_input(s: SpecSponge) -> Seq<u64> {
    Seq::new(25, |i: int|
        if i < 16 {
            let slot = i / 4;
            let lane = i % 4;
            if slot < s.pending.len() {
                if lane == 0 { s.pending[slot].0.c0 }
                else if lane == 1 { s.pending[slot].0.c1 }
                else if lane == 2 { 0u64 }
                else { s.pending[slot].1 }
            } else {
                0u64
            }
        } else {
            s.state[i]
        }
    )
}

#[verifier::opaque]
pub open spec fn spec_sponge_duplex(s: SpecSponge) -> SpecSponge {
    SpecSponge {
        state: keccak_f_spec(spec_duplex_input(s)),
        pending: Seq::empty(),
        ground: s.ground,
    }
}

#[verifier::opaque]
pub open spec fn spec_sponge_absorb(s: SpecSponge, x: E, tag: u64) -> SpecSponge {
    let s1 = if s.pending.len() == (SPEC_RATE_SCALARS as nat) { spec_sponge_duplex(s) } else { s };
    SpecSponge {
        state: s1.state,
        pending: s1.pending.push((x, tag)),
        ground: s1.ground,
    }
}

#[verifier::opaque]
pub open spec fn spec_sponge_squeeze(s: SpecSponge) -> (E, SpecSponge) {
    match s.ground {
        Some(c) => (c, SpecSponge { state: s.state, pending: s.pending, ground: None }),
        None => {
            let s1 = spec_sponge_duplex(s);
            (E { c0: s1.state[0], c1: s1.state[1] }, s1)
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_sponge_absorb_nonce(s: SpecSponge, nonce: E) -> (u64, SpecSponge) {
    let s1 = spec_sponge_absorb(s, nonce, SPEC_DS_POW_NONCE);
    let s2 = spec_sponge_duplex(s1);
    let chal = E { c0: s2.state[0], c1: s2.state[1] };
    (s2.state[2], SpecSponge { state: s2.state, pending: Seq::empty(), ground: Some(chal) })
}

pub open spec fn spec_take_scalar(proof: Seq<u8>) -> Option<(E, Seq<u8>)> {
    if proof.len() >= 16 {
        let c0 = u64_from_le_seq(proof, 0);
        let c1 = u64_from_le_seq(proof, 8);
        Some((E { c0, c1 }, proof.subrange(16, proof.len() as int)))
    } else {
        None
    }
}

#[verifier::opaque]
pub open spec fn spec_read_scalar(st: SpecState) -> Option<(E, SpecState)> {
    if st.sponge.ground is Some {
        None
    } else {
        match spec_take_scalar(st.proof) {
            None => None,
            Some((x, rest)) => Some((x, SpecState {
                sponge: spec_sponge_absorb(st.sponge, x, SPEC_DS_OBSERVE),
                proof: rest,
            })),
        }
    }
}

pub open spec fn spec_read_scalars(st: SpecState, n: nat) -> Option<(Seq<E>, SpecState)>
    decreases n,
{
    if n == 0 {
        Some((Seq::empty(), st))
    } else {
        match spec_read_scalar(st) {
            None => None,
            Some((x, st1)) => match spec_read_scalars(st1, (n - 1) as nat) {
                None => None,
                Some((xs, st2)) => Some((seq![x] + xs, st2)),
            },
        }
    }
}

pub open spec fn spec_sample(st: SpecState) -> (E, SpecState) {
    let (c, sp) = spec_sponge_squeeze(st.sponge);
    (c, SpecState { sponge: sp, proof: st.proof })
}

pub open spec fn spec_samples(st: SpecState, n: nat) -> (Seq<E>, SpecState)
    decreases n,
{
    if n == 0 {
        (Seq::empty(), st)
    } else {
        let (c, st1) = spec_sample(st);
        let (cs, st2) = spec_samples(st1, (n - 1) as nat);
        (seq![c] + cs, st2)
    }
}

pub open spec fn spec_pow_ok(bits: nat, pow: u64) -> bool {
    (pow as nat) % pow2(bits) == 0
}

#[verifier::opaque]
pub open spec fn spec_grind(st: SpecState, bits: nat) -> Option<SpecState> {
    if bits == 0 {
        Some(st)
    } else if st.sponge.ground is Some {
        None
    } else {
        match spec_take_scalar(st.proof) {
            None => None,
            Some((nonce, rest)) => {
                let (pow, sp) = spec_sponge_absorb_nonce(st.sponge, nonce);
                if spec_pow_ok(bits, pow) {
                    Some(SpecState { sponge: sp, proof: rest })
                } else {
                    None
                }
            }
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_sumcheck_round_poly(
    st: SpecState,
    count: nat,
    claim: E,
    eq_factor: Option<E>,
) -> Option<(Seq<E>, SpecState)> {
    match eq_factor {
        None => {
            if count < 2 {
                None
            } else {
                match spec_read_scalar(st) {
                    None => None,
                    Some((c0, st1)) => match spec_read_scalars(st1, (count - 2) as nat) {
                        None => None,
                        Some((tail, st2)) => match spec_grind(st2, spec_grinding_bits((count - 1) as nat)) {
                            None => None,
                            Some(st3) => {
                                let c1 = e_add_spec(claim, e_sum_spec(tail));
                                Some((seq![c0, c1] + tail, st3))
                            }
                        },
                    },
                }
            }
        }
        Some(r) => {
            if count < 1 {
                None
            } else {
                match spec_read_scalars(st, (count - 1) as nat) {
                    None => None,
                    Some((tail, st1)) => match spec_grind(st1, spec_grinding_bits(count)) {
                        None => None,
                        Some(st2) => {
                            let c0 = e_add_spec(claim, e_mul_spec(r, e_sum_spec(tail)));
                            Some((seq![c0] + tail, st2))
                        }
                    },
                }
            }
        }
    }
}

pub open spec fn spec_sumcheck(
    st: SpecState,
    claim: E,
    count: nat,
    equalities: Seq<Option<E>>,
) -> Option<(Seq<E>, E, SpecState)>
    decreases equalities.len(),
{
    if equalities.len() == 0 {
        Some((Seq::empty(), claim, st))
    } else {
        match spec_sumcheck_round_poly(st, count, claim, equalities[0]) {
            None => None,
            Some((poly, st1)) => {
                let (chal, st2) = spec_sample(st1);
                let next_claim = poly_eval_spec(poly, chal);
                match spec_sumcheck(st2, next_claim, count, equalities.subrange(1, equalities.len() as int)) {
                    None => None,
                    Some((pts, fin, st3)) => Some((seq![chal] + pts, fin, st3)),
                }
            }
        }
    }
}

// ---- Pruned batch Merkle openings (mirroring `Transcript.lean:234-328`) ----

pub open spec fn spec_take_bytes_back(n: nat, proof: Seq<u8>) -> Option<(Seq<u8>, Seq<u8>)> {
    if n <= proof.len() {
        let at = (proof.len() - n) as int;
        Some((proof.subrange(at, proof.len() as int), proof.subrange(0, at)))
    } else {
        None
    }
}

pub open spec fn spec_bytes_to_k_words(bytes: Seq<u8>, n: nat) -> Seq<K> {
    Seq::new(n, |i: int| K(u64_from_le_seq(bytes, 8 * i)))
}

pub open spec fn spec_take_row_back(row_words: nat, proof: Seq<u8>) -> Option<(Seq<K>, Seq<u8>)> {
    match spec_take_bytes_back(8 * row_words, proof) {
        None => None,
        Some((chunk, rest)) => Some((spec_bytes_to_k_words(chunk, row_words), rest)),
    }
}

pub open spec fn spec_has_u64(s: Seq<u64>, x: u64) -> bool {
    exists|i: int| 0 <= i < s.len() && s[i] == x
}

pub open spec fn spec_strictly_ascending_u64(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

/// Unique strictly-ascending deduplicated sequence of `queries`.
pub open spec fn spec_sort_dedup_u64(queries: Seq<u64>) -> Seq<u64> {
    choose|s: Seq<u64>|
        spec_strictly_ascending_u64(s) &&
        forall|x: u64| spec_has_u64(s, x) <==> spec_has_u64(queries, x)
}

pub open spec fn spec_read_leaves_back(
    positions: Seq<u64>,
    row_words: nat,
    leaf_words: nat,
    proof: Seq<u8>,
) -> Option<(Seq<(u64, Seq<K>)>, Seq<u8>)>
    decreases positions.len(),
{
    if positions.len() == 0 {
        Some((Seq::empty(), proof))
    } else if row_words > leaf_words {
        None
    } else {
        match spec_take_row_back(row_words, proof) {
            None => None,
            Some((words, rest)) => {
                let prefix = Seq::new((leaf_words - row_words) as nat, |_i: int| K(0u64));
                let leaf = prefix + words;
                match spec_read_leaves_back(positions.subrange(1, positions.len() as int), row_words, leaf_words, rest) {
                    None => None,
                    Some((tail, final_rest)) => Some((seq![(positions[0], leaf)] + tail, final_rest)),
                }
            }
        }
    }
}

pub open spec fn spec_beside(i: u64, node: Seq<u8>, sibling: Seq<u8>) -> (u64, Seq<u8>, Seq<u8>) {
    if i % 2 == 0 { (i / 2, node, sibling) } else { (i / 2, sibling, node) }
}

pub open spec fn spec_pair_up(
    nodes: Seq<(u64, Seq<u8>)>,
    proof: Seq<u8>,
) -> Option<(Seq<(u64, Seq<u8>, Seq<u8>)>, Seq<u8>)>
    decreases nodes.len(),
{
    if nodes.len() == 0 {
        Some((Seq::empty(), proof))
    } else if nodes.len() == 1 {
        match spec_take_bytes_back(32, proof) {
            None => None,
            Some((sib, rest)) => Some((seq![spec_beside(nodes[0].0, nodes[0].1, sib)], rest)),
        }
    } else {
        let i = nodes[0].0;
        let node = nodes[0].1;
        let j = nodes[1].0;
        let next = nodes[1].1;
        if i % 2 == 0 && j == i + 1 {
            match spec_pair_up(nodes.subrange(2, nodes.len() as int), proof) {
                None => None,
                Some((pairs, rest)) => Some((seq![(i / 2, node, next)] + pairs, rest)),
            }
        } else {
            match spec_take_bytes_back(32, proof) {
                None => None,
                Some((sib, rest1)) => match spec_pair_up(nodes.subrange(1, nodes.len() as int), rest1) {
                    None => None,
                    Some((pairs, rest2)) => Some((seq![spec_beside(i, node, sib)] + pairs, rest2)),
                },
            }
        }
    }
}

pub open spec fn spec_climb_levels(
    height: nat,
    nodes: Seq<(u64, Seq<u8>)>,
    proof: Seq<u8>,
) -> Option<(Seq<(u64, Seq<u8>)>, Seq<u8>)>
    decreases height,
{
    if height == 0 {
        Some((nodes, proof))
    } else {
        match spec_pair_up(nodes, proof) {
            None => None,
            Some((pairs, rest)) => {
                let up = Seq::new(pairs.len(), |k: int| (pairs[k].0, hash_pair_spec(pairs[k].1, pairs[k].2)));
                spec_climb_levels((height - 1) as nat, up, rest)
            }
        }
    }
}

pub open spec fn spec_lookup_leaf(leaves: Seq<(u64, Seq<K>)>, q: u64) -> Seq<K>
    decreases leaves.len(),
{
    if leaves.len() == 0 {
        Seq::empty()
    } else if leaves[0].0 == q {
        leaves[0].1
    } else {
        spec_lookup_leaf(leaves.subrange(1, leaves.len() as int), q)
    }
}

pub open spec fn spec_hash_leaves(leaves: Seq<(u64, Seq<K>)>) -> Seq<(u64, Seq<u8>)> {
    Seq::new(leaves.len(), |i: int| (leaves[i].0, hash_leaf_spec(leaves[i].1)))
}

pub open spec fn spec_all_roots_match(top: Seq<(u64, Seq<u8>)>, root: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < top.len() ==> top[i].1 == root
}

#[verifier::opaque]
pub open spec fn spec_merkle_open(
    st: SpecState,
    root: Seq<u8>,
    block_length: u64,
    queries: Seq<u64>,
    row_words: nat,
    leaf_words: nat,
) -> Option<(Seq<Seq<K>>, SpecState)> {
    match spec_log2_strict(block_length as nat) {
        None => None,
        Some(height) => {
            let positions = spec_sort_dedup_u64(queries);
            match spec_read_leaves_back(positions, row_words, leaf_words, st.proof) {
                None => None,
                Some((leaves, proof1)) => {
                    let nodes0 = spec_hash_leaves(leaves);
                    match spec_climb_levels(height, nodes0, proof1) {
                        None => None,
                        Some((top, proof2)) => {
                            if spec_all_roots_match(top, root) {
                                let rows = Seq::new(queries.len(), |i: int| spec_lookup_leaf(leaves, queries[i]));
                                Some((rows, SpecState { sponge: st.sponge, proof: proof2 }))
                            } else {
                                None
                            }
                        }
                    }
                }
            }
        }
    }
}

// ============================================================================
// Section 3: Stack Offsets & Placements (mirroring `Layout.lean:84-108`)
// ============================================================================

pub struct SpecPlacement {
    pub variables: nat,
    pub index: nat,
}

pub open spec fn spec_placement_stack_point(p: SpecPlacement, point: Seq<E>, stack_log: nat) -> Seq<E> {
    point + spec_selector_point(p.index / pow2(p.variables), (stack_log - p.variables) as nat)
}

pub open spec fn spec_placement_eq_above(p: SpecPlacement, point: Seq<E>) -> E {
    let sel = spec_selector_point(p.index / pow2(p.variables), (point.len() - p.variables) as nat);
    eq_eval_spec(sel, point.subrange(p.variables as int, point.len() as int))
}

pub open spec fn spec_is_stack_order(sizes: Seq<nat>, order: Seq<nat>) -> bool {
    order.len() == sizes.len() &&
    (forall|i: int| 0 <= i < order.len() ==> order[i] < sizes.len()) &&
    (forall|i: int, j: int| 0 <= i < j < order.len() ==> order[i] != order[j]) &&
    (forall|i: int, j: int| 0 <= i < j < order.len() ==>
        sizes[order[i] as int] > sizes[order[j] as int] ||
        (sizes[order[i] as int] == sizes[order[j] as int] && order[i] < order[j]))
}

pub open spec fn spec_stack_order(sizes: Seq<nat>) -> Seq<nat> {
    choose|order: Seq<nat>| spec_is_stack_order(sizes, order)
}

pub open spec fn spec_stack_prefix_sum(sizes: Seq<nat>, order: Seq<nat>, pos: nat) -> nat
    decreases pos,
{
    if pos == 0 {
        0
    } else {
        spec_stack_prefix_sum(sizes, order, (pos - 1) as nat) + pow2(sizes[order[(pos - 1) as int] as int])
    }
}

pub open spec fn spec_pos_in_order(order: Seq<nat>, idx: nat) -> nat {
    choose|p: nat| p < order.len() && order[p as int] == idx
}

/// Returns `(offsets, stack_log, total_words)` matching `stackOffsets` in `Layout.lean:102-108`.
pub open spec fn spec_stack_offsets(sizes: Seq<nat>) -> (Seq<nat>, nat, nat) {
    let order = spec_stack_order(sizes);
    let offsets = Seq::new(sizes.len(), |i: int|
        spec_stack_prefix_sum(sizes, order, spec_pos_in_order(order, i as nat))
    );
    let total = spec_stack_prefix_sum(sizes, order, sizes.len());
    (offsets, spec_log2_ceil(total), total)
}

// ============================================================================
// Section 4: Ring Switching (mirroring `RingSwitch.lean:23-63`)
// ============================================================================

pub open spec fn spec_ring_psi_prefix(value: E, g: Seq<E>, k: nat, cur: E) -> E
    decreases g.len() - k,
{
    if k >= g.len() {
        e_zero()
    } else {
        e_add_spec(
            e_mul_spec(g[k as int], cur),
            spec_ring_psi_prefix(value, g, k + 1, e_mul_spec(cur, cur)),
        )
    }
}

pub open spec fn spec_ring_psi(value: E, g: Seq<E>) -> E {
    spec_ring_psi_prefix(value, g, 0, value)
}

pub open spec fn spec_ring_target_loop(images: Seq<E>, f: Seq<E>, p_rem: nat, z: E) -> E
    decreases p_rem,
{
    if p_rem == 0 {
        e_zero()
    } else {
        let p = (p_rem - 1) as nat;
        let z1 = e_frob_spec(z, 8);
        let term = e_mul_spec(f[p as int], e_frob_spec(poly_eval_spec(images, z1), 8 * p));
        e_add_spec(term, spec_ring_target_loop(images, f, p, z1))
    }
}

pub open spec fn spec_ring_target(s: Seq<E>, f: Seq<E>, g: Seq<E>) -> E {
    let images = Seq::new(s.len(), |i: int| spec_ring_psi(s[i], g));
    spec_ring_target_loop(images, f, 8, E::GEN)
}

pub open spec fn spec_ring_coefficients(f: Seq<E>, g: Seq<E>) -> Seq<E> {
    Seq::new(64, |k: int|
        e_mul_spec(f[k / 8], e_frob_spec(g[k % 8], (8 * (k / 8)) as nat))
    )
}

pub open spec fn spec_ring_weight_term(r: Seq<E>, r_prime: Seq<E>, k: nat) -> E
    decreases r.len(),
{
    if r.len() == 0 {
        e_one()
    } else {
        let n = (r.len() - 1) as int;
        let factor = e_add_spec(e_add_spec(e_one(), e_frob_spec(r[n], k)), r_prime[n]);
        e_mul_spec(
            spec_ring_weight_term(r.subrange(0, n), r_prime.subrange(0, n), k),
            factor,
        )
    }
}

pub open spec fn spec_ring_weight(r: Seq<E>, r_prime: Seq<E>, coeffs: Seq<E>) -> E {
    e_sum_spec(Seq::new(coeffs.len(), |k: int|
        e_mul_spec(coeffs[k], spec_ring_weight_term(r, r_prime, k as nat))
    ))
}

#[verifier::opaque]
pub open spec fn spec_ring_switch(
    s: Seq<E>,
    grinding_bits: nat,
    st: SpecState,
) -> Option<(E, Seq<E>, SpecState)> {
    match spec_grind(st, grinding_bits) {
        None => None,
        Some(st1) => {
            let (challenges, st2) = spec_samples(st1, 16);
            let f = challenges.subrange(0, 8);
            let g = challenges.subrange(8, 16);
            Some((spec_ring_target(s, f, g), spec_ring_coefficients(f, g), st2))
        }
    }
}

// ============================================================================
// Section 5: WHIR Polynomial Commitment Scheme (mirroring `Whir.lean`)
// ============================================================================

pub struct SpecWhirLevel {
    pub fold: nat,
    pub log_inv_rate: nat,
    pub queries: nat,
}

pub struct SpecFoldRound {
    pub alpha: E,
    pub beta: E,
}

pub enum SpecGluedWeight {
    Eq { point: Seq<E> },
    Induced { message_log: nat, queries: Seq<u64>, query_weights: Seq<E> },
}

pub struct SpecGluedClaim {
    pub scalar: E,
    pub fold_start: nat,
    pub weight: SpecGluedWeight,
}

pub enum SpecStackWeight {
    Eq { point: Seq<E> },
    RingSwitch { point: Seq<E>, coefficients: Seq<E> },
    PlacedRingSwitch { placement: SpecPlacement, point: Seq<E>, coefficients: Seq<E> },
}

pub struct SpecStackClaim {
    pub weight: SpecStackWeight,
    pub value: E,
}

pub struct SpecWhirState {
    pub claim: E,
    pub alphas: Seq<E>,
    pub glued: Seq<SpecGluedClaim>,
}

pub open spec fn spec_levels_from(
    fuel: nat,
    remaining: nat,
    prev_fold: nat,
    prev_rate: nat,
    reduction: nat,
) -> Seq<(nat, nat)>
    decreases fuel,
{
    if fuel == 0 || remaining <= (SPEC_WHIR_RESIDUAL_MAX_LOG as nat) {
        Seq::empty()
    } else {
        let rate = (prev_rate + prev_fold - reduction) as nat;
        let fold = if (SPEC_WHIR_SUBSEQUENT_FOLD as nat) < remaining { (SPEC_WHIR_SUBSEQUENT_FOLD as nat) } else { remaining };
        seq![(fold, rate)] + spec_levels_from((fuel - 1) as nat, (remaining - fold) as nat, fold, rate, (SPEC_WHIR_SUBSEQUENT_REDUCTION as nat))
    }
}

pub open spec fn spec_ladder_shape(mu: nat, log_inv_rate: nat) -> Seq<(nat, nat)> {
    seq![((SPEC_WHIR_INITIAL_FOLD as nat), log_inv_rate)]
        + spec_levels_from(mu, (mu - (SPEC_WHIR_INITIAL_FOLD as nat)) as nat, (SPEC_WHIR_INITIAL_FOLD as nat), log_inv_rate, (SPEC_WHIR_INITIAL_REDUCTION as nat))
}

#[verifier::opaque]
pub open spec fn spec_whir_query_table(log_inv_rate: nat, log_n: nat) -> Option<Seq<nat>> {
    if log_inv_rate == 1 {
        if log_n == 16 { Some(seq![230nat, 60, 42]) }
        else if log_n == 17 { Some(seq![225nat, 58, 38]) }
        else if log_n == 18 { Some(seq![222nat, 57, 35]) }
        else if log_n == 19 { Some(seq![220nat, 56, 34]) }
        else if log_n == 20 { Some(seq![219nat, 55, 33, 27]) }
        else if log_n == 21 { Some(seq![218nat, 55, 32, 25]) }
        else if log_n == 22 { Some(seq![218nat, 55, 32, 24]) }
        else if log_n == 23 { Some(seq![218nat, 55, 32, 23]) }
        else if log_n == 24 { Some(seq![218nat, 55, 32, 23, 20]) }
        else if log_n == 25 { Some(seq![218nat, 55, 32, 23, 19]) }
        else if log_n == 26 { Some(seq![218nat, 55, 32, 23, 18]) }
        else if log_n == 27 { Some(seq![218nat, 55, 32, 23, 18]) }
        else if log_n == 28 { Some(seq![218nat, 55, 32, 23, 18, 16]) }
        else if log_n == 29 { Some(seq![218nat, 55, 32, 23, 18, 15]) }
        else if log_n == 30 { Some(seq![218nat, 55, 32, 23, 18, 15]) }
        else { None }
    } else if log_inv_rate == 2 {
        if log_n == 16 { Some(seq![112nat, 47, 35]) }
        else if log_n == 17 { Some(seq![111nat, 46, 32]) }
        else if log_n == 18 { Some(seq![110nat, 45, 31]) }
        else if log_n == 19 { Some(seq![110nat, 45, 29]) }
        else if log_n == 20 { Some(seq![109nat, 44, 29, 24]) }
        else if log_n == 21 { Some(seq![109nat, 44, 28, 23]) }
        else if log_n == 22 { Some(seq![109nat, 44, 28, 22]) }
        else if log_n == 23 { Some(seq![109nat, 44, 28, 21]) }
        else if log_n == 24 { Some(seq![109nat, 44, 28, 21, 18]) }
        else if log_n == 25 { Some(seq![109nat, 44, 28, 21, 17]) }
        else if log_n == 26 { Some(seq![109nat, 44, 28, 21, 17]) }
        else if log_n == 27 { Some(seq![109nat, 44, 28, 21, 17]) }
        else if log_n == 28 { Some(seq![109nat, 44, 28, 21, 17, 15]) }
        else if log_n == 29 { Some(seq![109nat, 44, 28, 21, 17, 15]) }
        else if log_n == 30 { Some(seq![109nat, 44, 28, 21, 17, 15]) }
        else { None }
    } else if log_inv_rate == 3 {
        if log_n == 16 { Some(seq![74nat, 39, 30]) }
        else if log_n == 17 { Some(seq![74nat, 38, 28]) }
        else if log_n == 18 { Some(seq![73nat, 37, 27]) }
        else if log_n == 19 { Some(seq![73nat, 37, 26]) }
        else if log_n == 20 { Some(seq![73nat, 37, 25, 22]) }
        else if log_n == 21 { Some(seq![73nat, 37, 25, 20]) }
        else if log_n == 22 { Some(seq![73nat, 37, 25, 20]) }
        else if log_n == 23 { Some(seq![73nat, 37, 25, 19]) }
        else if log_n == 24 { Some(seq![73nat, 37, 25, 19, 17]) }
        else if log_n == 25 { Some(seq![73nat, 37, 25, 19, 16]) }
        else if log_n == 26 { Some(seq![73nat, 37, 25, 19, 16]) }
        else if log_n == 27 { Some(seq![73nat, 37, 25, 19, 16]) }
        else if log_n == 28 { Some(seq![73nat, 37, 25, 19, 16, 15]) }
        else if log_n == 29 { Some(seq![73nat, 37, 25, 19, 16, 14]) }
        else if log_n == 30 { Some(seq![73nat, 37, 25, 19, 16, 15]) }
        else { None }
    } else if log_inv_rate == 4 {
        if log_n == 16 { Some(seq![56nat, 33, 27]) }
        else if log_n == 17 { Some(seq![55nat, 32, 25]) }
        else if log_n == 18 { Some(seq![55nat, 32, 24]) }
        else if log_n == 19 { Some(seq![55nat, 32, 23]) }
        else if log_n == 20 { Some(seq![55nat, 32, 23, 20]) }
        else if log_n == 21 { Some(seq![55nat, 32, 23, 19]) }
        else if log_n == 22 { Some(seq![55nat, 32, 23, 18]) }
        else if log_n == 23 { Some(seq![55nat, 32, 23, 18]) }
        else if log_n == 24 { Some(seq![55nat, 32, 23, 18, 16]) }
        else if log_n == 25 { Some(seq![55nat, 32, 23, 18, 15]) }
        else if log_n == 26 { Some(seq![55nat, 32, 23, 18, 15]) }
        else if log_n == 27 { Some(seq![55nat, 32, 23, 18, 15]) }
        else if log_n == 28 { Some(seq![55nat, 32, 23, 18, 15, 14]) }
        else if log_n == 29 { Some(seq![55nat, 32, 23, 18, 16, 14]) }
        else if log_n == 30 { Some(seq![55nat, 32, 23, 18, 16, 14]) }
        else { None }
    } else {
        None
    }
}

pub open spec fn spec_whir_ladder(mu: nat, log_inv_rate: nat) -> Option<Seq<SpecWhirLevel>> {
    if (SPEC_MIN_STACKED_LOG as nat) <= mu && mu <= (SPEC_MAX_STACKED_LOG as nat)
        && (SPEC_WHIR_MIN_LOG_INV_RATE as nat) <= log_inv_rate && log_inv_rate <= (SPEC_WHIR_MAX_LOG_INV_RATE as nat)
    {
        let geom = spec_ladder_shape(mu, log_inv_rate);
        match spec_whir_query_table(log_inv_rate, mu) {
            None => None,
            Some(qs) => {
                if geom.len() == qs.len() {
                    Some(Seq::new(geom.len(), |i: int| SpecWhirLevel {
                        fold: geom[i].0,
                        log_inv_rate: geom[i].1,
                        queries: qs[i],
                    }))
                } else {
                    None
                }
            }
        }
    } else {
        None
    }
}

pub open spec fn spec_sample_queries_aux(
    depth: nat,
    remaining: nat,
    st: SpecState,
) -> (Seq<u64>, SpecState)
    decreases remaining,
{
    if remaining == 0 || depth == 0 || depth > 64 {
        (Seq::empty(), st)
    } else {
        let (e, st1) = spec_sample(st);
        let bits: nat = (e.c0 as nat) + pow2(64) * (e.c1 as nat);
        let per_sample: nat = 128nat / depth;
        let n: nat = if per_sample < remaining { per_sample } else { remaining };
        if n == 0 {
            (Seq::empty(), st1)
        } else {
            let chunk = Seq::new(n, |c: int| ((bits / pow2((c as nat) * depth)) % pow2(depth)) as u64);
            let (rest, st2) = spec_sample_queries_aux(depth, (remaining - n) as nat, st1);
            (chunk + rest, st2)
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_sample_queries(depth: nat, count: nat, st: SpecState) -> (Seq<u64>, SpecState) {
    spec_sample_queries_aux(depth, count, st)
}

pub open spec fn spec_ext_row(words: Seq<K>) -> Seq<E> {
    Seq::new(words.len() / 2, |i: int| E { c0: words[2 * i].0, c1: words[2 * i + 1].0 })
}

pub open spec fn spec_lanes_of(index: nat, row: Seq<K>) -> Seq<E> {
    if index == 0 {
        Seq::new(row.len(), |i: int| E { c0: row[row.len() - 1 - i].0, c1: 0u64 })
    } else {
        spec_ext_row(row)
    }
}

pub open spec fn spec_subspace_roots_aux(n: nat, last: u64, layer: Seq<u64>) -> Seq<u64>
    decreases n,
{
    if n == 0 || layer.len() == 0 {
        Seq::empty()
    } else {
        let next = Seq::new(layer.len(), |i: int| k_add_spec(k_mul_spec(layer[i], layer[i]), k_mul_spec(last, layer[i])));
        seq![next[0]] + spec_subspace_roots_aux((n - 1) as nat, next[0], next.subrange(1, next.len() as int))
    }
}

pub open spec fn spec_subspace_roots(log_n: nat) -> Seq<u64> {
    let init = Seq::new(log_n, |i: int| pow2((i + 1) as nat) as u64);
    seq![1u64] + spec_subspace_roots_aux(log_n, 1u64, init)
}

pub open spec fn spec_k_inv(a: u64) -> u64 {
    if a == 0 { 0u64 } else { k_pow_spec(a, (pow2(64) - 2) as nat) }
}

pub open spec fn spec_subspace_at_aux(roots: Seq<u64>, basis: u64) -> Seq<K>
    decreases roots.len(),
{
    if roots.len() == 0 {
        Seq::empty()
    } else {
        let root = roots[0];
        let inv = spec_k_inv(root);
        let val = K(k_mul_spec(basis, inv));
        let next_basis = k_add_spec(k_mul_spec(basis, basis), k_mul_spec(root, basis));
        seq![val] + spec_subspace_at_aux(roots.subrange(1, roots.len() as int), next_basis)
    }
}

#[verifier::opaque]
pub open spec fn spec_subspace_at(mu: nat, x: u64) -> Seq<K> {
    spec_subspace_at_aux(spec_subspace_roots(mu), x)
}

pub open spec fn spec_novel_basis_elem(what: Seq<K>, c: nat, bits: nat) -> u64
    decreases bits,
{
    if bits == 0 {
        1u64
    } else {
        let prev = spec_novel_basis_elem(what, c, (bits - 1) as nat);
        if ((c / pow2((bits - 1) as nat)) % 2) == 1 {
            k_mul_spec(prev, what[(bits - 1) as int].0)
        } else {
            prev
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_novel_eval(coefficients: Seq<E>, what: Seq<K>) -> E {
    e_sum_spec(Seq::new(coefficients.len(), |c: int|
        e_mul_spec(coefficients[c], E { c0: spec_novel_basis_elem(what, c as nat, what.len()), c1: 0u64 })
    ))
}

pub open spec fn spec_fold_lanes(x: u64, round: SpecFoldRound, vals: Seq<E>) -> Seq<E> {
    let factor = e_add_spec(round.alpha, e_mul_spec(round.beta, E { c0: x, c1: 0u64 }));
    Seq::new(vals.len() / 2, |i: int| e_add_spec(vals[2 * i + 1], e_mul_spec(factor, vals[2 * i])))
}

#[verifier::opaque]
pub open spec fn spec_fold_row(values: Seq<E>, x: u64, rounds: Seq<SpecFoldRound>) -> E
    decreases rounds.len(),
{
    if rounds.len() == 0 {
        if values.len() > 0 { values[0] } else { e_zero() }
    } else {
        spec_fold_row(
            spec_fold_lanes(x, rounds[0], values),
            x,
            rounds.subrange(1, rounds.len() as int),
        )
    }
}

pub open spec fn spec_induced_term(point: Seq<E>, what: Seq<K>) -> E
    decreases point.len(),
{
    if point.len() == 0 {
        e_one()
    } else {
        let n = (point.len() - 1) as int;
        let factor = e_add_spec(e_one(), e_mul_spec(point[n], E { c0: k_add_spec(1u64, what[n].0), c1: 0u64 }));
        e_mul_spec(spec_induced_term(point.subrange(0, n), what), factor)
    }
}

#[verifier::opaque]
pub open spec fn spec_induced_weight(
    message_log: nat,
    queries: Seq<u64>,
    query_weights: Seq<E>,
    point: Seq<E>,
) -> E {
    e_sum_spec(Seq::new(queries.len(), |i: int|
        e_mul_spec(query_weights[i], spec_induced_term(point, spec_subspace_at(message_log, queries[i])))
    ))
}

#[verifier::opaque]
pub open spec fn spec_eval_glued_weight(w: SpecGluedWeight, point: Seq<E>) -> E {
    match w {
        SpecGluedWeight::Eq { point: p } => eq_eval_spec(p, point),
        SpecGluedWeight::Induced { message_log, queries, query_weights } =>
            spec_induced_weight(message_log, queries, query_weights, point),
    }
}

#[verifier::opaque]
pub open spec fn spec_eval_stack_weight(w: SpecStackWeight, point: Seq<E>) -> E {
    match w {
        SpecStackWeight::Eq { point: p } => eq_eval_spec(p, point),
        SpecStackWeight::RingSwitch { point: r, coefficients } =>
            spec_ring_weight(r, point, coefficients),
        SpecStackWeight::PlacedRingSwitch { placement, point: r, coefficients } =>
            e_mul_spec(
                spec_placement_eq_above(placement, point),
                spec_ring_weight(r, point.subrange(0, placement.variables as int), coefficients),
            ),
    }
}

#[verifier::opaque]
pub open spec fn spec_eval_basis(claims: Seq<SpecStackClaim>, scales: Seq<E>, point: Seq<E>) -> E {
    e_sum_spec(Seq::new(claims.len(), |i: int|
        e_mul_spec(scales[i], spec_eval_stack_weight(claims[i].weight, point))
    ))
}

#[verifier::opaque]
pub open spec fn spec_fold_round(ws: SpecWhirState, st: SpecState) -> Option<(SpecWhirState, SpecFoldRound, SpecState)> {
    match spec_read_scalars(st, 4) {
        None => None,
        Some((sc, st1)) => match spec_grind(st1, (SPEC_WHIR_FOLD_GRINDING_BITS as nat)) {
            None => None,
            Some(st2) => {
                let (alpha, st3) = spec_sample(st2);
                let (beta, st4) = spec_sample(st3);
                let u0 = sc[0];
                let w = sc[1];
                let c0 = sc[2];
                let c1 = sc[3];
                let next_claim = e_add_spec(
                    e_add_spec(
                        e_add_spec(
                            e_add_spec(u0, e_mul_spec(alpha, e_add_spec(u0, ws.claim))),
                            e_mul_spec(e_mul_spec(alpha, alpha), w),
                        ),
                        e_mul_spec(beta, c0),
                    ),
                    e_mul_spec(e_mul_spec(alpha, beta), e_add_spec(c0, c1)),
                );
                let ws1 = SpecWhirState {
                    claim: next_claim,
                    alphas: ws.alphas.push(alpha),
                    glued: ws.glued,
                };
                Some((ws1, SpecFoldRound { alpha, beta }, st4))
            }
        },
    }
}

pub open spec fn spec_fold_rounds(
    n: nat,
    ws: SpecWhirState,
    st: SpecState,
) -> Option<(SpecWhirState, Seq<SpecFoldRound>, SpecState)>
    decreases n,
{
    if n == 0 {
        Some((ws, Seq::empty(), st))
    } else {
        match spec_fold_round(ws, st) {
            None => None,
            Some((ws1, r, st1)) => match spec_fold_rounds((n - 1) as nat, ws1, st1) {
                None => None,
                Some((ws2, rs, st2)) => Some((ws2, seq![r] + rs, st2)),
            },
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_read_ood(vars: nat, bits: nat, st: SpecState) -> Option<(Seq<E>, E, SpecState)> {
    match spec_grind(st, bits) {
        None => None,
        Some(st1) => {
            let (z, st2) = spec_samples(st1, vars);
            match spec_read_scalar(st2) {
                None => None,
                Some((v, st3)) => Some((z, v, st3)),
            }
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_whir_final_queries_ok(
    index: nat,
    mu: nat,
    queries: Seq<u64>,
    rows: Seq<Seq<K>>,
    rounds: Seq<SpecFoldRound>,
    folded: Seq<E>,
) -> bool {
    forall|i: int| 0 <= i < queries.len() ==>
        spec_fold_row(spec_lanes_of(index, rows[i]), queries[i], rounds)
            == spec_novel_eval(folded, spec_subspace_at(mu, queries[i]))
}

pub open spec fn spec_whir_levels(
    log_n: nat,
    lane_folds: nat,
    lanes: nat,
    claims: Seq<SpecStackClaim>,
    scales: Seq<E>,
    index: nat,
    levels: Seq<SpecWhirLevel>,
    root: Seq<u8>,
    ws: SpecWhirState,
    st: SpecState,
) -> Option<SpecState>
    decreases levels.len(),
{
    if levels.len() == 0 {
        None
    } else {
        let level = levels[0];
        let rest = levels.subrange(1, levels.len() as int);
        match spec_fold_rounds(level.fold, ws, st) {
            None => None,
            Some((ws1, rounds, st1)) => {
                let mu = (log_n - ws1.alphas.len()) as nat;
                let depth = mu + level.log_inv_rate;
                let leaf_words: nat = if index == 0 { pow2(level.fold) } else { 2 * pow2(level.fold) };
                let row_words: nat = if index == 0 { lanes } else { leaf_words };
                if rest.len() == 0 {
                    // Final level
                    match spec_read_scalars(st1, pow2(mu) + level.fold) {
                        None => None,
                        Some((folded, st2)) => match spec_grind(st2, (SPEC_WHIR_QUERY_GRINDING_BITS as nat)) {
                            None => None,
                            Some(st3) => {
                                let (queries, st4) = spec_sample_queries(depth, level.queries, st3);
                                match spec_merkle_open(st4, root, pow2(depth) as u64, queries, row_words, leaf_words) {
                                    None => None,
                                    Some((rows, st5)) => {
                                        if !spec_whir_final_queries_ok(index, mu, queries, rows, rounds, folded) {
                                            None
                                        } else {
                                            let eqs = Seq::new(mu, |_i: int| None::<E>);
                                            match spec_sumcheck(st5, ws1.claim, 3, eqs) {
                                                None => None,
                                                Some((tail, claim_end, st6)) => {
                                                    let point = ws1.alphas + tail;
                                                    let rotated = point.subrange(lane_folds as int, point.len() as int)
                                                        + point.subrange(0, lane_folds as int);
                                                    let base_w = spec_eval_basis(claims, scales, rotated);
                                                    let glued_sum = e_sum_spec(Seq::new(ws1.glued.len(), |i: int| {
                                                        let g = ws1.glued[i];
                                                        e_mul_spec(
                                                            g.scalar,
                                                            spec_eval_glued_weight(g.weight, point.subrange(g.fold_start as int, point.len() as int)),
                                                        )
                                                    }));
                                                    let weight = e_add_spec(base_w, glued_sum);
                                                    let low_eval = mle_eval_spec(folded.subrange(0, pow2(mu) as int), tail);
                                                    if e_mul_spec(weight, low_eval) == claim_end {
                                                        Some(st6)
                                                    } else {
                                                        None
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        },
                    }
                } else {
                    // Non-final level
                    match spec_read_scalars(st1, 2) {
                        None => None,
                        Some((halves, st2)) => {
                            let next_root = spec_digest_from_halves(halves[0], halves[1]);
                            match spec_read_scalars(st2, level.fold) {
                                None => None,
                                Some((high, st3)) => match spec_read_ood(mu, (SPEC_WHIR_OOD_GRINDING_BITS as nat), st3) {
                                    None => None,
                                    Some((ood_point, ood_value, st4)) => match spec_grind(st4, (SPEC_WHIR_QUERY_GRINDING_BITS as nat)) {
                                        None => None,
                                        Some(st5) => {
                                            let (queries, st6) = spec_sample_queries(depth, level.queries, st5);
                                            let (lam, st7) = spec_sample(st6);
                                            let q_weights = spec_powers(lam, queries.len());
                                            match spec_merkle_open(st7, root, pow2(depth) as u64, queries, row_words, leaf_words) {
                                                None => None,
                                                Some((rows, st8)) => {
                                                    let batched = e_sum_spec(Seq::new(queries.len(), |i: int| {
                                                        let what = spec_subspace_at(mu, queries[i]);
                                                        let folded_row = spec_fold_row(spec_lanes_of(index, rows[i]), queries[i], rounds);
                                                        let corr = e_mul_spec(spec_novel_eval(high, what), E { c0: what[mu as int].0, c1: 0u64 });
                                                        e_mul_spec(q_weights[i], e_add_spec(folded_row, corr))
                                                    }));
                                                    let lam2 = e_mul_spec(lam, lam);
                                                    let ws2 = SpecWhirState {
                                                        claim: e_add_spec(
                                                            e_add_spec(ws1.claim, e_mul_spec(lam, ood_value)),
                                                            e_mul_spec(lam2, batched),
                                                        ),
                                                        alphas: ws1.alphas,
                                                        glued: ws1.glued
                                                            .push(SpecGluedClaim {
                                                                scalar: lam,
                                                                fold_start: ws1.alphas.len(),
                                                                weight: SpecGluedWeight::Eq { point: ood_point },
                                                            })
                                                            .push(SpecGluedClaim {
                                                                scalar: lam2,
                                                                fold_start: ws1.alphas.len(),
                                                                weight: SpecGluedWeight::Induced {
                                                                    message_log: mu,
                                                                    queries,
                                                                    query_weights: q_weights,
                                                                },
                                                            }),
                                                    };
                                                    spec_whir_levels(
                                                        log_n,
                                                        lane_folds,
                                                        lanes,
                                                        claims,
                                                        scales,
                                                        index + 1,
                                                        rest,
                                                        next_root,
                                                        ws2,
                                                        st8,
                                                    )
                                                }
                                            }
                                        }
                                    },
                                },
                            }
                        }
                    }
                }
            }
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_verify_whir(
    log_n: nat,
    lanes: nat,
    log_inv_rate: nat,
    target: E,
    root: Seq<u8>,
    claims: Seq<SpecStackClaim>,
    scales: Seq<E>,
    st: SpecState,
) -> Option<SpecState> {
    match spec_whir_ladder(log_n, log_inv_rate) {
        None => None,
        Some(levels) => {
            let ws0 = SpecWhirState { claim: target, alphas: Seq::empty(), glued: Seq::empty() };
            spec_whir_levels(log_n, levels[0].fold, lanes, claims, scales, 0, levels, root, ws0, st)
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_verify_stacked_opening(
    root: Seq<u8>,
    stack_log: nat,
    lanes: nat,
    log_inv_rate: nat,
    claims: Seq<SpecStackClaim>,
    st: SpecState,
) -> Option<SpecState> {
    if claims.len() > (SPEC_MAX_STACKED_CLAIMS as nat) {
        None
    } else {
        let (chal, st1) = spec_sample(st);
        let scales = spec_powers(chal, claims.len());
        let values = Seq::new(claims.len(), |i: int| claims[i].value);
        let target = dot_spec(scales, values);
        spec_verify_whir(stack_log, lanes, log_inv_rate, target, root, claims, scales, st1)
    }
}

// ============================================================================
// Section 6: Keccak GKR Reduction (mirroring `Keccak.lean:35-204`)
// ============================================================================

pub struct SpecKeccakShape {
    pub log_steps: nat,
    pub depth: nat,
}

pub struct SpecKeccakClaim {
    pub value: E,
    pub mu: Seq<E>,
    pub point: Seq<E>,
    pub weights: Seq<E>,
}

pub struct SpecKeccakOpenings {
    pub output_claim: Option<(Seq<E>, E)>,
    pub input_point: Seq<E>,
    pub input_slices: Seq<E>,
}

pub open spec fn spec_rmfe_embed(i: nat) -> u64 {
    if i == 0 { 0x40c50bu64 } else if i == 1 { 0x7f79f2u64 }
    else if i == 2 { 0x4b4e0au64 } else if i == 3 { 0x72740cu64 }
    else if i == 4 { 0x5357dau64 } else if i == 5 { 0x1d1c9eu64 }
    else if i == 6 { 0x04be6eu64 } else if i == 7 { 0x785246u64 }
    else if i == 8 { 0x097cdcu64 } else if i == 9 { 0x109e7eu64 }
    else if i == 10 { 0x1f1454u64 } else if i == 11 { 0x213cfcu64 }
    else if i == 12 { 0x4cfcc8u64 } else if i == 13 { 0x775770u64 }
    else if i == 14 { 0x187386u64 } else { 0x818a16u64 }
}

pub open spec fn spec_rmfe_project(i: nat) -> u64 {
    if i == 0 { 0x1u64 } else if i == 1 { 0x7fffffffffffu64 }
    else if i == 2 { 0x274e9d3a74e9u64 } else if i == 3 { 0x1d3a74e9d3a7u64 }
    else if i == 4 { 0x65cb972e5cb9u64 } else if i == 5 { 0x5cb972e5cb97u64 }
    else if i == 6 { 0x6690aec7cd21u64 } else if i == 7 { 0x5d8f9a42bb1fu64 }
    else if i == 8 { 0x73485763e690u64 } else if i == 9 { 0x3750967c6ea1u64 }
    else if i == 10 { 0x12cf8dd4259fu64 } else if i == 11 { 0x1ba84b3e3750u64 }
    else if i == 12 { 0x0ad0c9f715a1u64 } else if i == 13 { 0x064fb8ad0c9fu64 }
    else if i == 14 { 0x456864fb8ad0u64 } else { 0x400000000000u64 }
}

pub open spec fn spec_keccak_along(j: nat, k: nat) -> nat {
    let lane = j / 64;
    let z = j % 64;
    64 * (((lane % 5) + k) % 5 + 5 * (lane / 5)) + z
}

#[verifier::opaque]
pub open spec fn spec_keccak_linear_transpose(w: Seq<E>) -> Seq<E> {
    let g = Seq::new((SPEC_KECCAK_BITS as nat), |j: int| {
        let lane = (j / 64) as nat;
        let z = (j % 64) as nat;
        let dst = 64 * keccak_pi_spec(lane) + (z + (KECCAK_RHO[lane as int] as nat)) % 64;
        w[dst as int]
    });
    let col = |x: nat, z: nat| -> E {
        e_sum_spec(Seq::new(5, |y: int| g[(64 * (x + 5 * (y as nat)) + z) as int]))
    };
    Seq::new((SPEC_KECCAK_BITS as nat), |j: int| {
        let x = ((j / 64) % 5) as nat;
        let z = (j % 64) as nat;
        e_add_spec(
            e_add_spec(g[j], col((x + 1) % 5, z)),
            col((x + 4) % 5, (z + 1) % 64),
        )
    })
}

#[verifier::opaque]
pub open spec fn spec_keccak_instance_weights(s: E) -> Seq<E> {
    let s_pows = spec_powers(s, (SPEC_KECCAK_EMBED_BITS as nat));
    Seq::new(16, |i: int| {
        let e = spec_rmfe_embed(i as nat);
        e_sum_spec(Seq::new((SPEC_KECCAK_EMBED_BITS as nat), |b: int|
            if ((e as nat) / pow2(b as nat)) % 2 == 1 { s_pows[b] } else { e_zero() }
        ))
    })
}

#[verifier::opaque]
pub open spec fn spec_keccak_product_ok(
    shape: SpecKeccakShape,
    step: nat,
    claim: SpecKeccakClaim,
    product: Seq<E>,
) -> bool {
    let pack_bits = (shape.log_steps - 4) as nat;
    let segs = (ROUNDS as nat) / shape.depth;
    let projected = e_sum_spec(Seq::new((SPEC_KECCAK_PRODUCT_BITS as nat), |c: int| {
        let coeff = e_sum_spec(Seq::new(16, |i: int|
            if ((spec_rmfe_project(i as nat) as nat) / pow2(c as nat)) % 2 == 1 {
                claim.mu[i]
            } else {
                e_zero()
            }
        ));
        e_mul_spec(coeff, product[c])
    }));
    let seg_eq = eq_kernel_spec(claim.point.subrange(pack_bits as int, claim.point.len() as int));
    let iota = e_sum_spec(Seq::new(segs, |seg: int| {
        let rc = KECCAK_RC[(shape.depth * ((seg as nat) + 1) - step - 1) as int];
        let bit_sum = e_sum_spec(Seq::new(64, |z: int|
            if ((rc as nat) / pow2(z as nat)) % 2 == 1 { claim.weights[z] } else { e_zero() }
        ));
        e_mul_spec(seg_eq[seg], bit_sum)
    }));
    e_add_spec(projected, e_mul_spec(iota, e_sum_spec(claim.mu))) == claim.value
}

#[verifier::opaque]
pub open spec fn spec_keccak_local_ok(
    local_pt: Seq<E>,
    claim_weights: Seq<E>,
    kappa: E,
    t: Seq<E>,
    val2: E,
) -> bool {
    let eq = eq_kernel_spec(local_pt);
    let w_dot = dot_spec(eq.subrange(0, (SPEC_KECCAK_BITS as nat) as int), claim_weights);
    let chi_term = e_add_spec(
        e_mul_spec(kappa, t[0]),
        e_mul_spec(e_add_spec(kappa, t[1]), t[2]),
    );
    e_mul_spec(w_dot, chi_term) == val2
}

#[verifier::opaque]
pub open spec fn spec_keccak_pre_w(local_pt: Seq<E>, beta: E) -> Seq<E> {
    let eq = eq_kernel_spec(local_pt);
    Seq::new((SPEC_KECCAK_BITS as nat), |j: int| {
        let a4 = spec_keccak_along(j as nat, 4) as int;
        let a3 = spec_keccak_along(j as nat, 3) as int;
        e_add_spec(
            eq[j],
            e_mul_spec(beta, e_add_spec(eq[a4], e_mul_spec(beta, eq[a3]))),
        )
    })
}

#[verifier::opaque]
pub open spec fn spec_verify_keccak_layer(
    shape: SpecKeccakShape,
    step: nat,
    claim: SpecKeccakClaim,
    st: SpecState,
) -> Option<(SpecKeccakClaim, SpecState)> {
    match spec_read_scalars(st, (SPEC_KECCAK_PRODUCT_BITS as nat)) {
        None => None,
        Some((product, st1)) => {
            if !spec_keccak_product_ok(shape, step, claim, product) {
                None
            } else {
                match spec_grind(st1, spec_grinding_bits(((SPEC_KECCAK_PRODUCT_BITS as nat) - 1) as nat)) {
                    None => None,
                    Some(st2) => {
                        let (s, st3) = spec_sample(st2);
                        let mu = spec_keccak_instance_weights(s);
                        let kappa = e_sum_spec(mu);
                        let eqs = Seq::new(claim.point.len(), |i: int| Some(claim.point[i]));
                        match spec_sumcheck(st3, poly_eval_spec(product, s), 3, eqs) {
                            None => None,
                            Some((point, val1, st4)) => {
                                let loc_eqs = Seq::new((SPEC_KECCAK_LOCAL_BITS as nat), |_i: int| None::<E>);
                                match spec_sumcheck(st4, val1, 4, loc_eqs) {
                                    None => None,
                                    Some((local_pt, val2, st5)) => match spec_read_scalars(st5, 3) {
                                        None => None,
                                        Some((t, st6)) => {
                                            if !spec_keccak_local_ok(local_pt, claim.weights, kappa, t, val2) {
                                                None
                                            } else {
                                                match spec_grind(st6, spec_grinding_bits(2)) {
                                                    None => None,
                                                    Some(st7) => {
                                                        let (beta, st8) = spec_sample(st7);
                                                        let pre_w = spec_keccak_pre_w(local_pt, beta);
                                                        let next_val = e_add_spec(
                                                            t[0],
                                                            e_mul_spec(beta, e_add_spec(t[1], e_mul_spec(beta, t[2]))),
                                                        );
                                                        Some((SpecKeccakClaim {
                                                            value: next_val,
                                                            mu,
                                                            point,
                                                            weights: spec_keccak_linear_transpose(pre_w),
                                                        }, st8))
                                                    }
                                                }
                                            }
                                        }
                                    },
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

pub open spec fn spec_keccak_layers(
    shape: SpecKeccakShape,
    step: nat,
    claim: SpecKeccakClaim,
    st: SpecState,
) -> Option<(SpecKeccakClaim, SpecState)>
    decreases shape.depth - step,
{
    if step >= shape.depth {
        Some((claim, st))
    } else {
        match spec_verify_keccak_layer(shape, step, claim, st) {
            None => None,
            Some((c1, st1)) => spec_keccak_layers(shape, step + 1, c1, st1),
        }
    }
}

pub open spec fn spec_keccak_slot_bits(shape: SpecKeccakShape) -> nat {
    let segs = (ROUNDS as nat) / shape.depth;
    spec_log2_ceil((STATE_LANES as nat) * segs)
}

pub open spec fn spec_keccak_slot_weight_cell(
    shape: SpecKeccakShape,
    claim: SpecKeccakClaim,
    first: nat,
    count: nat,
    slot: nat,
    z: nat,
) -> E {
    let seg_eq = eq_kernel_spec(claim.point.subrange((shape.log_steps - 4) as int, claim.point.len() as int));
    if slot >= 25 * first && slot < 25 * (first + count) {
        let seg = ((slot - 25 * first) / 25) as int;
        let lane = ((slot - 25 * first) % 25) as int;
        e_mul_spec(seg_eq[seg], claim.weights[64 * lane + (z as int)])
    } else {
        e_zero()
    }
}

#[verifier::opaque]
pub open spec fn spec_keccak_open(
    shape: SpecKeccakShape,
    claim: SpecKeccakClaim,
    first: nat,
    count: nat,
    value: E,
    st: SpecState,
) -> Option<(Seq<E>, Seq<E>, E, SpecState)> {
    let sb = spec_keccak_slot_bits(shape);
    let eqs = Seq::new(sb, |_i: int| None::<E>);
    match spec_sumcheck(st, value, 3, eqs) {
        None => None,
        Some((slot_pt, val_end, st1)) => {
            let slot_eq = eq_kernel_spec(slot_pt);
            let weights = Seq::new(64, |z: int|
                e_sum_spec(Seq::new(pow2(sb), |s: int|
                    e_mul_spec(slot_eq[s], spec_keccak_slot_weight_cell(shape, claim, first, count, s as nat, z as nat))
                ))
            );
            Some((slot_pt, weights, val_end, st1))
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_verify_keccak(
    shape: SpecKeccakShape,
    inst: Seq<E>,
    output: Seq<E>,
    st: SpecState,
) -> Option<(SpecKeccakOpenings, SpecState)> {
    let segs = (ROUNDS as nat) / shape.depth;
    let seg_bits = spec_log2_ceil(segs);
    let pack_bits = (shape.log_steps - 4) as nat;
    match spec_grind(st, spec_grinding_bits(seg_bits + (SPEC_KECCAK_LANE_BITS as nat))) {
        None => None,
        Some(st1) => {
            let (segment, st2) = spec_samples(st1, seg_bits);
            let (lane_pt, st3) = spec_samples(st2, (SPEC_KECCAK_LANE_BITS as nat));
            let step_comm = if segs > 1 {
                spec_read_scalar(st3)
            } else {
                Some((e_zero(), st3))
            };
            match step_comm {
                None => None,
                Some((committed, st4)) => {
                    let lanes = eq_kernel_spec(lane_pt);
                    let w0 = Seq::new((SPEC_KECCAK_BITS as nat), |j: int|
                        e_mul_spec(lanes[j / 64], E { c0: pow2((j % 64) as nat) as u64, c1: 0u64 })
                    );
                    let seg_eq = eq_kernel_spec(segment);
                    let last = e_mul_spec(seg_eq[(segs - 1) as int], dot_spec(lanes.subrange(0, 25), output));
                    let first_claim = SpecKeccakClaim {
                        value: e_add_spec(committed, last),
                        mu: eq_kernel_spec(inst.subrange(0, 4)),
                        point: inst.subrange(4, inst.len() as int) + segment,
                        weights: w0,
                    };
                    match spec_keccak_layers(shape, 0, first_claim, st4) {
                        None => None,
                        Some((claim, st5)) => {
                            let out_res: Option<(Option<(Seq<E>, E)>, SpecState)> = if segs > 1 {
                                match spec_keccak_open(shape, first_claim, 1, (segs - 1) as nat, committed, st5) {
                                    None => None,
                                    Some((out_slot, out_w, out_val, st6)) => match spec_read_scalar(st6) {
                                        None => None,
                                        Some((word, st7)) => {
                                            if e_mul_spec(out_w[0], word) == out_val {
                                                Some((Some((inst + out_slot, word)), st7))
                                            } else {
                                                None
                                            }
                                        }
                                    },
                                }
                            } else {
                                Some((None, st5))
                            };
                            match out_res {
                                None => None,
                                Some((output_claim, st8)) => {
                                    let eqs4 = Seq::new(4, |_i: int| None::<E>);
                                    match spec_sumcheck(st8, claim.value, 3, eqs4) {
                                        None => None,
                                        Some((low, val1, st9)) => {
                                            match spec_keccak_open(shape, claim, 0, segs, val1, st9) {
                                                None => None,
                                                Some((slot, weights, val2, st10)) => match spec_read_scalars(st10, (SPEC_K_BITS as nat)) {
                                                    None => None,
                                                    Some((slices, st11)) => {
                                                        if e_mul_spec(mle_eval_spec(claim.mu, low), dot_spec(weights, slices)) == val2 {
                                                            Some((SpecKeccakOpenings {
                                                                output_claim,
                                                                input_point: low + claim.point.subrange(0, pack_bits as int) + slot,
                                                                input_slices: slices,
                                                            }, st11))
                                                        } else {
                                                            None
                                                        }
                                                    }
                                                },
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// ============================================================================
// Section 7: LeanISA Tables, Layout, Bus Balance & Table Sumcheck
// ============================================================================

/// Pure degree-<=2 symbolic polynomial over a table's local columns.
pub struct SpecForm {
    pub terms: Seq<(Seq<nat>, E)>,
}

pub open spec fn spec_monomial_eval(mon: Seq<nat>, cols: Seq<E>) -> E
    decreases mon.len(),
{
    if mon.len() == 0 {
        e_one()
    } else {
        e_mul_spec(spec_monomial_eval(mon.subrange(0, mon.len() - 1), cols), cols[mon[mon.len() - 1] as int])
    }
}

pub open spec fn spec_form_eval(f: SpecForm, cols: Seq<E>) -> E {
    e_sum_spec(Seq::new(f.terms.len(), |i: int| e_mul_spec(f.terms[i].1, spec_monomial_eval(f.terms[i].0, cols))))
}

pub open spec fn spec_form_zero() -> SpecForm {
    SpecForm { terms: Seq::empty() }
}

pub open spec fn spec_form_const(v: E) -> SpecForm {
    SpecForm { terms: seq![(Seq::empty(), v)] }
}

pub open spec fn spec_form_col(idx: nat, exp: nat) -> SpecForm {
    SpecForm { terms: seq![(seq![idx], spec_gpow(exp))] }
}

pub open spec fn spec_form_prod(a: nat, b: nat, exp: nat) -> SpecForm {
    let lo = if a <= b { a } else { b };
    let hi = if a <= b { b } else { a };
    SpecForm { terms: seq![(seq![lo, hi], spec_gpow(exp))] }
}

pub open spec fn spec_form_add_scaled(f: SpecForm, other: SpecForm, w: E) -> SpecForm {
    let scaled = Seq::new(other.terms.len(), |i: int| (other.terms[i].0, e_mul_spec(w, other.terms[i].1)));
    SpecForm { terms: f.terms + scaled }
}

pub open spec fn spec_form_add(a: SpecForm, b: SpecForm) -> SpecForm {
    spec_form_add_scaled(a, b, e_one())
}

pub open spec fn spec_form_sum(fs: Seq<SpecForm>) -> SpecForm
    decreases fs.len(),
{
    if fs.len() == 0 {
        spec_form_zero()
    } else {
        spec_form_add(spec_form_sum(fs.subrange(0, fs.len() - 1)), fs[fs.len() - 1])
    }
}

pub struct SpecBusBlock {
    pub log_rows: nat,
    pub rows: nat,
    pub coordinates: Seq<SpecForm>,
    pub owner: nat,
}

pub struct SpecBusLayout {
    pub depth: nat,
    pub framework: Seq<SpecPlacement>,
    pub tables: Seq<SpecPlacement>,
}

pub struct SpecColumnClaim {
    pub column: nat,
    pub point: Seq<E>,
    pub value: E,
}

pub struct SpecLayout {
    pub log_memory: nat,
    pub log_bytecode: nat,
    pub push: Seq<SpecBusBlock>,
    pub pull: Seq<SpecBusBlock>,
    pub count: Seq<SpecBusBlock>,
    pub placements: Seq<Option<SpecPlacement>>,
    pub stack_log: nat,
    pub stack_lanes: nat,
    pub table_log_heights: Seq<nat>,
}

pub struct SpecBusResult {
    pub claims: Seq<SpecColumnClaim>,
    pub bytecode_point: Seq<E>,
    pub bytecode_value: E,
    pub point: Seq<E>,
    pub forms: Seq<Seq<SpecForm>>,
    pub totals: Seq<E>,
}

pub open spec fn spec_table_width(op: nat) -> nat {
    if op == 0 { 13 }
    else if op == 1 { 13 }
    else if op == 2 { 7 }
    else if op == 3 { 14 }
    else if op == 4 { 14 }
    else { 92 }
}

pub open spec fn spec_table_n_constraints(op: nat) -> nat {
    if op == (SPEC_OP_JUMP as nat) { 2 } else { 0 }
}

pub open spec fn spec_table_log_floor(op: nat) -> nat {
    if op == (SPEC_OP_KECCAK as nat) { (SPEC_KECCAK_MIN_STEPS_LOG as nat) } else { 0 }
}

pub open spec fn spec_global_column_base(op: nat) -> nat {
    if op == 0 { 5 }
    else if op == 1 { 18 }
    else if op == 2 { 31 }
    else if op == 3 { 38 }
    else if op == 4 { 52 }
    else { 66 }
}

pub open spec fn spec_table_constraints(op: nat, evals: Seq<E>) -> Seq<E> {
    if op == (SPEC_OP_JUMP as nat) {
        // JUMP columns: v_cond = 5, w = 12, b = 13
        let cond = evals[5];
        let inv = evals[12];
        let flag = evals[13];
        seq![
            e_add_spec(flag, e_mul_spec(cond, inv)),
            e_mul_spec(cond, e_add_spec(flag, e_one())),
        ]
    } else {
        Seq::empty()
    }
}

pub open spec fn spec_table_padding(op: nat) -> Seq<E> {
    let w = spec_table_width(op);
    if op == (SPEC_OP_KECCAK as nat) {
        let zero_out = keccak_f_spec(Seq::new(25, |_i: int| 0u64));
        Seq::new(w, |i: int|
            if (SPEC_KECCAK_OUT as nat) <= (i as nat) && (i as nat) < (SPEC_KECCAK_OUT as nat) + 25 {
                E { c0: zero_out[i - (SPEC_KECCAK_OUT as int)], c1: 0u64 }
            } else {
                e_zero()
            }
        )
    } else {
        Seq::new(w, |_i: int| e_zero())
    }
}

/// Pure bus flushes `(push_tuples, pull_tuples)` for each LeanISA table (mirroring `Layout.lean:264-390`).
pub open spec fn spec_flush_state_derived(pc: nat, fp: nat, npc: SpecForm, nfp: SpecForm) -> (Seq<SpecForm>, Seq<SpecForm>) {
    (
        seq![spec_form_const(spec_sep_state()), npc, nfp],
        seq![spec_form_const(spec_sep_state()), spec_form_col(pc, 0), spec_form_col(fp, 0)],
    )
}

pub open spec fn spec_flush_state_step(pc: nat, fp: nat) -> (Seq<SpecForm>, Seq<SpecForm>) {
    spec_flush_state_derived(pc, fp, spec_form_col(pc, 1), spec_form_col(fp, 0))
}

pub open spec fn spec_flush_counted(
    pre: Seq<SpecForm>,
    counter: SpecForm,
    count: nat,
    suffix: Seq<SpecForm>,
) -> (Seq<SpecForm>, Seq<SpecForm>) {
    (pre + seq![counter] + suffix, pre + seq![spec_form_col(count, 0)] + suffix)
}

pub open spec fn spec_flush_bytecode(pc: nat, count: nat, opcode: nat, operands: Seq<SpecForm>) -> (Seq<SpecForm>, Seq<SpecForm>) {
    spec_flush_counted(
        seq![spec_form_const(spec_sep_bytecode()), spec_form_col(pc, 0)],
        spec_form_col(count, 1),
        count,
        seq![spec_form_const(spec_gpow(opcode))] + operands,
    )
}

pub open spec fn spec_flush_memory(addr: SpecForm, count: nat, vals: Seq<SpecForm>) -> (Seq<SpecForm>, Seq<SpecForm>) {
    spec_flush_counted(
        seq![spec_form_const(spec_sep_mem()), addr],
        spec_form_col(count, 1),
        count,
        vals,
    )
}

pub open spec fn spec_flush_memory_if(flag: nat, addr: SpecForm, count: nat, vals: Seq<SpecForm>) -> (Seq<SpecForm>, Seq<SpecForm>) {
    let counter = spec_form_sum(seq![
        spec_form_col(count, 0),
        spec_form_prod(flag, count, 1),
        spec_form_prod(flag, count, 0),
    ]);
    spec_flush_counted(seq![spec_form_const(spec_sep_mem()), addr], counter, count, vals)
}

pub open spec fn spec_flush_memory_cols(addr: SpecForm, count: nat, cols: Seq<nat>) -> (Seq<SpecForm>, Seq<SpecForm>) {
    let vals = Seq::new(2, |i: int|
        if i < cols.len() { spec_form_col(cols[i], 0) } else { spec_form_const(e_zero()) }
    );
    spec_flush_memory(addr, count, vals)
}

pub open spec fn spec_keccak_cell_lanes(odd: bool, cell: nat) -> (Option<nat>, Option<nat>) {
    if cell >= 9 || (odd && cell >= 1) {
        (Some((2 * cell - 1) as nat), Some(2 * cell))
    } else if odd {
        (None, Some(0))
    } else if cell == 8 {
        (Some(16), None)
    } else {
        (Some(2 * cell), Some(2 * cell + 1))
    }
}

pub open spec fn spec_layout_limb(even: Option<nat>, odd: Option<nat>, flag: nat, missing: Option<nat>) -> SpecForm {
    let a = match even { Some(x) => Some(x), None => missing };
    let b = match odd { Some(x) => Some(x), None => missing };
    if a == b {
        match a {
            None => spec_form_const(e_zero()),
            Some(x) => spec_form_col(x, 0),
        }
    } else {
        let s1 = match a {
            Some(x) => seq![spec_form_col(x, 0), spec_form_prod(flag, x, 0)],
            None => Seq::empty(),
        };
        let s2 = match b {
            Some(y) => seq![spec_form_prod(flag, y, 0)],
            None => Seq::empty(),
        };
        spec_form_sum(s1 + s2)
    }
}

pub open spec fn spec_table_flush_pairs(op: nat) -> Seq<(Seq<SpecForm>, Seq<SpecForm>)> {
    if op == (SPEC_OP_XOR as nat) || op == (SPEC_OP_MUL as nat) {
        // ARITH_COLUMNS: pc=0, fp=1, o_a=2, o_b=3, o_c=4, va_0=5, va_1=6, vb_0=7, vb_1=8, cnt_a=9, cnt_b=10, cnt_c=11, cnt_bc=12
        let res = if op == (SPEC_OP_MUL as nat) {
            seq![
                spec_form_sum(seq![spec_form_prod(5, 7, 0), spec_form_prod(6, 8, 0)]),
                spec_form_sum(seq![spec_form_prod(5, 8, 0), spec_form_prod(6, 7, 0), spec_form_prod(6, 8, 1)]),
            ]
        } else {
            seq![
                spec_form_add(spec_form_col(5, 0), spec_form_col(7, 0)),
                spec_form_add(spec_form_col(6, 0), spec_form_col(8, 0)),
            ]
        };
        seq![
            spec_flush_state_step(0, 1),
            spec_flush_bytecode(0, 12, op, seq![
                spec_form_col(2, 0), spec_form_col(3, 0), spec_form_col(4, 0),
                spec_form_const(e_zero()), spec_form_const(e_zero()),
            ]),
            spec_flush_memory_cols(spec_form_prod(1, 2, 0), 9, seq![5nat, 6]),
            spec_flush_memory_cols(spec_form_prod(1, 3, 0), 10, seq![7nat, 8]),
            spec_flush_memory(spec_form_prod(1, 4, 0), 11, res),
        ]
    } else if op == (SPEC_OP_SET as nat) {
        // SET_COLUMNS: pc=0, fp=1, o=2, k_0=3, k_1=4, cnt=5, cnt_bc=6
        seq![
            spec_flush_state_step(0, 1),
            spec_flush_bytecode(0, 6, (SPEC_OP_SET as nat), seq![
                spec_form_col(2, 0), spec_form_col(3, 0), spec_form_col(4, 0),
                spec_form_const(e_zero()), spec_form_const(e_zero()),
            ]),
            spec_flush_memory_cols(spec_form_prod(1, 2, 0), 5, seq![3nat, 4]),
        ]
    } else if op == (SPEC_OP_DEREF as nat) {
        // DEREF_COLUMNS: pc=0, fp=1, o1=2, o2=3, o3=4, f_pc=5, f_fp=6, ptr=7, v3_0=8, v3_1=9, cnt_ptr=10, cnt_target=11, cnt_local=12, cnt_bc=13
        let store = seq![
            spec_form_sum(seq![
                spec_form_col(8, 0), spec_form_prod(5, 8, 0), spec_form_prod(6, 8, 0),
                spec_form_prod(5, 0, 2), spec_form_prod(6, 1, 0),
            ]),
            spec_form_sum(seq![
                spec_form_col(9, 0), spec_form_prod(5, 9, 0), spec_form_prod(6, 9, 0),
            ]),
        ];
        seq![
            spec_flush_state_step(0, 1),
            spec_flush_bytecode(0, 13, (SPEC_OP_DEREF as nat), seq![
                spec_form_col(2, 0), spec_form_col(3, 0), spec_form_col(4, 0),
                spec_form_col(5, 0), spec_form_col(6, 0),
            ]),
            spec_flush_memory_cols(spec_form_prod(1, 2, 0), 10, seq![7nat]),
            spec_flush_memory(spec_form_prod(7, 3, 0), 11, store),
            spec_flush_memory_cols(spec_form_prod(1, 4, 0), 12, seq![8nat, 9]),
        ]
    } else if op == (SPEC_OP_JUMP as nat) {
        // JUMP_COLUMNS: pc=0, fp=1, o_c=2, o_d=3, o_f=4, v_cond=5, v_pc=6, v_fp=7, cnt_c=8, cnt_d=9, cnt_f=10, cnt_bc=11, w=12, b=13
        let npc = spec_form_add(spec_form_add(spec_form_prod(13, 6, 0), spec_form_prod(13, 0, 1)), spec_form_col(0, 1));
        let nfp = spec_form_add(spec_form_add(spec_form_prod(13, 7, 0), spec_form_prod(13, 1, 0)), spec_form_col(1, 0));
        seq![
            spec_flush_state_derived(0, 1, npc, nfp),
            spec_flush_bytecode(0, 11, (SPEC_OP_JUMP as nat), seq![
                spec_form_col(2, 0), spec_form_col(3, 0), spec_form_col(4, 0),
                spec_form_const(e_zero()), spec_form_const(e_zero()),
            ]),
            spec_flush_memory_cols(spec_form_prod(1, 2, 0), 8, seq![5nat]),
            spec_flush_memory_cols(spec_form_prod(1, 3, 0), 9, seq![6nat]),
            spec_flush_memory_cols(spec_form_prod(1, 4, 0), 10, seq![7nat]),
        ]
    } else {
        // KECCAK: pc=0, fp=1, o_m=2..6, o_tail=6, o_b8=7, o_cap=8, o_out=9, odd_in=10, odd_out=11, out_two=12, out_all=13, free=14
        let bc_ops = Seq::new(12, |i: int| spec_form_col((2 + i) as nat, 0));
        let reads = Seq::new(13, |cell: int| {
            let c = cell as nat;
            let addr = if c < 4 { spec_form_prod(1, 2 + c, 0) }
                else if c < 8 { spec_form_prod(1, 6, (c - 4) as nat) }
                else if c == 8 { spec_form_prod(1, 7, 0) }
                else { spec_form_prod(1, 8, (c - 9) as nat) };
            let ev = spec_keccak_cell_lanes(false, c);
            let od = spec_keccak_cell_lanes(true, c);
            let lo = spec_layout_limb(
                match ev.0 { Some(l) => Some((SPEC_KECCAK_IN as nat) + l), None => None },
                match od.0 { Some(l) => Some((SPEC_KECCAK_IN as nat) + l), None => None },
                10, Some(14),
            );
            let hi = spec_layout_limb(
                match ev.1 { Some(l) => Some((SPEC_KECCAK_IN as nat) + l), None => None },
                match od.1 { Some(l) => Some((SPEC_KECCAK_IN as nat) + l), None => None },
                10, Some(14),
            );
            spec_flush_memory(addr, (SPEC_KECCAK_CNT as nat) + c, seq![lo, hi])
        });
        let writes = Seq::new(13, |cell: int| {
            let c = cell as nat;
            let ev = spec_keccak_cell_lanes(false, c);
            let od = spec_keccak_cell_lanes(true, c);
            let lo = spec_layout_limb(
                match ev.0 { Some(l) => Some((SPEC_KECCAK_OUT as nat) + l), None => None },
                match od.0 { Some(l) => Some((SPEC_KECCAK_OUT as nat) + l), None => None },
                11, None,
            );
            let hi = spec_layout_limb(
                match ev.1 { Some(l) => Some((SPEC_KECCAK_OUT as nat) + l), None => None },
                match od.1 { Some(l) => Some((SPEC_KECCAK_OUT as nat) + l), None => None },
                11, None,
            );
            let count = (SPEC_KECCAK_CNT as nat) + 13 + c;
            if c == 0 {
                spec_flush_memory(spec_form_prod(1, 9, 0), count, seq![lo, hi])
            } else {
                let flag: nat = if c == 1 { 12 } else { 13 };
                spec_flush_memory_if(flag, spec_form_prod(1, 9, c), count, seq![lo, hi])
            }
        });
        seq![
            spec_flush_state_step(0, 1),
            spec_flush_bytecode(0, (SPEC_KECCAK_CNT_BC as nat), (SPEC_OP_KECCAK as nat), bc_ops),
        ] + reads + writes
    }
}

pub open spec fn spec_table_count_cols(op: nat) -> Seq<nat> {
    if op == (SPEC_OP_XOR as nat) || op == (SPEC_OP_MUL as nat) { seq![9nat, 10, 11, 12] }
    else if op == (SPEC_OP_SET as nat) { seq![5nat, 6] }
    else if op == (SPEC_OP_DEREF as nat) { seq![10nat, 11, 12, 13] }
    else if op == (SPEC_OP_JUMP as nat) { seq![8nat, 9, 10, 11] }
    else { Seq::new(27, |i: int| (SPEC_KECCAK_CNT as nat) + (i as nat)) }
}

pub open spec fn spec_qkeccak_slot(col: nat) -> Option<nat> {
    let base = spec_global_column_base((SPEC_OP_KECCAK as nat));
    if col < base {
        None
    } else {
        let local = (col - base) as nat;
        if local < 14 {
            Some(50 + local)
        } else if (SPEC_KECCAK_IN as nat) <= local && local < (SPEC_KECCAK_OUT as nat) {
            Some((local - (SPEC_KECCAK_IN as nat)) as nat)
        } else {
            None
        }
    }
}

pub open spec fn spec_is_keccak_output_col(col: nat) -> bool {
    let base = spec_global_column_base((SPEC_OP_KECCAK as nat));
    base + (SPEC_KECCAK_OUT as nat) <= col && col < base + (SPEC_KECCAK_OUT as nat) + 25
}

pub open spec fn spec_committed_lanes(placed: nat, stack_log: nat) -> nat {
    let lane_size = pow2((stack_log - (SPEC_WHIR_INITIAL_FOLD as nat)) as nat);
    (((placed + lane_size - 1) as nat) / lane_size) as nat
}

pub open spec fn spec_collect_bus_blocks_side(
    table_log_heights: Seq<nat>,
    table_rows: Seq<nat>,
    side: nat, // 0=push, 1=pull, 2=count
    op: nat,
) -> Seq<SpecBusBlock>
    decreases (SPEC_N_TABLES as nat) - op,
{
    if op >= (SPEC_N_TABLES as nat) {
        Seq::empty()
    } else {
        let h = table_log_heights[op as int];
        let r = table_rows[op as int];
        let here = if side == 2 {
            let cs = spec_table_count_cols(op);
            Seq::new(cs.len(), |i: int| SpecBusBlock {
                log_rows: h,
                rows: r,
                coordinates: seq![spec_form_col(cs[i], 0)],
                owner: op,
            })
        } else {
            let pairs = spec_table_flush_pairs(op);
            Seq::new(pairs.len(), |i: int| SpecBusBlock {
                log_rows: h,
                rows: r,
                coordinates: if side == 0 { pairs[i].0 } else { pairs[i].1 },
                owner: op,
            })
        };
        here + spec_collect_bus_blocks_side(table_log_heights, table_rows, side, op + 1)
    }
}

pub open spec fn spec_column_kappas(
    log_memory: nat,
    log_bytecode: nat,
    table_log_heights: Seq<nat>,
) -> Seq<nat> {
    let q_kappa = table_log_heights[(SPEC_OP_KECCAK as nat) as int] + 6; // qkeccakSlotBits == 6 at depth 12
    seq![log_memory, log_memory, log_memory, log_bytecode, q_kappa]
        + Seq::new(spec_table_width(0), |_i: int| table_log_heights[0])
        + Seq::new(spec_table_width(1), |_i: int| table_log_heights[1])
        + Seq::new(spec_table_width(2), |_i: int| table_log_heights[2])
        + Seq::new(spec_table_width(3), |_i: int| table_log_heights[3])
        + Seq::new(spec_table_width(4), |_i: int| table_log_heights[4])
        + Seq::new(spec_table_width(5), |_i: int| table_log_heights[5])
}

pub open spec fn spec_stacked_block_cols(n_cols: nat, i: nat) -> Seq<nat>
    decreases n_cols - i,
{
    if i >= n_cols {
        Seq::empty()
    } else {
        let rest = spec_stacked_block_cols(n_cols, i + 1);
        if spec_qkeccak_slot(i) is None && !spec_is_keccak_output_col(i) {
            seq![i] + rest
        } else {
            rest
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_build_layout(
    bytecode_len: nat,
    log_memory: nat,
    table_rows: Seq<nat>,
) -> Option<SpecLayout> {
    match spec_log2_strict(bytecode_len) {
        None => None,
        Some(log_len) => {
            if (SPEC_BUS_BITS as nat) <= log_len
                && log_len <= (SPEC_MAX_LOG_BYTECODE as nat) + (SPEC_BUS_BITS as nat)
                && (SPEC_MIN_LOG_MEMORY as nat) <= log_memory
                && log_memory <= (SPEC_MAX_LOG_MEMORY as nat)
                && table_rows.len() == (SPEC_N_TABLES as nat)
                && (forall|i: int| 0 <= i < (SPEC_N_TABLES as nat) ==> table_rows[i] <= pow2((SPEC_MAX_TABLE_LOG as nat)))
            {
                let log_bytecode = (log_len - (SPEC_BUS_BITS as nat)) as nat;
                let heights = Seq::new((SPEC_N_TABLES as nat), |i: int| {
                    let c = spec_log2_ceil(table_rows[i]);
                    let fl = spec_table_log_floor(i as nat);
                    if c >= fl { c } else { fl }
                });
                let push = spec_collect_bus_blocks_side(heights, table_rows, 0, 0);
                let pull = spec_collect_bus_blocks_side(heights, table_rows, 1, 0);
                let count = spec_collect_bus_blocks_side(heights, table_rows, 2, 0);
                let kappas = spec_column_kappas(log_memory, log_bytecode, heights);
                let block_cols = spec_stacked_block_cols(kappas.len(), 0);
                let block_kappas = Seq::new(block_cols.len(), |i: int| kappas[block_cols[i] as int]);
                let (block_offsets, total_log, placed) = spec_stack_offsets(block_kappas);
                let stack_log = if (SPEC_MIN_STACKED_LOG as nat) >= total_log { (SPEC_MIN_STACKED_LOG as nat) } else { total_log };
                let stack_lanes = spec_committed_lanes(placed, stack_log);
                let q_pos = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (SPEC_QKECCAK as nat);
                let q_offset = block_offsets[q_pos];
                let placements = Seq::new(kappas.len(), |col: int| {
                    let kappa = kappas[col];
                    match spec_qkeccak_slot(col as nat) {
                        Some(slot) => Some(SpecPlacement {
                            variables: kappa,
                            index: q_offset + slot * pow2(kappa),
                        }),
                        None => {
                            if spec_is_keccak_output_col(col as nat) {
                                None
                            } else {
                                let p = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (col as nat);
                                Some(SpecPlacement { variables: kappa, index: block_offsets[p] })
                            }
                        }
                    }
                });
                Some(SpecLayout {
                    log_memory,
                    log_bytecode,
                    push,
                    pull,
                    count,
                    placements,
                    stack_log,
                    stack_lanes,
                    table_log_heights: heights,
                })
            } else {
                None
            }
        }
    }
}

pub open spec fn spec_bus_layout(framework_log_rows: Seq<nat>, blocks: Seq<SpecBusBlock>) -> SpecBusLayout {
    let sizes = framework_log_rows + Seq::new(blocks.len(), |i: int| blocks[i].log_rows);
    let (offsets, depth, _total) = spec_stack_offsets(sizes);
    let placements = Seq::new(sizes.len(), |i: int| SpecPlacement {
        variables: sizes[i],
        index: offsets[i],
    });
    SpecBusLayout {
        depth,
        framework: placements.subrange(0, framework_log_rows.len() as int),
        tables: placements.subrange(framework_log_rows.len() as int, placements.len() as int),
    }
}

#[verifier::opaque]
pub open spec fn spec_gkr_step(
    step: nat,
    last: bool,
    values: Seq<E>,
    point: Seq<E>,
    st: SpecState,
) -> Option<(Seq<E>, Seq<E>, SpecState)> {
    match spec_grind(st, spec_grinding_bits(((SPEC_N_TREES as nat) - 1) as nat)) {
        None => None,
        Some(st1) => {
            let (combiner, st2) = spec_sample(st1);
            let claim = poly_eval_spec(values, combiner);
            let eqs = Seq::new(point.len(), |i: int| Some(point[i]));
            match spec_sumcheck(st2, claim, pow2(step) + 1, eqs) {
                None => None,
                Some((x, claim_end, st3)) => match spec_read_scalars(st3, pow2(step)) {
                    None => None,
                    Some((c0, st4)) => match spec_read_scalars(st4, pow2(step)) {
                        None => None,
                        Some((c1, st5)) => match spec_read_scalars(st5, pow2(step)) {
                            None => None,
                            Some((c2, st6)) => {
                                let prods = seq![spec_prod_e(c0), spec_prod_e(c1), spec_prod_e(c2)];
                                if claim_end != poly_eval_spec(prods, combiner) {
                                    None
                                } else {
                                    let y_bits = spec_grinding_bits(if last { 2 * step } else { step });
                                    match spec_grind(st6, y_bits) {
                                        None => None,
                                        Some(st7) => {
                                            let (y, st8) = spec_samples(st7, step);
                                            let next_vals = seq![
                                                mle_eval_spec(c0, y),
                                                mle_eval_spec(c1, y),
                                                mle_eval_spec(c2, y),
                                            ];
                                            Some((next_vals, y + x, st8))
                                        }
                                    }
                                }
                            }
                        },
                    },
                },
            }
        }
    }
}

pub open spec fn spec_gkr_layers(
    rem: nat,
    values: Seq<E>,
    point: Seq<E>,
    st: SpecState,
) -> Option<(Seq<E>, Seq<E>, SpecState)>
    decreases rem,
{
    if rem == 0 {
        Some((values, point, st))
    } else {
        let step: nat = if rem % 2 == 1 { 1 } else { 2 };
        let last = rem == step;
        match spec_gkr_step(step, last, values, point, st) {
            None => None,
            Some((v1, p1, st1)) => spec_gkr_layers((rem - step) as nat, v1, p1, st1),
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_verify_gkr_grand_products(
    depth: nat,
    st: SpecState,
) -> Option<(E, Seq<E>, Seq<E>, SpecState)> {
    match spec_read_scalar(st) {
        None => None,
        Some((shared, st1)) => match spec_read_scalar(st1) {
            None => None,
            Some((count, st2)) => {
                match spec_gkr_layers(depth, seq![shared, shared, count], Seq::empty(), st2) {
                    None => None,
                    Some((vals, pt, st3)) => Some((count, pt, vals, st3)),
                }
            }
        },
    }
}

pub open spec fn spec_block_form_aux(
    coords: Seq<SpecForm>,
    weights: Seq<E>,
    slot: nat,
    acc: SpecForm,
) -> SpecForm
    decreases coords.len() - slot,
{
    if slot >= coords.len() {
        acc
    } else {
        spec_block_form_aux(
            coords,
            weights,
            slot + 1,
            spec_form_add_scaled(acc, coords[slot as int], weights[slot as int]),
        )
    }
}

pub open spec fn spec_block_form(block: SpecBusBlock, side_weights: Seq<E>, side_beta: E) -> SpecForm {
    spec_block_form_aux(block.coordinates, side_weights, 0, spec_form_const(side_beta))
}

pub open spec fn spec_accumulate_blocks(
    forms: Seq<Seq<SpecForm>>,
    side: nat,
    blocks: Seq<SpecBusBlock>,
    selectors: Seq<E>,
    side_weights: Seq<E>,
    side_beta: E,
    point: Seq<E>,
    idx: nat,
    pad_acc: E,
) -> (Seq<Seq<SpecForm>>, E)
    decreases blocks.len() - idx,
{
    if idx >= blocks.len() {
        (forms, pad_acc)
    } else {
        let block = blocks[idx as int];
        let sel = selectors[idx as int];
        let form = spec_block_form(block, side_weights, side_beta);
        let pad_row = spec_table_padding(block.owner);
        let pad_w = padding_weight_spec(point.subrange(0, block.log_rows as int), block.rows);
        let pad_term = e_mul_spec(e_mul_spec(sel, pad_w), e_add_spec(spec_form_eval(form, pad_row), e_one()));
        let owner = block.owner as int;
        let updated_row = forms[owner].update(side as int, spec_form_add_scaled(forms[owner][side as int], form, sel));
        spec_accumulate_blocks(
            forms.update(owner, updated_row),
            side,
            blocks,
            selectors,
            side_weights,
            side_beta,
            point,
            idx + 1,
            e_add_spec(pad_acc, pad_term),
        )
    }
}

#[verifier::opaque]
pub open spec fn spec_accumulate_side(
    forms: Seq<Seq<SpecForm>>,
    side: nat,
    blocks: Seq<SpecBusBlock>,
    side_layout: SpecBusLayout,
    fw_fps: Seq<E>,
    side_weights: Seq<E>,
    side_beta: E,
    point: Seq<E>,
    tree_value: E,
) -> (Seq<Seq<SpecForm>>, E) {
    let fw_sels = Seq::new(side_layout.framework.len(), |i: int| spec_placement_eq_above(side_layout.framework[i], point));
    let tab_sels = Seq::new(side_layout.tables.len(), |i: int| spec_placement_eq_above(side_layout.tables[i], point));
    let fw_vals = Seq::new(fw_fps.len(), |i: int| e_add_spec(side_beta, fw_fps[i]));
    let known = dot_spec(fw_sels, fw_vals);
    let (forms1, pad_rows) = spec_accumulate_blocks(forms, side, blocks, tab_sels, side_weights, side_beta, point, 0, e_zero());
    let ones_pad = e_add_spec(e_sum_spec(fw_sels + tab_sels), e_one());
    let total = e_add_spec(e_add_spec(e_add_spec(tree_value, known), ones_pad), pad_rows);
    (forms1, total)
}

pub open spec fn spec_fingerprints(
    weights: Seq<E>,
    memory: Seq<E>,
    memory_low: Seq<E>,
    bytecode_low: Seq<E>,
    bytecode_share: E,
    pc: E,
    memory_count: E,
    bytecode_count: E,
) -> Seq<E> {
    seq![
        dot_spec(weights.subrange(0, 3), seq![spec_sep_state(), pc, spec_gpow(0)]),
        dot_spec(weights.subrange(0, 5), seq![spec_sep_mem(), index_mle_spec(memory_low), memory_count, memory[0], memory[1]]),
        e_add_spec(
            dot_spec(weights.subrange(0, 3), seq![spec_sep_bytecode(), index_mle_spec(bytecode_low), bytecode_count]),
            bytecode_share,
        ),
    ]
}

#[verifier::opaque]
pub open spec fn spec_verify_bus_balance(
    layout: SpecLayout,
    st: SpecState,
) -> Option<(SpecBusResult, SpecState)> {
    let fw_rows = seq![0nat, layout.log_memory, layout.log_bytecode];
    let push_layout = spec_bus_layout(fw_rows, layout.push);
    let pull_layout = spec_bus_layout(fw_rows, layout.pull);
    let count_layout = spec_bus_layout(Seq::empty(), layout.count);
    if push_layout.depth >= 64 {
        None
    } else {
        match spec_grind(st, spec_grinding_bits(pow2(push_layout.depth))) {
            None => None,
            Some(st1) => {
                let (weights, st2) = spec_samples(st1, pow2((SPEC_BUS_BITS as nat)));
                let (beta, st3) = spec_sample(st2);
                match spec_verify_gkr_grand_products(push_layout.depth, st3) {
                    None => None,
                    Some((count_root, point, tree_vals, st4)) => {
                        if count_root == e_zero() {
                            None
                        } else {
                            let mem_low = point.subrange(0, layout.log_memory as int);
                            let bc_low = point.subrange(0, layout.log_bytecode as int);
                            match spec_read_scalars(st4, 2) {
                                None => None,
                                Some((memory, st5)) => match spec_read_scalar(st5) {
                                    None => None,
                                    Some((mem_final, st6)) => match spec_read_scalar(st6) {
                                        None => None,
                                        Some((bc_final, st7)) => match spec_read_scalar(st7) {
                                            None => None,
                                            Some((share, st8)) => {
                                                let eqs_bc = Seq::new((SPEC_BUS_BITS as nat), |_i: int| None::<E>);
                                                match spec_sumcheck(st8, share, 3, eqs_bc) {
                                                    None => None,
                                                    Some((slot_pt, bc_claim, st9)) => match spec_read_scalar(st9) {
                                                        None => None,
                                                        Some((bc_val, st10)) => {
                                                            if bc_claim != e_mul_spec(dot_spec(eq_kernel_spec(slot_pt), weights), bc_val) {
                                                                None
                                                            } else {
                                                                let claims = seq![
                                                                    SpecColumnClaim { column: (SPEC_MEMORY_0 as nat), point: mem_low, value: memory[0] },
                                                                    SpecColumnClaim { column: (SPEC_MEMORY_1 as nat), point: mem_low, value: memory[1] },
                                                                    SpecColumnClaim { column: (SPEC_MEMORY_FINAL_COUNTERS as nat), point: mem_low, value: mem_final },
                                                                    SpecColumnClaim { column: (SPEC_BYTECODE_FINAL_COUNTERS as nat), point: bc_low, value: bc_final },
                                                                ];
                                                                let forms0 = Seq::new((SPEC_N_TABLES as nat), |_t: int|
                                                                    seq![spec_form_zero(), spec_form_zero(), spec_form_zero()]
                                                                );
                                                                let fp_push = spec_fingerprints(weights, memory, mem_low, bc_low, share, spec_gpow(0), e_one(), e_one());
                                                                let pc_final = spec_gpow((pow2(layout.log_bytecode) - 1) as nat);
                                                                let fp_pull = spec_fingerprints(weights, memory, mem_low, bc_low, share, pc_final, mem_final, bc_final);
                                                                let (forms1, tot0) = spec_accumulate_side(forms0, 0, layout.push, push_layout, fp_push, weights, beta, point, tree_vals[0]);
                                                                let (forms2, tot1) = spec_accumulate_side(forms1, 1, layout.pull, pull_layout, fp_pull, weights, beta, point, tree_vals[1]);
                                                                let (forms3, tot2) = spec_accumulate_side(forms2, 2, layout.count, count_layout, Seq::empty(), seq![e_one()], e_zero(), point, tree_vals[2]);
                                                                Some((SpecBusResult {
                                                                    claims,
                                                                    bytecode_point: bc_low + slot_pt,
                                                                    bytecode_value: bc_val,
                                                                    point,
                                                                    forms: forms3,
                                                                    totals: seq![tot0, tot1, tot2],
                                                                }, st10))
                                                            }
                                                        }
                                                    },
                                                }
                                            }
                                        },
                                    },
                                },
                            }
                        }
                    }
                }
            }
        }
    }
}

pub open spec fn spec_table_weight_at(height: nat, eq_point: Seq<E>, point: Seq<E>) -> E
    decreases point.len(),
{
    if point.len() == 0 {
        e_one()
    } else {
        let coord = (point.len() - 1) as int;
        let ch = point[coord];
        let factor = if (coord as nat) < height {
            e_add_spec(e_add_spec(e_one(), eq_point[coord]), ch)
        } else {
            ch
        };
        e_mul_spec(spec_table_weight_at(height, eq_point, point.subrange(0, coord)), factor)
    }
}

pub open spec fn spec_max_nat(xs: Seq<nat>) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        let m = spec_max_nat(xs.subrange(0, xs.len() - 1));
        let last = xs[xs.len() - 1];
        if last > m { last } else { m }
    }
}

pub open spec fn spec_table_terms(
    heights: Seq<nat>,
    bus_forms: Seq<Seq<SpecForm>>,
    constraint_powers: Seq<E>,
    form_powers: Seq<E>,
    eq_point: Seq<E>,
    point: Seq<E>,
    op: nat,
    cursor: nat,
    acc: E,
    st: SpecState,
) -> Option<(E, Seq<(Seq<E>, Seq<E>)>, SpecState)>
    decreases (SPEC_N_TABLES as nat) - op,
{
    if op >= (SPEC_N_TABLES as nat) {
        Some((acc, Seq::empty(), st))
    } else {
        let w = spec_table_width(op);
        let nc = spec_table_n_constraints(op);
        match spec_read_scalars(st, w) {
            None => None,
            Some((evals, st1)) => {
                let c_vals = spec_table_constraints(op, evals);
                let c_pows = constraint_powers.subrange(cursor as int, (cursor + nc) as int);
                let summand = dot_spec(c_pows, c_vals);
                let f_evals = Seq::new((SPEC_N_TREES as nat), |s: int| spec_form_eval(bus_forms[op as int][s], evals));
                let tw = spec_table_weight_at(heights[op as int], eq_point, point);
                let next_acc = e_add_spec(acc, e_mul_spec(tw, e_add_spec(summand, dot_spec(form_powers, f_evals))));
                match spec_table_terms(heights, bus_forms, constraint_powers, form_powers, eq_point, point, op + 1, cursor + nc, next_acc, st1) {
                    None => None,
                    Some((fin, rows, st2)) => Some((fin, seq![(point.subrange(0, heights[op as int] as int), evals)] + rows, st2)),
                }
            }
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_table_sumcheck(
    heights: Seq<nat>,
    bus_forms: Seq<Seq<SpecForm>>,
    constraint_powers: Seq<E>,
    form_powers: Seq<E>,
    eq_point: Seq<E>,
    target: E,
    st: SpecState,
) -> Option<(Seq<(Seq<E>, Seq<E>)>, SpecState)> {
    let n_rounds = spec_max_nat(heights);
    let eqs = Seq::new(n_rounds, |_i: int| None::<E>);
    match spec_sumcheck(st, target, 4, eqs) {
        None => None,
        Some((challenges, claim, st1)) => {
            let point = Seq::new(challenges.len(), |i: int| challenges[challenges.len() - 1 - i]);
            match spec_table_terms(heights, bus_forms, constraint_powers, form_powers, eq_point, point, 0, 0, e_zero(), st1) {
                None => None,
                Some((fin, evals, st2)) => {
                    if fin == claim {
                        Some((evals, st2))
                    } else {
                        None
                    }
                }
            }
        }
    }
}

// ============================================================================
// Section 8: Top-Level Declarative Verifiers (`Lib.lean:90-163`)
// ============================================================================

pub open spec fn spec_column_claim_on_stack(c: SpecColumnClaim, layout: SpecLayout) -> Option<SpecStackClaim> {
    match layout.placements[c.column as int] {
        None => None,
        Some(p) => Some(SpecStackClaim {
            weight: SpecStackWeight::Eq { point: spec_placement_stack_point(p, c.point, layout.stack_log) },
            value: c.value,
        }),
    }
}

pub open spec fn spec_collect_table_claims(evals: Seq<(Seq<E>, Seq<E>)>, op: nat) -> Seq<SpecColumnClaim>
    decreases (SPEC_N_TABLES as nat) - op,
{
    if op >= (SPEC_N_TABLES as nat) {
        Seq::empty()
    } else {
        let base = spec_global_column_base(op);
        let pt = evals[op as int].0;
        let vals = evals[op as int].1;
        let here = Seq::new(vals.len(), |loc: int| SpecColumnClaim {
            column: base + (loc as nat),
            point: pt,
            value: vals[loc],
        });
        here + spec_collect_table_claims(evals, op + 1)
    }
}

pub open spec fn spec_filter_map_on_stack(claims: Seq<SpecColumnClaim>, layout: SpecLayout) -> Seq<SpecStackClaim>
    decreases claims.len(),
{
    if claims.len() == 0 {
        Seq::empty()
    } else {
        let rest = spec_filter_map_on_stack(claims.subrange(1, claims.len() as int), layout);
        match spec_column_claim_on_stack(claims[0], layout) {
            Some(sc) => seq![sc] + rest,
            None => rest,
        }
    }
}

/// Top-level clean-room mathematical specification of `verify_execution` (mirroring `Statement/Verifier/Lib.lean`).
#[verifier::opaque]
pub open spec fn spec_verify_execution(
    bytecode_words: Seq<u64>,
    public_input: Seq<u8>,
    proof: Seq<u8>,
) -> bool {
    let iv = spec_fiat_shamir_iv(bytecode_words);
    let st0 = SpecState {
        sponge: spec_sponge_init(iv, public_input),
        proof,
    };
    // 1] Announced sizes, rate, and layout
    match spec_read_scalars(st0, 2 + (SPEC_N_TABLES as nat)) {
        None => false,
        Some((announced, st1)) => {
            if !(forall|i: int| 0 <= i < announced.len() ==> announced[i].c1 == 0u64) {
                false
            } else {
                let log_memory = announced[0].c0 as nat;
                let table_rows = Seq::new((SPEC_N_TABLES as nat), |i: int| announced[1 + i].c0 as nat);
                let log_inv_rate = announced[(1 + (SPEC_N_TABLES as nat)) as int].c0 as nat;
                if !((SPEC_WHIR_MIN_LOG_INV_RATE as nat) <= log_inv_rate && log_inv_rate <= (SPEC_WHIR_MAX_LOG_INV_RATE as nat)) {
                    false
                } else {
                    match spec_build_layout(bytecode_words.len(), log_memory, table_rows) {
                        None => false,
                        Some(layout) => {
                            if !((SPEC_MIN_STACKED_LOG as nat) <= layout.stack_log && layout.stack_log <= (SPEC_MAX_STACKED_LOG as nat)) {
                                false
                            } else {
                                // 2] Stack commitment root & OOD sample
                                match spec_read_scalars(st1, 2) {
                                    None => false,
                                    Some((halves, st2)) => {
                                        let root = spec_digest_from_halves(halves[0], halves[1]);
                                        match spec_read_ood(layout.stack_log, (SPEC_WHIR_OOD_GRINDING_BITS as nat), st2) {
                                            None => false,
                                            Some((ood_z, ood_val, st3)) => {
                                                let ood = SpecStackClaim {
                                                    weight: SpecStackWeight::Eq { point: ood_z },
                                                    value: ood_val,
                                                };
                                                // 3] Bus balance
                                                match spec_verify_bus_balance(layout, st3) {
                                                    None => false,
                                                    Some((bus, st4)) => {
                                                        // 4] Table sumcheck
                                                        match spec_grind(st4, spec_grinding_bits(4)) {
                                                            None => false,
                                                            Some(st5) => {
                                                                let (xi, st6) = spec_sample(st5);
                                                                let xi_pows = spec_powers(xi, 5);
                                                                let c_pows = xi_pows.subrange(0, 2);
                                                                let f_pows = xi_pows.subrange(2, 5);
                                                                let target = dot_spec(f_pows, bus.totals);
                                                                match spec_table_sumcheck(
                                                                    layout.table_log_heights,
                                                                    bus.forms,
                                                                    c_pows,
                                                                    f_pows,
                                                                    bus.point,
                                                                    target,
                                                                    st6,
                                                                ) {
                                                                    None => false,
                                                                    Some((evals, st7)) => {
                                                                        // 5] Public input binding
                                                                        let (pub_chal, st8) = spec_sample(st7);
                                                                        let (first, second) = spec_digest_halves(public_input);
                                                                        let pub_pt = seq![pub_chal] + Seq::new((layout.log_memory - 1) as nat, |_i: int| e_zero());
                                                                        let val0 = mle_eval_spec(seq![E { c0: first.c0, c1: 0 }, E { c0: second.c0, c1: 0 }], seq![pub_chal]);
                                                                        let val1 = mle_eval_spec(seq![E { c0: first.c1, c1: 0 }, E { c0: second.c1, c1: 0 }], seq![pub_chal]);
                                                                        let pub_claims = seq![
                                                                            SpecColumnClaim { column: (SPEC_MEMORY_0 as nat), point: pub_pt, value: val0 },
                                                                            SpecColumnClaim { column: (SPEC_MEMORY_1 as nat), point: pub_pt, value: val1 },
                                                                        ];
                                                                        // 6] Keccak GKR
                                                                        let k_shape = SpecKeccakShape {
                                                                            log_steps: layout.table_log_heights[(SPEC_OP_KECCAK as nat) as int],
                                                                            depth: (SPEC_KECCAK_DEPTH as nat),
                                                                        };
                                                                        let k_pt = evals[(SPEC_OP_KECCAK as nat) as int].0;
                                                                        let k_out = evals[(SPEC_OP_KECCAK as nat) as int].1.subrange((SPEC_KECCAK_OUT as nat) as int, ((SPEC_KECCAK_OUT as nat) + 25) as int);
                                                                        match spec_verify_keccak(k_shape, k_pt, k_out, st8) {
                                                                            None => false,
                                                                            Some((openings, st9)) => {
                                                                                let out_claims = match openings.output_claim {
                                                                                    Some((pt, val)) => seq![SpecColumnClaim { column: (SPEC_QKECCAK as nat), point: pt, value: val }],
                                                                                    None => Seq::empty(),
                                                                                };
                                                                                // 7] Ring switching & WHIR stacked opening
                                                                                match spec_ring_switch(openings.input_slices, (SPEC_WHIR_BATCH_GRINDING_BITS as nat), st9) {
                                                                                    None => false,
                                                                                    Some((rs_target, rs_coeffs, st10)) => {
                                                                                        let q_place = layout.placements[(SPEC_QKECCAK as nat) as int].unwrap();
                                                                                        let rs_claim = SpecStackClaim {
                                                                                            weight: SpecStackWeight::PlacedRingSwitch {
                                                                                                placement: q_place,
                                                                                                point: openings.input_point,
                                                                                                coefficients: rs_coeffs,
                                                                                            },
                                                                                            value: rs_target,
                                                                                        };
                                                                                        let all_col_claims = bus.claims + spec_collect_table_claims(evals, 0) + pub_claims + out_claims;
                                                                                        let stack_claims = seq![rs_claim] + spec_filter_map_on_stack(all_col_claims, layout) + seq![ood];
                                                                                        match spec_verify_stacked_opening(root, layout.stack_log, layout.stack_lanes, log_inv_rate, stack_claims, st10) {
                                                                                            None => false,
                                                                                            Some(st11) => {
                                                                                                // 8] Bytecode MLE check & proof exhaustion
                                                                                                let bc_ev = mle_eval_spec(spec_lift_k(bytecode_words), bus.bytecode_point);
                                                                                                bc_ev == bus.bytecode_value && st11.proof.len() == 0
                                                                                            }
                                                                                        }
                                                                                    }
                                                                                }
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Top-level clean-room mathematical specification of `verify_keccak_batch`.
#[verifier::opaque]
pub open spec fn spec_verify_keccak_batch(
    fiat_shamir_iv: Seq<u8>,
    log_steps: nat,
    depth: nat,
    log_inv_rate: nat,
    proof: Seq<u8>,
) -> bool {
    if !(log_steps >= (SPEC_KECCAK_MIN_STEPS_LOG as nat)
        && log_steps <= (SPEC_MAX_STACKED_LOG as nat)
        && depth > 0
        && depth <= (ROUNDS as nat)
        && (ROUNDS as nat) % depth == 0)
    {
        false
    } else {
        let shape = SpecKeccakShape { log_steps, depth };
        let sb = spec_keccak_slot_bits(shape);
        let stack_log = log_steps + sb;
        if !(stack_log >= (SPEC_MIN_STACKED_LOG as nat) && stack_log <= (SPEC_MAX_STACKED_LOG as nat)) {
            false
        } else {
            let stmt = u64_to_le_seq(log_steps as u64)
                + u64_to_le_seq(depth as u64)
                + u64_to_le_seq(log_inv_rate as u64)
                + u64_to_le_seq(0u64);
            let st0 = SpecState {
                sponge: spec_sponge_init(fiat_shamir_iv, stmt),
                proof,
            };
            match spec_read_scalars(st0, 2) {
                None => false,
                Some((halves, st1)) => {
                    let root = spec_digest_from_halves(halves[0], halves[1]);
                    match spec_read_ood(stack_log, (SPEC_WHIR_OOD_GRINDING_BITS as nat), st1) {
                        None => false,
                        Some((ood_z, ood_val, st2)) => {
                            let ood = SpecStackClaim {
                                weight: SpecStackWeight::Eq { point: ood_z },
                                value: ood_val,
                            };
                            match spec_grind(st2, spec_grinding_bits(log_steps)) {
                                None => false,
                                Some(st3) => {
                                    let (instance, st4) = spec_samples(st3, log_steps);
                                    match spec_read_scalars(st4, STATE_LANES as nat) {
                                        None => false,
                                        Some((output, st5)) => {
                                            match spec_verify_keccak(shape, instance, output, st5) {
                                                None => false,
                                                Some((openings, st6)) => {
                                                    match spec_ring_switch(openings.input_slices, (SPEC_WHIR_BATCH_GRINDING_BITS as nat), st6) {
                                                        None => false,
                                                        Some((rs_target, rs_coeffs, st7)) => {
                                                            let rs_claim = SpecStackClaim {
                                                                weight: SpecStackWeight::RingSwitch {
                                                                    point: openings.input_point,
                                                                    coefficients: rs_coeffs,
                                                                },
                                                                value: rs_target,
                                                            };
                                                            let out_claims = match openings.output_claim {
                                                                Some((pt, val)) => seq![SpecStackClaim {
                                                                    weight: SpecStackWeight::Eq { point: pt },
                                                                    value: val,
                                                                }],
                                                                None => Seq::empty(),
                                                            };
                                                            let claims = seq![rs_claim] + out_claims + seq![ood];
                                                            let states: nat = (STATE_LANES as nat) * ((ROUNDS as nat) / depth);
                                                            let lanes = spec_committed_lanes(states * pow2(log_steps), stack_log);
                                                            match spec_verify_stacked_opening(root, stack_log, lanes, log_inv_rate, claims, st7) {
                                                                None => false,
                                                                Some(st8) => st8.proof.len() == 0,
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// ============================================================================
// Section 9: Pure Uniqueness & Composition Bridge Lemmas for Refinement Proofs
// ============================================================================

pub proof fn lemma_pow2_pos_spec(k: nat)
    ensures
        pow2(k) >= 1,
    decreases k,
{
    if k > 0 {
        lemma_pow2_pos_spec((k - 1) as nat);
    }
}

pub proof fn lemma_pow2_mono_spec(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow2(a) <= pow2(b),
    decreases b - a,
{
    if a < b {
        lemma_pow2_mono_spec(a, (b - 1) as nat);
        lemma_pow2_pos_spec((b - 1) as nat);
    }
}

pub proof fn lemma_spec_log2_ceil_bounds(n: nat)
    ensures
        n <= 1 ==> spec_log2_ceil(n) == 0,
        n > 1 ==> (spec_log2_ceil(n) >= 1 && pow2((spec_log2_ceil(n) - 1) as nat) < n && n <= pow2(spec_log2_ceil(n))),
    decreases n,
{
    if n > 1 {
        let half = ((n + 1) / 2) as nat;
        if half <= 1 {
            assert(n == 2);
            assert(spec_log2_ceil(2) == 1);
            assert(pow2(0) == 1 && pow2(1) == 2);
        } else {
            lemma_spec_log2_ceil_bounds(half);
            let k = spec_log2_ceil(half);
            assert(spec_log2_ceil(n) == 1 + k);
            assert(pow2(k) == 2 * pow2((k - 1) as nat));
            assert(pow2(k + 1) == 2 * pow2(k));
        }
    }
}

pub proof fn lemma_spec_log2_ceil_unique(n: nat, k: nat)
    requires
        n <= 1 ==> k == 0,
        n > 1 ==> (k >= 1 && pow2((k - 1) as nat) < n && n <= pow2(k)),
    ensures
        k == spec_log2_ceil(n),
{
    lemma_spec_log2_ceil_bounds(n);
    let c = spec_log2_ceil(n);
    if n > 1 {
        if k < c {
            lemma_pow2_mono_spec(k, (c - 1) as nat);
            assert(false);
        } else if k > c {
            lemma_pow2_mono_spec(c, (k - 1) as nat);
            assert(false);
        }
    }
}

pub proof fn lemma_spec_log2_strict_some(n: nat, k: nat)
    requires
        pow2(k) == n,
    ensures
        spec_log2_strict(n) == Some(k),
{
    lemma_pow2_pos_spec(k);
    if k == 0 {
        assert(n == 1 && spec_log2_ceil(1) == 0);
    } else {
        lemma_pow2_pos_spec((k - 1) as nat);
        assert(pow2(k) == 2 * pow2((k - 1) as nat));
        lemma_spec_log2_ceil_unique(n, k);
    }
}

pub proof fn lemma_spec_log2_strict_none(n: nat)
    requires
        forall|k: nat| pow2(k) != n,
    ensures
        spec_log2_strict(n) is None,
{
    if spec_log2_strict(n) is Some {
        let k = spec_log2_strict(n).unwrap();
        assert(pow2(k) == n);
    }
}

pub proof fn lemma_spec_strictly_asc_eq(a: Seq<u64>, b: Seq<u64>)
    requires
        spec_strictly_ascending_u64(a),
        spec_strictly_ascending_u64(b),
        forall|x: u64| spec_has_u64(a, x) <==> spec_has_u64(b, x),
    ensures
        a =~= b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            assert(spec_has_u64(b, b[0])) by {
                assert(0 <= 0 < b.len() && b[0] == b[0]);
            };
            assert(spec_has_u64(a, b[0]));
            assert(false);
        }
    } else {
        assert(spec_has_u64(a, a[0])) by {
            assert(0 <= 0 < a.len() && a[0] == a[0]);
        };
        assert(spec_has_u64(b, a[0]));
        let ib = choose|i: int| 0 <= i < b.len() && b[i] == a[0];
        assert(spec_has_u64(b, b[0])) by {
            assert(0 <= 0 < b.len() && b[0] == b[0]);
        };
        assert(spec_has_u64(a, b[0]));
        let ia = choose|i: int| 0 <= i < a.len() && a[i] == b[0];
        if ia > 0 {
            assert(a[0] < a[ia]);
        }
        if ib > 0 {
            assert(b[0] < b[ib]);
        }
        assert(a[0] == b[0]);
        let a_tail = a.subrange(1, a.len() as int);
        let b_tail = b.subrange(1, b.len() as int);
        assert forall|x: u64| spec_has_u64(a_tail, x) <==> spec_has_u64(b_tail, x) by {
            if spec_has_u64(a_tail, x) {
                let i = choose|i: int| 0 <= i < a_tail.len() && a_tail[i] == x;
                assert(a[i + 1] == x && a[0] < x);
                assert(spec_has_u64(a, x)) by {
                    assert(0 <= i + 1 < a.len() && a[i + 1] == x);
                };
                assert(spec_has_u64(b, x));
                let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
                assert(j > 0);
                assert(0 <= j - 1 < b_tail.len() && b_tail[j - 1] == x);
            }
            if spec_has_u64(b_tail, x) {
                let j = choose|j: int| 0 <= j < b_tail.len() && b_tail[j] == x;
                assert(b[j + 1] == x && b[0] < x);
                assert(spec_has_u64(b, x)) by {
                    assert(0 <= j + 1 < b.len() && b[j + 1] == x);
                };
                assert(spec_has_u64(a, x));
                let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
                assert(i > 0);
                assert(0 <= i - 1 < a_tail.len() && a_tail[i - 1] == x);
            }
        };
        lemma_spec_strictly_asc_eq(a_tail, b_tail);
        assert(a =~= seq![a[0]] + a_tail);
        assert(b =~= seq![b[0]] + b_tail);
    }
}

pub proof fn lemma_spec_sort_dedup_unique(queries: Seq<u64>, s: Seq<u64>)
    requires
        spec_strictly_ascending_u64(s),
        forall|x: u64| spec_has_u64(s, x) <==> spec_has_u64(queries, x),
    ensures
        s =~= spec_sort_dedup_u64(queries),
{
    let chosen = spec_sort_dedup_u64(queries);
    // `s` itself witnesses the `choose` predicate, so `chosen` satisfies it too!
    assert(spec_strictly_ascending_u64(chosen) && forall|x: u64| spec_has_u64(chosen, x) <==> spec_has_u64(queries, x));
    assert forall|x: u64| spec_has_u64(s, x) <==> spec_has_u64(chosen, x) by {};
    lemma_spec_strictly_asc_eq(s, chosen);
}

pub open spec fn spec_in_order(o: Seq<nat>, idx: nat) -> bool {
    exists|p: int| 0 <= p < o.len() && o[p] == idx
}

pub proof fn lemma_spec_stack_order_unique(sizes: Seq<nat>, o1: Seq<nat>, o2: Seq<nat>)
    requires
        spec_is_stack_order(sizes, o1),
        spec_is_stack_order(sizes, o2),
        forall|idx: nat| idx < sizes.len() ==> #[trigger] spec_in_order(o1, idx),
        forall|idx: nat| idx < sizes.len() ==> #[trigger] spec_in_order(o2, idx),
    ensures
        o1 =~= o2,
{
    assert forall|p: int| 0 <= p < o1.len() implies o1[p] == o2[p] by {
        lemma_spec_stack_order_prefix_eq(sizes, o1, o2, (p + 1) as nat);
    };
}

proof fn lemma_spec_stack_order_prefix_eq(sizes: Seq<nat>, o1: Seq<nat>, o2: Seq<nat>, k: nat)
    requires
        k <= o1.len(),
        spec_is_stack_order(sizes, o1),
        spec_is_stack_order(sizes, o2),
        forall|idx: nat| idx < sizes.len() ==> #[trigger] spec_in_order(o1, idx),
        forall|idx: nat| idx < sizes.len() ==> #[trigger] spec_in_order(o2, idx),
    ensures
        forall|i: int| 0 <= i < k ==> o1[i] == o2[i],
    decreases k,
{
    if k > 0 {
        let p = (k - 1) as int;
        lemma_spec_stack_order_prefix_eq(sizes, o1, o2, p as nat);
        if o1[p] != o2[p] {
            assert(spec_in_order(o2, o1[p]));
            assert(spec_in_order(o1, o2[p]));
            let q2 = choose|q: int| 0 <= q < o2.len() && o2[q] == o1[p];
            let q1 = choose|q: int| 0 <= q < o1.len() && o1[q] == o2[p];
            if q2 < p {
                assert(o1[q2] == o2[q2] == o1[p]);
                assert(false);
            }
            if q1 < p {
                assert(o2[q1] == o1[q1] == o2[p]);
                assert(false);
            }
            assert(p < q2 && p < q1);
            assert(false);
        }
    }
}

pub proof fn lemma_spec_read_scalars_append(st: SpecState, a: nat, b: nat)
    ensures
        spec_read_scalars(st, a + b) == match spec_read_scalars(st, a) {
            None => None,
            Some((xs, st1)) => match spec_read_scalars(st1, b) {
                None => None,
                Some((ys, st2)) => Some((xs + ys, st2)),
            },
        },
    decreases a,
{
    if a == 0 {
        match spec_read_scalars(st, b) {
            None => {}
            Some((ys, st2)) => {
                assert(Seq::<E>::empty() + ys =~= ys);
            }
        }
    } else {
        match spec_read_scalar(st) {
            None => {}
            Some((x, st1)) => {
                lemma_spec_read_scalars_append(st1, (a - 1) as nat, b);
                match spec_read_scalars(st1, (a - 1) as nat) {
                    None => {}
                    Some((xs, st2)) => match spec_read_scalars(st2, b) {
                        None => {}
                        Some((ys, st3)) => {
                            assert((seq![x] + xs) + ys =~= seq![x] + (xs + ys));
                        }
                    },
                }
            }
        }
    }
}

pub proof fn lemma_spec_samples_append(st: SpecState, a: nat, b: nat)
    ensures
        spec_samples(st, a + b) == ({
            let (xs, st1) = spec_samples(st, a);
            let (ys, st2) = spec_samples(st1, b);
            (xs + ys, st2)
        }),
    decreases a,
{
    if a == 0 {
        let (ys, _st2) = spec_samples(st, b);
        assert(Seq::<E>::empty() + ys =~= ys);
    } else {
        let (x, st1) = spec_sample(st);
        lemma_spec_samples_append(st1, (a - 1) as nat, b);
        let (xs, st2) = spec_samples(st1, (a - 1) as nat);
        let (ys, _st3) = spec_samples(st2, b);
        assert((seq![x] + xs) + ys =~= seq![x] + (xs + ys));
    }
}

pub proof fn lemma_spec_sumcheck_append(
    st: SpecState,
    claim: E,
    count: nat,
    a: Seq<Option<E>>,
    b: Seq<Option<E>>,
)
    ensures
        spec_sumcheck(st, claim, count, a + b) == match spec_sumcheck(st, claim, count, a) {
            None => None,
            Some((pts1, c1, st1)) => match spec_sumcheck(st1, c1, count, b) {
                None => None,
                Some((pts2, c2, st2)) => Some((pts1 + pts2, c2, st2)),
            },
        },
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        match spec_sumcheck(st, claim, count, b) {
            None => {}
            Some((pts2, c2, st2)) => {
                assert(Seq::<E>::empty() + pts2 =~= pts2);
            }
        }
    } else {
        let a_tail = a.subrange(1, a.len() as int);
        assert((a + b)[0] == a[0]);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a_tail + b);
        match spec_sumcheck_round_poly(st, count, claim, a[0]) {
            None => {}
            Some((poly, st1)) => {
                let (chal, st2) = spec_sample(st1);
                let nc = poly_eval_spec(poly, chal);
                lemma_spec_sumcheck_append(st2, nc, count, a_tail, b);
                match spec_sumcheck(st2, nc, count, a_tail) {
                    None => {}
                    Some((pts1, c1, st3)) => match spec_sumcheck(st3, c1, count, b) {
                        None => {}
                        Some((pts2, c2, st4)) => {
                            assert((seq![chal] + pts1) + pts2 =~= seq![chal] + (pts1 + pts2));
                        }
                    },
                }
            }
        }
    }
}

pub proof fn lemma_u64_from_le_subrange(bs: Seq<u8>, lo: int, hi: int, off: int)
    requires
        0 <= lo,
        off >= 0,
        lo + off + 8 <= hi <= bs.len(),
    ensures
        u64_from_le_seq(bs.subrange(lo, hi), off) == u64_from_le_seq(bs, lo + off),
{
    let sub = bs.subrange(lo, hi);
    assert(sub[off] == bs[lo + off]);
    assert(sub[off + 1] == bs[lo + off + 1]);
    assert(sub[off + 2] == bs[lo + off + 2]);
    assert(sub[off + 3] == bs[lo + off + 3]);
    assert(sub[off + 4] == bs[lo + off + 4]);
    assert(sub[off + 5] == bs[lo + off + 5]);
    assert(sub[off + 6] == bs[lo + off + 6]);
    assert(sub[off + 7] == bs[lo + off + 7]);
}

pub proof fn lemma_spec_merkle_open_root_mismatch(
    st: SpecState,
    root: Seq<u8>,
    block_length: u64,
    queries: Seq<u64>,
    row_words: nat,
    leaf_words: nat,
    height: nat,
    leaves: Seq<(u64, Seq<K>)>,
    proof1: Seq<u8>,
    top: Seq<(u64, Seq<u8>)>,
    proof2: Seq<u8>,
    bad_i: int,
)
    requires
        spec_log2_strict(block_length as nat) == Some(height),
        spec_read_leaves_back(spec_sort_dedup_u64(queries), row_words, leaf_words, st.proof) == Some((leaves, proof1)),
        spec_climb_levels(height, spec_hash_leaves(leaves), proof1) == Some((top, proof2)),
        0 <= bad_i < top.len(),
        top[bad_i].1 != root,
    ensures
        spec_merkle_open(st, root, block_length, queries, row_words, leaf_words) is None,
{
    reveal(spec_merkle_open);
    assert(!spec_all_roots_match(top, root));
}

proof fn lemma_spec_powers_from_eq(acc: E, base: E, start: nat, count: nat)
    requires
        acc == e_pow_spec(base, start),
    ensures
        spec_powers_from(acc, base, count) =~= Seq::new(count, |i: int| e_pow_spec(base, start + (i as nat))),
    decreases count,
{
    if count > 0 {
        lemma_spec_powers_from_eq(e_mul_spec(acc, base), base, start + 1, (count - 1) as nat);
    }
}

pub proof fn lemma_spec_powers_eq(base: E, count: nat)
    ensures
        spec_powers(base, count) =~= Seq::new(count, |i: int| e_pow_spec(base, i as nat)),
{
    lemma_spec_powers_from_eq(e_one(), base, 0, count);
}

pub proof fn lemma_u64_shr_eq_div_pow2(x: u64, k: nat)
    requires
        k < 64,
    ensures
        (x >> (k as u64)) as nat == (x as nat) / pow2(k),
    decreases k,
{
    if k == 0 {
        assert((x >> 0u64) == x) by (bit_vector);
        assert(pow2(0) == 1);
    } else {
        let k1 = (k - 1) as nat;
        let x1: u64 = x >> 1u64;
        lemma_u64_shr_eq_div_pow2(x1, k1);
        let k1u = k1 as u64;
        let ku = k as u64;
        assert(((x >> 1u64) >> k1u) == (x >> ku)) by (bit_vector)
            requires k1u < 63u64, ku == add(k1u, 1u64);
        assert((x >> 1u64) == x / 2u64) by (bit_vector);
        lemma_pow2_pos_spec(k1);
        vstd::arithmetic::div_mod::lemma_div_denominator(x as int, 2, pow2(k1) as int);
        assert(pow2(k) == 2 * pow2(k1));
    }
}

pub proof fn lemma_spec_lookup_leaf_unique(leaves: Seq<(u64, Seq<K>)>, m: int)
    requires
        0 <= m < leaves.len(),
        forall|a: int, b: int| 0 <= a < b < leaves.len() ==> leaves[a].0 < leaves[b].0,
    ensures
        spec_lookup_leaf(leaves, leaves[m].0) == leaves[m].1,
    decreases m,
{
    if m > 0 {
        assert(leaves[0].0 < leaves[m].0);
        let tail = leaves.subrange(1, leaves.len() as int);
        lemma_spec_lookup_leaf_unique(tail, m - 1);
    }
}

proof fn lemma_inj_nat_surj(f: Seq<nat>, n: nat, y: nat)
    requires
        f.len() == n,
        y < n,
        forall|i: int| 0 <= i < n ==> f[i] < n,
        forall|i: int, j: int| 0 <= i < j < n ==> f[i] != f[j],
    ensures
        spec_in_order(f, y),
    decreases n,
{
    if n > 0 {
        let n1 = (n - 1) as nat;
        if exists|k: int| 0 <= k < n && f[k] == n1 {
            let k = choose|k: int| 0 <= k < n && f[k] == n1;
            if y == n1 {
                assert(0 <= k < n && f[k] == y);
            } else {
                let g = Seq::new(n1, |i: int| if i == k { f[n1 as int] } else { f[i] });
                assert forall|i: int| 0 <= i < n1 implies g[i] < n1 by {
                    if i == k {
                        assert(k < n1 as int && f[n1 as int] != f[k]);
                    } else {
                        assert(i != k && f[i] != f[k]);
                    }
                };
                assert forall|i: int, j: int| 0 <= i < j < n1 implies g[i] != g[j] by {
                    if i == k {
                        assert(f[n1 as int] != f[j]);
                    } else if j == k {
                        assert(f[i] != f[n1 as int]);
                    } else {
                        assert(f[i] != f[j]);
                    }
                };
                lemma_inj_nat_surj(g, n1, y);
                let x = choose|x: int| 0 <= x < n1 && g[x] == y;
                if x == k {
                    assert(0 <= (n1 as int) && (n1 as int) < n && f[n1 as int] == y);
                } else {
                    assert(0 <= x && x < n && f[x] == y);
                }
            }
        } else {
            let g = f.subrange(0, n1 as int);
            assert forall|i: int| 0 <= i < n1 implies g[i] < n1 by {
                assert(f[i] != n1);
            };
            let target = f[n1 as int];
            assert(target < n1);
            lemma_inj_nat_surj(g, n1, target);
            let x = choose|x: int| 0 <= x < n1 && g[x] == target;
            assert(f[x] == f[n1 as int]);
        }
    }
}

proof fn lemma_sum_block_sizes_eq_prefix(sizes: Seq<usize>, order: Seq<usize>, count: nat)
    requires
        count <= order.len(),
        order.len() == sizes.len(),
        forall|p: int| 0 <= p < order.len() ==> (order[p] as int) < sizes.len(),
    ensures
        crate::multilinear::sum_block_sizes(sizes, order, count) ==
            spec_stack_prefix_sum(
                Seq::new(sizes.len(), |i: int| sizes[i] as nat),
                Seq::new(order.len(), |i: int| order[i] as nat),
                count,
            ),
    decreases count,
{
    if count > 0 {
        lemma_sum_block_sizes_eq_prefix(sizes, order, (count - 1) as nat);
    }
}

pub proof fn lemma_spec_stack_offsets_eq(
    sizes: Seq<usize>,
    offsets: Seq<u64>,
    stack_log: usize,
    total: u64,
    order: Seq<usize>,
)
    requires
        offsets.len() == sizes.len(),
        crate::multilinear::is_canonical_stack_offsets(sizes, offsets, total, order),
        total <= 1u64 ==> stack_log == 0,
        total > 1u64 ==> (1 <= stack_log <= 64 && pow2((stack_log - 1) as nat) < (total as nat) && (total as nat) <= pow2(stack_log as nat)),
    ensures
        ({
            let sizes_n = Seq::new(sizes.len(), |i: int| sizes[i] as nat);
            let offsets_n = Seq::new(offsets.len(), |i: int| offsets[i] as nat);
            (offsets_n, stack_log as nat, total as nat) == spec_stack_offsets(sizes_n)
        }),
{
    reveal(crate::multilinear::is_canonical_stack_offsets);
    let sizes_n = Seq::new(sizes.len(), |i: int| sizes[i] as nat);
    let order_n = Seq::new(order.len(), |i: int| order[i] as nat);
    let offsets_n = Seq::new(offsets.len(), |i: int| offsets[i] as nat);
    assert(spec_is_stack_order(sizes_n, order_n));
    let chosen = spec_stack_order(sizes_n);
    assert(spec_is_stack_order(sizes_n, chosen));
    assert forall|idx: nat| idx < sizes_n.len() implies #[trigger] spec_in_order(order_n, idx) by {
        lemma_inj_nat_surj(order_n, sizes_n.len(), idx);
    };
    assert forall|idx: nat| idx < sizes_n.len() implies #[trigger] spec_in_order(chosen, idx) by {
        lemma_inj_nat_surj(chosen, sizes_n.len(), idx);
    };
    lemma_spec_stack_order_unique(sizes_n, order_n, chosen);
    assert(order_n =~= chosen);
    lemma_sum_block_sizes_eq_prefix(sizes, order, sizes.len());
    lemma_spec_log2_ceil_unique(total as nat, stack_log as nat);
    let (spec_offs, spec_log, spec_tot) = spec_stack_offsets(sizes_n);
    assert(spec_tot == total as nat);
    assert(spec_log == stack_log as nat);
    assert forall|i: int| 0 <= i < sizes.len() implies offsets_n[i] == spec_offs[i] by {
        assert(spec_in_order(chosen, i as nat));
        let p = spec_pos_in_order(chosen, i as nat);
        assert(p < chosen.len() && chosen[p as int] == i as nat);
        assert(order[p as int] as int == i);
        lemma_sum_block_sizes_eq_prefix(sizes, order, p);
    };
    assert(offsets_n =~= spec_offs);
}

pub proof fn lemma_spec_form_zero_eval(cols: Seq<E>)
    ensures
        spec_form_eval(spec_form_zero(), cols) == e_zero(),
{
    let terms = Seq::<(Seq<nat>, E)>::empty();
    assert(Seq::new(terms.len(), |i: int| e_mul_spec(terms[i].1, spec_monomial_eval(terms[i].0, cols))) =~= Seq::<E>::empty());
}

pub proof fn lemma_spec_form_const_eval(v: E, cols: Seq<E>)
    ensures
        spec_form_eval(spec_form_const(v), cols) == v,
{
    let f = spec_form_const(v);
    let s = Seq::new(f.terms.len(), |i: int| e_mul_spec(f.terms[i].1, spec_monomial_eval(f.terms[i].0, cols)));
    assert(s.len() == 1);
    assert(s.drop_last() =~= Seq::<E>::empty());
    assert(spec_monomial_eval(Seq::<nat>::empty(), cols) == e_one());
    lemma_e_mul_one(v);
    assert(s[0] == v);
    reveal_with_fuel(e_sum_spec, 2);
    lemma_e_add_comm(e_zero(), v);
    lemma_e_add_zero(v);
}

pub proof fn lemma_spec_form_col_eval(idx: nat, exp: nat, cols: Seq<E>)
    requires
        idx < cols.len(),
    ensures
        spec_form_eval(spec_form_col(idx, exp), cols) == e_mul_spec(spec_gpow(exp), cols[idx as int]),
{
    let f = spec_form_col(idx, exp);
    let m = seq![idx];
    reveal_with_fuel(spec_monomial_eval, 3);
    assert(m.subrange(0, 0) =~= Seq::<nat>::empty());
    assert(spec_monomial_eval(m, cols) == e_mul_spec(e_one(), cols[idx as int]));
    lemma_e_mul_comm(e_one(), cols[idx as int]);
    lemma_e_mul_one(cols[idx as int]);
    let val = e_mul_spec(spec_gpow(exp), cols[idx as int]);
    let s = Seq::new(f.terms.len(), |i: int| e_mul_spec(f.terms[i].1, spec_monomial_eval(f.terms[i].0, cols)));
    assert(s.len() == 1 && s[0] == val);
    assert(s.drop_last() =~= Seq::<E>::empty());
    reveal_with_fuel(e_sum_spec, 2);
    lemma_e_add_comm(e_zero(), val);
    lemma_e_add_zero(val);
}

pub proof fn lemma_spec_form_prod_eval(a: nat, b: nat, exp: nat, cols: Seq<E>)
    requires
        a < cols.len(),
        b < cols.len(),
    ensures
        spec_form_eval(spec_form_prod(a, b, exp), cols) ==
            e_mul_spec(spec_gpow(exp), e_mul_spec(cols[a as int], cols[b as int])),
{
    let lo = if a <= b { a } else { b };
    let hi = if a <= b { b } else { a };
    let f = spec_form_prod(a, b, exp);
    let m = seq![lo, hi];
    reveal_with_fuel(spec_monomial_eval, 4);
    assert(m.subrange(0, 1) =~= seq![lo]);
    assert(seq![lo].subrange(0, 0) =~= Seq::<nat>::empty());
    assert(spec_monomial_eval(seq![lo], cols) == e_mul_spec(e_one(), cols[lo as int]));
    lemma_e_mul_comm(e_one(), cols[lo as int]);
    lemma_e_mul_one(cols[lo as int]);
    assert(spec_monomial_eval(m, cols) == e_mul_spec(cols[lo as int], cols[hi as int]));
    if a > b {
        lemma_e_mul_comm(cols[lo as int], cols[hi as int]);
    }
    let val = e_mul_spec(spec_gpow(exp), e_mul_spec(cols[a as int], cols[b as int]));
    let s = Seq::new(f.terms.len(), |i: int| e_mul_spec(f.terms[i].1, spec_monomial_eval(f.terms[i].0, cols)));
    assert(s.len() == 1 && s[0] == val);
    assert(s.drop_last() =~= Seq::<E>::empty());
    reveal_with_fuel(e_sum_spec, 2);
    lemma_e_add_comm(e_zero(), val);
    lemma_e_add_zero(val);
}

proof fn lemma_e_sum_scale_left_ps(w: E, xs: Seq<E>)
    ensures
        e_sum_spec(Seq::new(xs.len(), |i: int| e_mul_spec(w, xs[i]))) == e_mul_spec(w, e_sum_spec(xs)),
    decreases xs.len(),
{
    if xs.len() == 0 {
        lemma_e_mul_zero(w);
    } else {
        let x1 = xs.drop_last();
        lemma_e_sum_scale_left_ps(w, x1);
        let scaled = Seq::new(xs.len(), |i: int| e_mul_spec(w, xs[i]));
        assert(scaled.drop_last() =~= Seq::new(x1.len(), |i: int| e_mul_spec(w, x1[i])));
        crate::field::lemma_e_mul_distrib_right(w, e_sum_spec(x1), xs.last());
    }
}

pub proof fn lemma_spec_form_add_scaled_eval(f: SpecForm, other: SpecForm, w: E, cols: Seq<E>)
    ensures
        spec_form_eval(spec_form_add_scaled(f, other, w), cols) ==
            e_add_spec(spec_form_eval(f, cols), e_mul_spec(w, spec_form_eval(other, cols))),
{
    let res = spec_form_add_scaled(f, other, w);
    let s_f = Seq::new(f.terms.len(), |i: int| e_mul_spec(f.terms[i].1, spec_monomial_eval(f.terms[i].0, cols)));
    let s_o = Seq::new(other.terms.len(), |i: int| e_mul_spec(other.terms[i].1, spec_monomial_eval(other.terms[i].0, cols)));
    let s_sc = Seq::new(other.terms.len(), |i: int| e_mul_spec(w, s_o[i]));
    let s_all = Seq::new(res.terms.len(), |i: int| e_mul_spec(res.terms[i].1, spec_monomial_eval(res.terms[i].0, cols)));
    assert forall|i: int| 0 <= i < other.terms.len() implies s_all[f.terms.len() + i] == s_sc[i] by {
        lemma_e_mul_assoc(w, other.terms[i].1, spec_monomial_eval(other.terms[i].0, cols));
    };
    assert(s_all =~= s_f + s_sc);
    crate::multilinear::lemma_e_sum_concat(s_f, s_sc);
    lemma_e_sum_scale_left_ps(w, s_o);
}

pub proof fn lemma_spec_form_add_eval(a: SpecForm, b: SpecForm, cols: Seq<E>)
    ensures
        spec_form_eval(spec_form_add(a, b), cols) == e_add_spec(spec_form_eval(a, cols), spec_form_eval(b, cols)),
{
    lemma_spec_form_add_scaled_eval(a, b, e_one(), cols);
    lemma_e_mul_comm(e_one(), spec_form_eval(b, cols));
    lemma_e_mul_one(spec_form_eval(b, cols));
}

pub proof fn lemma_spec_form_sum_empty(cols: Seq<E>)
    ensures
        spec_form_eval(spec_form_sum(Seq::empty()), cols) == e_zero(),
{
    lemma_spec_form_zero_eval(cols);
}

pub proof fn lemma_spec_form_sum_snoc(fs: Seq<SpecForm>, f: SpecForm, cols: Seq<E>)
    ensures
        spec_form_eval(spec_form_sum(fs.push(f)), cols) ==
            e_add_spec(spec_form_eval(spec_form_sum(fs), cols), spec_form_eval(f, cols)),
{
    let p = fs.push(f);
    assert(p.subrange(0, p.len() - 1) =~= fs);
    assert(p[p.len() - 1] == f);
    lemma_spec_form_add_eval(spec_form_sum(fs), f, cols);
}

pub open spec fn spec_sum_pow2(sizes: Seq<nat>) -> nat
    decreases sizes.len(),
{
    if sizes.len() == 0 {
        0
    } else {
        spec_sum_pow2(sizes.drop_last()) + pow2(sizes.last())
    }
}

pub proof fn lemma_spec_sum_pow2_concat(a: Seq<nat>, b: Seq<nat>)
    ensures
        spec_sum_pow2(a + b) == spec_sum_pow2(a) + spec_sum_pow2(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        let b1 = b.drop_last();
        lemma_spec_sum_pow2_concat(a, b1);
        assert((a + b).drop_last() =~= a + b1);
        assert((a + b).last() == b.last());
    }
}

proof fn lemma_spec_sum_pow2_remove_at(s: Seq<nat>, idx: int)
    requires
        0 <= idx < s.len(),
    ensures
        spec_sum_pow2(s) == pow2(s[idx]) + spec_sum_pow2(s.subrange(0, idx) + s.subrange(idx + 1, s.len() as int)),
{
    let left = s.subrange(0, idx);
    let mid = seq![s[idx]];
    let right = s.subrange(idx + 1, s.len() as int);
    assert(s =~= (left + mid) + right);
    lemma_spec_sum_pow2_concat(left, mid);
    lemma_spec_sum_pow2_concat(left + mid, right);
    lemma_spec_sum_pow2_concat(left, right);
    assert(mid.drop_last() =~= Seq::<nat>::empty());
    reveal_with_fuel(spec_sum_pow2, 2);
    assert(spec_sum_pow2(mid) == pow2(s[idx]));
}

proof fn lemma_spec_stack_prefix_sum_shift(sizes: Seq<nat>, order: Seq<nat>, idx: nat, count: nat)
    requires
        idx < sizes.len(),
        count <= order.len(),
        forall|p: int| 0 <= p < count ==> order[p] < sizes.len() && order[p] != idx,
    ensures
        ({
            let rem_sizes = sizes.subrange(0, idx as int) + sizes.subrange((idx + 1) as int, sizes.len() as int);
            let rem_order = Seq::new(count, |p: int| if order[p] < idx { order[p] } else { (order[p] - 1) as nat });
            spec_stack_prefix_sum(sizes, order, count) == spec_stack_prefix_sum(rem_sizes, rem_order, count)
        }),
    decreases count,
{
    if count > 0 {
        let rem_sizes = sizes.subrange(0, idx as int) + sizes.subrange((idx + 1) as int, sizes.len() as int);
        let c1 = (count - 1) as nat;
        lemma_spec_stack_prefix_sum_shift(sizes, order, idx, c1);
        let ro_c = Seq::new(count, |p: int| if order[p] < idx { order[p] } else { (order[p] - 1) as nat });
        let ro_c1 = Seq::new(c1, |p: int| if order[p] < idx { order[p] } else { (order[p] - 1) as nat });
        lemma_spec_stack_prefix_sum_eq_prefix(rem_sizes, ro_c, ro_c1, c1);
        let o_last = order[c1 as int];
        if o_last < idx {
            assert(rem_sizes[o_last as int] == sizes[o_last as int]);
        } else {
            assert(rem_sizes[(o_last - 1) as int] == sizes[o_last as int]);
        }
    }
}

proof fn lemma_spec_stack_prefix_sum_eq_prefix(sizes: Seq<nat>, o1: Seq<nat>, o2: Seq<nat>, count: nat)
    requires
        count <= o1.len(),
        count <= o2.len(),
        forall|p: int| 0 <= p < count ==> o1[p] == o2[p],
    ensures
        spec_stack_prefix_sum(sizes, o1, count) == spec_stack_prefix_sum(sizes, o2, count),
    decreases count,
{
    if count > 0 {
        lemma_spec_stack_prefix_sum_eq_prefix(sizes, o1, o2, (count - 1) as nat);
    }
}

proof fn lemma_spec_stack_prefix_eq_sum_pow2(sizes: Seq<nat>, order: Seq<nat>)
    requires
        order.len() == sizes.len(),
        forall|p: int| 0 <= p < order.len() ==> order[p] < sizes.len(),
        forall|p: int, q: int| 0 <= p < q < order.len() ==> order[p] != order[q],
    ensures
        spec_stack_prefix_sum(sizes, order, sizes.len()) == spec_sum_pow2(sizes),
    decreases sizes.len(),
{
    if sizes.len() > 0 {
        let n1 = (sizes.len() - 1) as nat;
        let idx = order[n1 as int];
        lemma_spec_sum_pow2_remove_at(sizes, idx as int);
        let rem_sizes = sizes.subrange(0, idx as int) + sizes.subrange((idx + 1) as int, sizes.len() as int);
        let rem_order = Seq::new(n1, |p: int| if order[p] < idx { order[p] } else { (order[p] - 1) as nat });
        lemma_spec_stack_prefix_sum_shift(sizes, order, idx, n1);
        lemma_spec_stack_prefix_eq_sum_pow2(rem_sizes, rem_order);
    }
}

pub proof fn lemma_spec_stack_total_eq_sum_pow2(sizes: Seq<nat>, order: Seq<nat>)
    requires
        spec_is_stack_order(sizes, order),
    ensures
        spec_stack_offsets(sizes).2 == spec_sum_pow2(sizes),
{
    let chosen = spec_stack_order(sizes);
    assert(spec_is_stack_order(sizes, chosen));
    assert forall|idx: nat| idx < sizes.len() implies #[trigger] spec_in_order(order, idx) by {
        lemma_inj_nat_surj(order, sizes.len(), idx);
    };
    assert forall|idx: nat| idx < sizes.len() implies #[trigger] spec_in_order(chosen, idx) by {
        lemma_inj_nat_surj(chosen, sizes.len(), idx);
    };
    lemma_spec_stack_order_unique(sizes, order, chosen);
    assert(order =~= chosen);
    lemma_spec_stack_prefix_eq_sum_pow2(sizes, chosen);
}

pub proof fn lemma_spec_log2_ceil_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        spec_log2_ceil(a) <= spec_log2_ceil(b),
    decreases a,
{
    if a > 1 {
        assert(((a + 1) / 2) <= ((b + 1) / 2));
        lemma_spec_log2_ceil_mono(((a + 1) / 2) as nat, ((b + 1) / 2) as nat);
    }
}

pub proof fn lemma_sep_bytecode_eq()
    ensures
        spec_sep_bytecode() == (E { c0: 4u64, c1: 0u64 }),
{
    reveal_with_fuel(e_pow_spec, 3);
    assert(e_pow_spec(E::GEN, 0) == e_one());
    lemma_e_mul_comm(e_one(), E::GEN);
    lemma_e_mul_one(E::GEN);
    assert(e_pow_spec(E::GEN, 1) == E::GEN);
    assert(e_pow_spec(E::GEN, 2) == e_mul_spec(E::GEN, E::GEN));
    reveal(e_mul_spec);
    crate::field::lemma_times_x_eq_mul_2(2u64);
    crate::field::lemma_k_mul_zero_right(2u64);
    crate::field::lemma_k_mul_zero_left(2u64);
    crate::field::lemma_k_mul_zero_left(0u64);
    assert(((2u64 << 1u64) ^ (0u64.wrapping_sub(2u64 >> 63u64) & 0x1Bu64)) == 4u64 && (4u64 ^ 0u64) == 4u64 && (0u64 ^ 0u64 ^ 0u64) == 0u64) by (bit_vector);
}

} // verus!
