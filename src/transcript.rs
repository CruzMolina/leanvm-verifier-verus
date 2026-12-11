//! Verified Fiat-Shamir duplex sponge, proof transport cursors, grinding PoW,
//! pruned batch Merkle multi-opening, and sumcheck round verification.
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/transcript.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::error::{VerifierError, require};
use crate::field::{
    E, K, e_add_spec, e_mul_spec, e_one, e_pow_spec, e_zero,
    lemma_e_add_assoc, lemma_e_add_comm, lemma_e_add_self, lemma_e_add_zero,
    lemma_e_mul_assoc, lemma_e_mul_comm, lemma_e_mul_distrib_left, lemma_e_mul_distrib_right,
    lemma_e_mul_one, lemma_e_mul_zero, lemma_e_one_plus_r_plus_r, pow2,
};
use crate::hash::{
    Digest, STATE_LANES, keccak_f, keccak_f_spec, read_u64_le, u64_from_le_seq,
};
use crate::merkle::{
    MerklePath, hash_leaf, hash_leaf_spec, hash_pair, hash_pair_spec, merkle_climb_spec,
    merkle_path_root_spec,
};
use crate::multilinear::{
    e_sum_spec, lemma_e_sum_concat, lemma_poly_eval_eq_power_sum, lemma_pow2_mono,
    lemma_pow2_pos, lemma_pow2_u64_shift, log2_strict, poly_eval, poly_eval_spec,
};

verus! {

pub const DS_OBSERVE: u64 = 1;
pub const DS_POW_NONCE: u64 = 4;
/// Scalars that wait to be absorbed: four, a scalar taking four rate lanes.
pub const RATE_SCALARS: usize = 4;

/// Round-by-round target (bits): every verifier message's error, after its grind, is at most `2^-SECURITY_BITS`.
pub const SECURITY_BITS: u32 = 125;

// ============================================================================
// Pure duplex sponge specification & verified `Sponge`
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sponge {
    pub state: [u64; STATE_LANES],
    pub pending: [(E, u64); RATE_SCALARS],
    pub n_pending: usize,
    /// The challenge a grind's permutation drew, which the next [`Self::sample`] returns.
    pub ground: Option<E>,
}

pub open spec fn sponge_init_lanes_spec(iv: Digest, pub_in: Digest) -> Seq<u64> {
    let iv_w = iv.words_spec();
    let pi_w = pub_in.words_spec();
    Seq::new(25, |i: int|
        if i < 4 { iv_w[i] }
        else if i < 8 { pi_w[i - 4] }
        else { 0u64 }
    )
}

pub open spec fn sponge_duplex_input_spec(state: Seq<u64>, pending: Seq<(E, u64)>, n_pending: nat) -> Seq<u64> {
    Seq::new(25, |i: int|
        if i < 16 {
            let slot = i / 4;
            let lane = i % 4;
            if slot < n_pending as int {
                if lane == 0 { pending[slot].0.c0 }
                else if lane == 1 { pending[slot].0.c1 }
                else if lane == 2 { 0u64 }
                else { pending[slot].1 }
            } else {
                0u64
            }
        } else {
            state[i]
        }
    )
}

pub open spec fn sponge_duplex_spec(s: Sponge) -> Sponge {
    let out_state = keccak_f_spec(sponge_duplex_input_spec(s.state@, s.pending@, s.n_pending as nat));
    Sponge {
        state: s.state, // view tracked via state@ == out_state
        pending: s.pending,
        n_pending: 0,
        ground: s.ground,
    }
}

#[verifier::opaque]
pub open spec fn sponge_absorb_nonce_state_spec(s: Sponge, nonce: E) -> Seq<u64> {
    let base_state = if s.n_pending == RATE_SCALARS {
        keccak_f_spec(sponge_duplex_input_spec(s.state@, s.pending@, s.n_pending as nat))
    } else {
        s.state@
    };
    let idx: int = if s.n_pending == RATE_SCALARS { 0 } else { s.n_pending as int };
    let next_pending = s.pending@.update(idx, (nonce, DS_POW_NONCE));
    keccak_f_spec(sponge_duplex_input_spec(base_state, next_pending, (idx + 1) as nat))
}

impl Sponge {
    pub open spec fn wf(&self) -> bool {
        self.n_pending <= RATE_SCALARS
    }

    /// One permutation of the IV and the public input, from the zero state.
    pub fn new(fiat_shamir_iv: Digest, public_input: Digest) -> (out: Self)
        ensures
            out.wf(),
            out.state@ == keccak_f_spec(sponge_init_lanes_spec(fiat_shamir_iv, public_input)),
            out.n_pending == 0,
            out.ground is None,
    {
        let mut state: [u64; STATE_LANES] = [0u64; STATE_LANES];
        let iv_w = fiat_shamir_iv.words();
        let pi_w = public_input.words();
        state[0] = iv_w[0];
        state[1] = iv_w[1];
        state[2] = iv_w[2];
        state[3] = iv_w[3];
        state[4] = pi_w[0];
        state[5] = pi_w[1];
        state[6] = pi_w[2];
        state[7] = pi_w[3];
        proof {
            assert(state@ =~= sponge_init_lanes_spec(fiat_shamir_iv, public_input));
        }
        keccak_f(&mut state);
        Self {
            state,
            pending: [(E::ZERO, 0u64); RATE_SCALARS],
            n_pending: 0,
            ground: None,
        }
    }

    pub fn duplex(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).state@ == keccak_f_spec(
                sponge_duplex_input_spec(old(self).state@, old(self).pending@, old(self).n_pending as nat)
            ),
            final(self).pending == old(self).pending,
            final(self).n_pending == 0,
            final(self).ground == old(self).ground,
    {
        let mut input: [u64; STATE_LANES] = self.state;
        let mut z: usize = 0;
        while z < 16
            invariant
                0 <= z <= 16,
                forall|k: int| 0 <= k < z ==> input@[k] == 0u64,
                forall|k: int| 16 <= k < 25 ==> input@[k] == self.state@[k],
            decreases 16 - z,
        {
            input[z] = 0;
            z = z + 1;
        }
        let mut i: usize = 0;
        while i < self.n_pending
            invariant
                0 <= i <= self.n_pending <= RATE_SCALARS,
                forall|k: int| 0 <= k < 4 * i ==>
                    input@[k] == (
                        if k % 4 == 0 { self.pending@[k / 4].0.c0 }
                        else if k % 4 == 1 { self.pending@[k / 4].0.c1 }
                        else if k % 4 == 2 { 0u64 }
                        else { self.pending@[k / 4].1 }
                    ),
                forall|k: int| 4 * i <= k < 16 ==> input@[k] == 0u64,
                forall|k: int| 16 <= k < 25 ==> input@[k] == self.state@[k],
            decreases self.n_pending - i,
        {
            let (value, tag) = self.pending[i];
            input[4 * i] = value.c0;
            input[4 * i + 1] = value.c1;
            input[4 * i + 2] = 0;
            input[4 * i + 3] = tag;
            proof {
                assert((4 * i) as int / 4 == i as int && (4 * i) as int % 4 == 0);
                assert((4 * i + 1) as int / 4 == i as int && (4 * i + 1) as int % 4 == 1);
                assert((4 * i + 2) as int / 4 == i as int && (4 * i + 2) as int % 4 == 2);
                assert((4 * i + 3) as int / 4 == i as int && (4 * i + 3) as int % 4 == 3);
            }
            i = i + 1;
        }
        proof {
            assert(input@ =~= sponge_duplex_input_spec(self.state@, self.pending@, self.n_pending as nat));
        }
        keccak_f(&mut input);
        self.state = input;
        self.n_pending = 0;
    }

    pub fn absorb(&mut self, value: E, tag: u64)
        requires
            old(self).wf(),
            old(self).ground is None,
        ensures
            final(self).wf(),
            final(self).ground is None,
            1 <= final(self).n_pending <= RATE_SCALARS,
            old(self).n_pending < RATE_SCALARS ==> (
                final(self).state@ == old(self).state@
                && final(self).pending@ == old(self).pending@.update(old(self).n_pending as int, (value, tag))
                && final(self).n_pending == old(self).n_pending + 1
            ),
            old(self).n_pending == RATE_SCALARS ==> (
                final(self).state@ == keccak_f_spec(
                    sponge_duplex_input_spec(old(self).state@, old(self).pending@, old(self).n_pending as nat)
                )
                && final(self).pending@ == old(self).pending@.update(0, (value, tag))
                && final(self).n_pending == 1
            ),
    {
        if self.n_pending == RATE_SCALARS {
            self.duplex();
        }
        self.pending[self.n_pending] = (value, tag);
        self.n_pending = self.n_pending + 1;
    }

    pub fn observe(&mut self, value: E)
        requires
            old(self).wf(),
            old(self).ground is None,
        ensures
            final(self).wf(),
            final(self).ground is None,
    {
        self.absorb(value, DS_OBSERVE);
    }

    pub fn sample(&mut self) -> (out: E)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).ground is None,
            old(self).ground is Some ==> out == old(self).ground.unwrap(),
    {
        match self.ground {
            Some(v) => {
                self.ground = None;
                v
            }
            None => {
                self.duplex();
                E::new(self.state[0], self.state[1])
            }
        }
    }

    /// Absorb a grinding nonce and permute: lanes 0..2 become the next challenge (`ground`),
    /// and lane 2 is returned as the proof-of-work value.
    pub fn absorb_nonce(&mut self, nonce: E) -> (pow: u64)
        requires
            old(self).wf(),
            old(self).ground is None,
        ensures
            final(self).wf(),
            final(self).state@ == sponge_absorb_nonce_state_spec(*old(self), nonce),
            final(self).ground == Some(E { c0: final(self).state@[0], c1: final(self).state@[1] }),
            pow == final(self).state@[2],
            final(self).n_pending == 0,
    {
        proof { reveal(sponge_absorb_nonce_state_spec); }
        self.absorb(nonce, DS_POW_NONCE);
        self.duplex();
        self.ground = Some(E::new(self.state[0], self.state[1]));
        self.state[2]
    }
}

// ============================================================================
// Exact grinding bits & round-by-round security bound (`numerator <= 2^(bits + 3)`)
// ============================================================================

proof fn lemma_pow2_u128_shift(k: nat)
    requires
        k < 128,
    ensures
        (1u128 << (k as u128)) as nat == pow2(k),
    decreases k,
{
    if k == 0 {
        assert((1u128 << 0u128) == 1u128) by (bit_vector);
    } else {
        let k1 = (k - 1) as nat;
        lemma_pow2_u128_shift(k1);
        let k1u = k1 as u128;
        let ku = k as u128;
        assert((1u128 << ku) == add(1u128 << k1u, 1u128 << k1u) &&
            (1u128 << k1u) <= 0x4000_0000_0000_0000_0000_0000_0000_0000u128)
            by (bit_vector)
            requires k1u < 127u128, ku == add(k1u, 1u128);
    }
}

proof fn lemma_pow2_128()
    ensures
        pow2(128) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat,
{
    lemma_pow2_u128_shift(127);
    assert((1u128 << 127u128) == 0x8000_0000_0000_0000_0000_0000_0000_0000u128) by (bit_vector);
    assert(pow2(128) == 2 * pow2(127));
}

/// The fewest grinding bits bringing round-by-round error `numerator / (2^128 * 2^bits)` to `<= 2^-125`.
/// Formally verified to satisfy `(numerator as nat) <= pow2(out as nat + 128 - SECURITY_BITS)` for ALL `u128`!
pub fn grinding_bits(numerator: u128) -> (out: u32)
    ensures
        numerator <= 1u128 ==> out == 0u32,
        out <= SECURITY_BITS,
        (numerator as nat) <= pow2((out as nat) + (128u32 - SECURITY_BITS) as nat),
{
    if numerator <= 1 {
        proof {
            assert(pow2(0) == 1);
            assert(pow2(1) == 2);
            assert(pow2(2) == 4);
            assert(pow2(3) == 8);
        }
        return 0;
    }
    let m: u128 = numerator - 1;
    let mut log: u32 = 0;
    let mut cur: u128 = m;
    proof {
        assert((m >> 0u128) == m) by (bit_vector);
    }
    while cur > 0
        invariant
            0 <= log <= 128,
            m == numerator - 1,
            m >= 1,
            log < 128 ==> cur == (m >> (log as u128)),
            log == 128 ==> cur == 0u128,
            cur == 0u128 ==> (m as nat) < pow2(log as nat),
        decreases 128 - log,
    {
        proof {
            let lu = log as u128;
            if log == 127 {
                assert(((m >> 127u128) >> 1u128) == 0u128) by (bit_vector);
                lemma_pow2_128();
            } else {
                let l1u = (log + 1) as u128;
                lemma_pow2_u128_shift((log + 1) as nat);
                assert(((m >> lu) >> 1u128) == (m >> l1u)) by (bit_vector)
                    requires lu < 127u128, l1u == add(lu, 1u128);
                assert((m >> l1u) == 0u128 ==> m < (1u128 << l1u)) by (bit_vector)
                    requires l1u < 128u128;
            }
        }
        cur = cur >> 1;
        log = log + 1;
    }
    let margin: u32 = 128 - SECURITY_BITS;
    if log <= margin {
        proof {
            lemma_pow2_mono(log as nat, margin as nat);
        }
        0
    } else {
        log - margin
    }
}

// ============================================================================
// Sumcheck round-polynomial algebraic soundness lemmas
// ============================================================================

pub proof fn lemma_poly_eval_zero(coeffs: Seq<E>)
    requires
        coeffs.len() >= 1,
    ensures
        poly_eval_spec(coeffs, e_zero()) == coeffs[0],
{
    let tail = coeffs.subrange(1, coeffs.len() as int);
    lemma_e_mul_zero(poly_eval_spec(tail, e_zero()));
    lemma_e_add_zero(coeffs[0]);
}

pub proof fn lemma_poly_eval_one(coeffs: Seq<E>)
    ensures
        poly_eval_spec(coeffs, e_one()) == e_sum_spec(coeffs),
    decreases coeffs.len(),
{
    if coeffs.len() > 0 {
        let tail = coeffs.subrange(1, coeffs.len() as int);
        lemma_poly_eval_one(tail);
        lemma_e_mul_one(e_sum_spec(tail));
        assert(coeffs =~= seq![coeffs[0]] + tail);
        lemma_e_sum_concat(seq![coeffs[0]], tail);
        assert(seq![coeffs[0]].drop_last() =~= Seq::<E>::empty());
        assert(e_sum_spec(Seq::<E>::empty()) == e_zero());
        assert(seq![coeffs[0]].last() == coeffs[0]);
        lemma_e_add_zero(coeffs[0]);
        lemma_e_add_comm(coeffs[0], e_sum_spec(tail));
    }
}

/// Soundness of un-weighted sumcheck round reconstruction: `q(0) + q(1) == claim`.
pub proof fn lemma_sumcheck_poly_none_sound(c0: E, claim: E, tail: Seq<E>)
    ensures
        ({
            let poly = seq![c0, e_add_spec(claim, e_sum_spec(tail))] + tail;
            e_add_spec(poly_eval_spec(poly, e_zero()), poly_eval_spec(poly, e_one())) == claim
        }),
{
    let s = e_sum_spec(tail);
    let c1 = e_add_spec(claim, s);
    let poly = seq![c0, c1] + tail;
    lemma_poly_eval_zero(poly);
    lemma_poly_eval_one(poly);
    assert(poly[0] == c0);
    lemma_e_sum_concat(seq![c0, c1], tail);
    assert(seq![c0, c1].drop_last() =~= seq![c0]);
    assert(seq![c0].drop_last() =~= Seq::<E>::empty());
    assert(e_sum_spec(Seq::<E>::empty()) == e_zero());
    assert(seq![c0].last() == c0 && seq![c0, c1].last() == c1);
    lemma_e_add_zero(c0);
    assert(e_sum_spec(seq![c0]) == c0);
    assert(e_sum_spec(seq![c0, c1]) == e_add_spec(c0, c1));
    // `c0 + ((c0 + (claim + s)) + s) == claim`:
    lemma_e_add_assoc(c0, c1, s);
    lemma_e_add_assoc(claim, s, s);
    lemma_e_add_self(s);
    lemma_e_add_zero(claim);
    assert(e_add_spec(c1, s) == claim);
    lemma_e_add_assoc(c0, c0, claim);
    lemma_e_add_self(c0);
    lemma_e_add_zero(claim);
}

/// Soundness of equality-weighted sumcheck round reconstruction: `(1 + r) q(0) + r q(1) == claim`.
pub proof fn lemma_sumcheck_poly_some_sound(claim: E, r: E, tail: Seq<E>)
    ensures
        ({
            let poly = seq![e_add_spec(claim, e_mul_spec(r, e_sum_spec(tail)))] + tail;
            e_add_spec(
                e_mul_spec(e_add_spec(e_one(), r), poly_eval_spec(poly, e_zero())),
                e_mul_spec(r, poly_eval_spec(poly, e_one())),
            ) == claim
        }),
{
    let s = e_sum_spec(tail);
    let rs = e_mul_spec(r, s);
    let c0 = e_add_spec(claim, rs);
    let poly = seq![c0] + tail;
    lemma_poly_eval_zero(poly);
    lemma_poly_eval_one(poly);
    assert(poly[0] == c0);
    lemma_e_sum_concat(seq![c0], tail);
    assert(seq![c0].drop_last() =~= Seq::<E>::empty());
    assert(e_sum_spec(Seq::<E>::empty()) == e_zero());
    assert(seq![c0].last() == c0);
    lemma_e_add_zero(c0);
    assert(poly_eval_spec(poly, e_one()) == e_add_spec(c0, s));
    // `(1 + r) * c0 + r * (c0 + s) == (1 + r + r) * c0 + r * s == c0 + r * s == claim`:
    lemma_e_mul_distrib_right(r, c0, s);
    lemma_e_add_assoc(e_mul_spec(e_add_spec(e_one(), r), c0), e_mul_spec(r, c0), rs);
    lemma_e_mul_distrib_left(e_add_spec(e_one(), r), r, c0);
    lemma_e_one_plus_r_plus_r(r);
    lemma_e_mul_one(c0);
    lemma_e_add_assoc(claim, rs, rs);
    lemma_e_add_self(rs);
    lemma_e_add_zero(claim);
}

// ============================================================================
// Verified `Read` and `Transcript` (front/back cursors, PoW, pruned Merkle, sumcheck)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Read {
    pub scalars: Vec<E>,
    pub openings: Vec<Vec<MerklePath>>,
}

impl Read {
    pub fn empty() -> (out: Self)
        ensures
            out.scalars.len() == 0,
            out.openings.len() == 0,
    {
        Self {
            scalars: Vec::new(),
            openings: Vec::new(),
        }
    }
}

pub struct Transcript<'a> {
    pub proof: &'a [u8],
    pub pos_front: usize,
    pub pos_back: usize,
    pub sponge: Sponge,
    pub read: Read,
    pub checked: bool,
}

/// Strictly ascending key lookup in sorted `(u64, T)` pairs.
fn find_u64_digest(nodes: &[(u64, Digest)], target: u64) -> (out: Digest)
    requires
        exists|i: int| 0 <= i < nodes@.len() && nodes@[i].0 == target,
    ensures
        exists|i: int| 0 <= i < nodes@.len() && nodes@[i].0 == target && out == nodes@[i].1,
{
    let mut i: usize = 0;
    while i < nodes.len()
        invariant
            0 <= i <= nodes.len(),
            exists|k: int| i <= k < nodes@.len() && nodes@[k].0 == target,
        decreases nodes.len() - i,
    {
        if nodes[i].0 == target {
            return nodes[i].1;
        }
        i = i + 1;
    }
    proof {
        assert(false);
    }
    Digest([0u8; 32])
}

fn find_u64_leaf(leaves: &[(u64, Vec<K>)], target: u64) -> (out: Vec<K>)
    requires
        exists|i: int| 0 <= i < leaves@.len() && leaves@[i].0 == target,
    ensures
        exists|i: int| 0 <= i < leaves@.len() && leaves@[i].0 == target && out@ == leaves@[i].1@,
{
    let mut i: usize = 0;
    while i < leaves.len()
        invariant
            0 <= i <= leaves.len(),
            exists|k: int| i <= k < leaves@.len() && leaves@[k].0 == target,
        decreases leaves.len() - i,
    {
        if leaves[i].0 == target {
            let src = &leaves[i].1;
            let mut copy: Vec<K> = Vec::new();
            let mut j: usize = 0;
            while j < src.len()
                invariant
                    0 <= j <= src.len(),
                    copy@ == src@.subrange(0, j as int),
                decreases src.len() - j,
            {
                copy.push(src[j]);
                j = j + 1;
            }
            proof {
                assert(copy@ =~= src@);
            }
            return copy;
        }
        i = i + 1;
    }
    proof {
        assert(false);
    }
    Vec::new()
}

pub open spec fn has_u64(s: Seq<u64>, v: u64) -> bool {
    exists|m: int| 0 <= m < s.len() && s[m] == v
}

pub open spec fn merkle_step_pair_spec(idx: u64, node: Seq<u8>, sib: Seq<u8>) -> Seq<u8> {
    if (idx & 1u64) == 0u64 {
        hash_pair_spec(node, sib)
    } else {
        hash_pair_spec(sib, node)
    }
}

pub open spec fn has_sibling_and_parent(
    entry: (u64, Digest),
    level: Seq<(u64, Digest)>,
    next: Seq<(u64, Digest)>,
) -> bool {
    exists|s_idx: int, p_idx: int|
        0 <= s_idx < level.len() &&
        0 <= p_idx < next.len() &&
        (#[trigger] level[s_idx]).0 == (entry.0 ^ 1u64) &&
        (#[trigger] next[p_idx]).0 == (entry.0 >> 1u64) &&
        next[p_idx].1.0@ == merkle_step_pair_spec(entry.0, entry.1.0@, level[s_idx].1.0@)
}

pub open spec fn level_step_wf(
    cur: Seq<(u64, Digest)>,
    level: Seq<(u64, Digest)>,
    next: Seq<(u64, Digest)>,
) -> bool {
    forall|k: int| 0 <= k < cur.len() ==> has_sibling_and_parent(#[trigger] cur[k], level, next)
}

pub open spec fn keys_unique(xs: Seq<(u64, Digest)>) -> bool {
    forall|a: int, b: int| 0 <= a < b < xs.len() ==> xs[a].0 != xs[b].0
}

pub open spec fn keys_strictly_ascending(xs: Seq<(u64, Digest)>) -> bool {
    forall|a: int, b: int| 0 <= a < b < xs.len() ==> xs[a].0 < xs[b].0
}

proof fn lemma_merkle_key_shr_pair(a: u64, b: u64)
    requires
        a < b,
        b != (a ^ 1u64),
    ensures
        (a >> 1u64) < (b >> 1u64),
{
    assert((a >> 1u64) < (b >> 1u64)) by (bit_vector)
        requires a < b, b != (a ^ 1u64);
}

proof fn lemma_merkle_key_even_odd(idx: u64)
    ensures
        (idx & 1u64) == 0u64 ==> ((idx ^ 1u64) == add(idx, 1u64) && ((idx ^ 1u64) >> 1u64) == (idx >> 1u64)),
        (idx & 1u64) == 1u64 ==> ((idx ^ 1u64) == sub(idx, 1u64) && ((idx ^ 1u64) >> 1u64) == (idx >> 1u64)),
        (idx & 1u64) == 0u64 || (idx & 1u64) == 1u64,
        ((idx ^ 1u64) ^ 1u64) == idx,
{
    assert(
        ((idx & 1u64) == 0u64 ==> ((idx ^ 1u64) == add(idx, 1u64) && ((idx ^ 1u64) >> 1u64) == (idx >> 1u64))) &&
        ((idx & 1u64) == 1u64 ==> ((idx ^ 1u64) == sub(idx, 1u64) && ((idx ^ 1u64) >> 1u64) == (idx >> 1u64))) &&
        ((idx & 1u64) == 0u64 || (idx & 1u64) == 1u64) &&
        (((idx ^ 1u64) ^ 1u64) == idx)
    ) by (bit_vector);
}

proof fn lemma_shr_step_u64(q: u64, lv: nat)
    requires
        lv < 63,
    ensures
        ((q >> (lv as u64)) >> 1u64) == (q >> ((lv + 1) as u64)),
{
    let lvu = lv as u64;
    let lv1 = (lv + 1) as u64;
    assert(((q >> lvu) >> 1u64) == (q >> lv1)) by (bit_vector)
        requires lvu < 63u64, lv1 == add(lvu, 1u64);
}

proof fn lemma_shr_bound_u64(q: u64, h: nat)
    requires
        h < 64,
        (q as nat) < pow2(h),
    ensures
        (q >> (h as u64)) == 0u64,
{
    lemma_pow2_u64_shift(h);
    let hu = h as u64;
    assert((q >> hu) == 0u64) by (bit_vector)
        requires hu < 64u64, q < (1u64 << hu);
}

impl<'a> Transcript<'a> {
    pub open spec fn wf(&self) -> bool {
        self.pos_front <= self.pos_back &&
        self.pos_back <= self.proof@.len() &&
        self.sponge.wf()
    }

    pub open spec fn remaining(&self) -> nat {
        (self.pos_back - self.pos_front) as nat
    }

    pub fn new(proof: &'a [u8], fiat_shamir_iv: Digest, public_input: Digest, checked: bool) -> (out: Self)
        ensures
            out.wf(),
            out.pos_front == 0,
            out.pos_back == proof.len(),
            out.checked == checked,
            out.sponge.ground is None,
    {
        Self {
            proof,
            pos_front: 0,
            pos_back: proof.len(),
            sponge: Sponge::new(fiat_shamir_iv, public_input),
            read: Read::empty(),
            checked,
        }
    }

    pub fn checked(&self) -> (out: bool)
        ensures
            out == self.checked,
    {
        self.checked
    }

    pub fn scalars_read(&self) -> (out: usize)
        ensures
            out == self.read.scalars.len(),
    {
        self.read.scalars.len()
    }

    pub fn sample(&mut self) -> (out: E)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).sponge.ground is None,
            final(self).checked == old(self).checked,
            final(self).pos_front == old(self).pos_front,
            final(self).pos_back == old(self).pos_back,
            final(self).proof == old(self).proof,
    {
        self.sponge.sample()
    }

    pub fn samples(&mut self, count: usize) -> (out: Vec<E>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).pos_front == old(self).pos_front,
            final(self).pos_back == old(self).pos_back,
            final(self).proof == old(self).proof,
            out.len() == count,
            count > 0 ==> final(self).sponge.ground is None,
    {
        let mut out: Vec<E> = Vec::new();
        let mut i: usize = 0;
        while i < count
            invariant
                0 <= i <= count,
                self.wf(),
                self.checked == old(self).checked,
                self.pos_front == old(self).pos_front,
                self.pos_back == old(self).pos_back,
                self.proof == old(self).proof,
                out.len() == i,
                i > 0 ==> self.sponge.ground is None,
            decreases count - i,
        {
            let v = self.sample();
            out.push(v);
            i = i + 1;
        }
        out
    }

    fn read_front_u64(&mut self) -> (res: Result<K, VerifierError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).proof == old(self).proof,
            final(self).sponge == old(self).sponge,
            final(self).pos_back == old(self).pos_back,
            res is Ok ==> (
                old(self).pos_front + 8 <= old(self).pos_back &&
                final(self).pos_front == old(self).pos_front + 8 &&
                res.unwrap().0 == u64_from_le_seq(old(self).proof@, old(self).pos_front as int)
            ),
            res is Err ==> (
                res == Err::<K, VerifierError>(VerifierError::ProofExhausted) &&
                old(self).pos_back - old(self).pos_front < 8
            ),
    {
        if self.pos_back - self.pos_front < 8 {
            return Err(VerifierError::ProofExhausted);
        }
        let w = read_u64_le(self.proof, self.pos_front);
        self.pos_front = self.pos_front + 8;
        Ok(K(w))
    }

    fn take_back_range(&mut self, n: usize) -> (res: Result<usize, VerifierError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).proof == old(self).proof,
            final(self).sponge == old(self).sponge,
            final(self).read == old(self).read,
            final(self).pos_front == old(self).pos_front,
            res is Ok ==> (
                n <= old(self).pos_back - old(self).pos_front &&
                final(self).pos_back == old(self).pos_back - n &&
                res.unwrap() == final(self).pos_back &&
                res.unwrap() + n <= old(self).proof@.len()
            ),
            res is Err ==> (
                res == Err::<usize, VerifierError>(VerifierError::ProofExhausted) &&
                old(self).pos_back - old(self).pos_front < n
            ),
    {
        if self.pos_back - self.pos_front < n {
            return Err(VerifierError::ProofExhausted);
        }
        let at = self.pos_back - n;
        self.pos_back = at;
        Ok(at)
    }

    fn next_raw(&mut self) -> (res: Result<E, VerifierError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).proof == old(self).proof,
            final(self).sponge == old(self).sponge,
            res is Ok ==> final(self).pos_front == old(self).pos_front + 16,
    {
        let c0 = self.read_front_u64()?;
        let c1 = self.read_front_u64()?;
        let value = E::new(c0.0, c1.0);
        self.read.scalars.push(value);
        Ok(value)
    }

    pub fn next_scalar(&mut self) -> (res: Result<E, VerifierError>)
        requires
            old(self).wf(),
            old(self).sponge.ground is None,
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).proof == old(self).proof,
            final(self).sponge.ground is None,
    {
        let value = self.next_raw()?;
        self.sponge.observe(value);
        Ok(value)
    }

    pub fn next_scalars(&mut self, count: usize) -> (res: Result<Vec<E>, VerifierError>)
        requires
            old(self).wf(),
            old(self).sponge.ground is None,
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).proof == old(self).proof,
            final(self).sponge.ground is None,
            res is Ok ==> res.unwrap().len() == count,
    {
        let mut out: Vec<E> = Vec::new();
        let mut i: usize = 0;
        while i < count
            invariant
                0 <= i <= count,
                self.wf(),
                self.checked == old(self).checked,
                self.proof == old(self).proof,
                self.sponge.ground is None,
                out.len() == i,
            decreases count - i,
        {
            let v = self.next_scalar()?;
            out.push(v);
            i = i + 1;
        }
        Ok(out)
    }

    /// Proof-of-work grinding check: when `bits > 0` and `self.checked`, returning `Ok(())`
    /// guarantees the Keccak-f third output lane has its low `bits` bits all zero!
    pub fn grind_check(&mut self, bits: u32) -> (res: Result<(), VerifierError>)
        requires
            old(self).wf(),
            old(self).sponge.ground is None,
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).proof == old(self).proof,
            bits == 0 ==> (res is Ok && final(self).sponge == old(self).sponge &&
                final(self).pos_front == old(self).pos_front && final(self).pos_back == old(self).pos_back),
            (bits > 0 && res is Ok && old(self).checked) ==> (
                final(self).sponge.ground is Some &&
                (final(self).sponge.state@[2] & (if bits < 64u32 { sub(1u64 << (bits as u64), 1u64) } else { u64::MAX })) == 0u64
            ),
    {
        if bits == 0 {
            return Ok(());
        }
        let nonce = self.next_raw()?;
        let pow = self.sponge.absorb_nonce(nonce);
        if self.checked {
            proof {
                if bits < 64 {
                    assert((1u64 << (bits as u64)) >= 1u64) by (bit_vector) requires (bits as u64) < 64u64;
                }
            }
            let mask: u64 = if bits < 64 { (1u64 << (bits as u64)) - 1u64 } else { u64::MAX };
            require((pow & mask) == 0u64, VerifierError::GrindingNonce)?;
        }
        Ok(())
    }
}

fn sort_dedup_queries(queries: &[u64], block_length: u64) -> (positions: Vec<u64>)
    requires
        queries.len() <= 1024,
        forall|i: int| 0 <= i < queries@.len() ==> queries@[i] < block_length,
    ensures
        positions.len() <= queries.len(),
        forall|k: int| 0 <= k < positions@.len() ==> positions@[k] < block_length,
        forall|p: int, q: int| 0 <= p < q < positions@.len() ==> positions@[p] < positions@[q],
        forall|k: int| 0 <= k < queries@.len() ==> has_u64(positions@, #[trigger] queries@[k]),
{
    let mut sorted: Vec<u64> = Vec::new();
    let mut qi: usize = 0;
    while qi < queries.len()
        invariant
            0 <= qi <= queries.len(),
            sorted.len() == qi,
            forall|k: int| 0 <= k < qi ==> sorted@[k] == queries@[k],
        decreases queries.len() - qi,
    {
        sorted.push(queries[qi]);
        qi = qi + 1;
    }
    proof {
        assert forall|k: int| 0 <= k < queries.len() implies has_u64(sorted@, #[trigger] queries@[k]) by {
            assert(0 <= k < sorted.len() && sorted@[k] == queries@[k]);
        };
    }
    let mut si: usize = 1;
    while si < sorted.len()
        invariant
            sorted.len() == queries.len(),
            queries.len() == 0 ==> si == 1,
            queries.len() > 0 ==> 1 <= si <= sorted.len(),
            forall|k: int| 0 <= k < sorted.len() ==> sorted@[k] < block_length,
            forall|p: int, q: int| 0 <= p < q < si ==> sorted@[p] <= sorted@[q],
            forall|k: int| 0 <= k < queries.len() ==> has_u64(sorted@, #[trigger] queries@[k]),
        decreases if si < sorted.len() { sorted.len() - si } else { 0 },
    {
        let key = sorted[si];
        let mut sj: usize = si;
        while sj > 0 && sorted[sj - 1] > key
            invariant
                0 <= sj <= si < sorted.len(),
                sorted.len() == queries.len(),
                sorted@[sj as int] == key,
                forall|k: int| 0 <= k < sorted.len() ==> sorted@[k] < block_length,
                forall|p: int, q: int| 0 <= p < q <= si && p != sj && q != sj ==> sorted@[p] <= sorted@[q],
                forall|q: int| sj < q <= si ==> key <= sorted@[q],
                forall|k: int| 0 <= k < queries.len() ==> has_u64(sorted@, #[trigger] queries@[k]),
            decreases sj,
        {
            let prev = sorted[sj - 1];
            let ghost old_s = sorted@;
            sorted.set(sj, prev);
            sorted.set(sj - 1, key);
            proof {
                assert forall|k: int| 0 <= k < queries.len() implies has_u64(sorted@, #[trigger] queries@[k]) by {
                    assert(has_u64(old_s, queries@[k]));
                    let m = choose|m: int| 0 <= m < old_s.len() && old_s[m] == queries@[k];
                    if m == (sj - 1) as int {
                        assert(0 <= (sj as int) && (sj as int) < sorted.len() && sorted@[sj as int] == queries@[k]);
                    } else if m == sj as int {
                        assert(0 <= ((sj - 1) as int) && ((sj - 1) as int) < sorted.len() && sorted@[(sj - 1) as int] == queries@[k]);
                    } else {
                        assert(0 <= m && m < sorted.len() && sorted@[m] == queries@[k]);
                    }
                };
            }
            sj = sj - 1;
        }
        si = si + 1;
    }
    let mut positions: Vec<u64> = Vec::new();
    let mut di: usize = 0;
    while di < sorted.len()
        invariant
            0 <= di <= sorted.len(),
            sorted.len() == queries.len(),
            positions.len() <= di,
            forall|k: int| 0 <= k < sorted.len() ==> sorted@[k] < block_length,
            forall|p: int, q: int| 0 <= p < q < sorted.len() ==> sorted@[p] <= sorted@[q],
            forall|k: int| 0 <= k < positions.len() ==> positions@[k] < block_length,
            forall|p: int, q: int| 0 <= p < q < positions.len() ==> positions@[p] < positions@[q],
            di > 0 ==> (positions.len() > 0 && positions@[positions.len() - 1] == sorted@[di - 1]),
            forall|k: int| 0 <= k < di ==> has_u64(positions@, #[trigger] sorted@[k]),
        decreases sorted.len() - di,
    {
        let v = sorted[di];
        let ghost old_pos = positions@;
        if positions.len() == 0 || positions[positions.len() - 1] != v {
            positions.push(v);
        }
        proof {
            assert forall|k: int| 0 <= k < di + 1 implies has_u64(positions@, #[trigger] sorted@[k]) by {
                if k < di as int {
                    assert(has_u64(old_pos, sorted@[k]));
                    let m = choose|m: int| 0 <= m < old_pos.len() && old_pos[m] == sorted@[k];
                    assert(0 <= m && m < positions.len() && positions@[m] == sorted@[k]);
                } else {
                    let last = (positions.len() - 1) as int;
                    assert(0 <= last && last < positions.len() && positions@[last] == sorted@[k]);
                }
            };
        }
        di = di + 1;
    }
    proof {
        assert forall|k: int| 0 <= k < queries.len() implies has_u64(positions@, #[trigger] queries@[k]) by {
            assert(has_u64(sorted@, queries@[k]));
            let s_idx = choose|m: int| 0 <= m < sorted.len() && sorted@[m] == queries@[k];
            assert(has_u64(positions@, sorted@[s_idx]));
            let p_idx = choose|m: int| 0 <= m < positions.len() && positions@[m] == sorted@[s_idx];
            assert(0 <= p_idx && p_idx < positions.len() && positions@[p_idx] == queries@[k]);
        };
    }
    positions
}

fn hash_leaves_to_nodes(
    leaves: &[(u64, Vec<K>)],
    positions: &[u64],
    leaf_words: usize,
) -> (nodes: Vec<(u64, Digest)>)
    requires
        leaves.len() == positions.len(),
        leaf_words <= usize::MAX / 8,
        forall|p: int, q: int| 0 <= p < q < positions@.len() ==> positions@[p] < positions@[q],
        forall|k: int| 0 <= k < leaves@.len() ==>
            (#[trigger] leaves@[k]).0 == positions@[k] && leaves@[k].1.len() == leaf_words,
    ensures
        nodes.len() == leaves.len(),
        keys_strictly_ascending(nodes@),
        forall|k: int| 0 <= k < leaves@.len() ==> (
            nodes@[k].0 == leaves@[k].0 &&
            nodes@[k].1.0@ == hash_leaf_spec(leaves@[k].1@)
        ),
{
    let mut nodes: Vec<(u64, Digest)> = Vec::new();
    let mut ni: usize = 0;
    while ni < leaves.len()
        invariant
            0 <= ni <= leaves.len(),
            leaves.len() == positions.len(),
            leaf_words <= usize::MAX / 8,
            nodes.len() == ni,
            forall|p: int, q: int| 0 <= p < q < positions@.len() ==> positions@[p] < positions@[q],
            forall|k: int| 0 <= k < leaves@.len() ==>
                (#[trigger] leaves@[k]).0 == positions@[k] && leaves@[k].1.len() == leaf_words,
            forall|k: int| 0 <= k < ni ==> (
                nodes@[k].0 == leaves@[k].0 &&
                nodes@[k].1.0@ == hash_leaf_spec(leaves@[k].1@)
            ),
        decreases leaves.len() - ni,
    {
        proof {
            assert(leaves@[ni as int].1.len() == leaf_words);
        }
        let h = hash_leaf(leaves[ni].1.as_slice());
        nodes.push((leaves[ni].0, h));
        ni = ni + 1;
    }
    nodes
}

pub open spec fn has_leaf_key(leaves: Seq<(u64, Vec<K>)>, key: u64) -> bool {
    exists|m: int| 0 <= m < leaves.len() && leaves[m].0 == key
}

pub open spec fn merkle_entry_ok(
    row: Seq<K>,
    path: MerklePath,
    q: u64,
    leaf_words: usize,
    zero_prefix: usize,
    checked: bool,
    root: Seq<u8>,
) -> bool {
    row == path.leaf@ &&
    path.leaf_index == q &&
    path.leaf.len() == leaf_words &&
    (forall|w: int| 0 <= w < zero_prefix ==> path.leaf@[w] == K::ZERO) &&
    (checked ==> merkle_path_root_spec(path) == root)
}

fn reconstruct_merkle_paths(
    queries: &[u64],
    leaves: &[(u64, Vec<K>)],
    levels: &[Vec<(u64, Digest)>],
    nodes: &[(u64, Digest)],
    Ghost(nodes_at_level): Ghost<Seq<Seq<(u64, Digest)>>>,
    height: usize,
    leaf_words: usize,
    zero_prefix: usize,
    checked: bool,
    root: Digest,
) -> (out: (Vec<MerklePath>, Vec<Vec<K>>))
    requires
        height < 64,
        zero_prefix <= leaf_words,
        levels.len() == height,
        nodes_at_level.len() == height + 1,
        nodes_at_level[height as int] == nodes@,
        nodes_at_level[0].len() == leaves.len(),
        checked ==> (forall|k: int| 0 <= k < nodes@.len() ==> nodes@[k].1.0@ == root.0@),
        forall|k: int| 0 <= k < queries@.len() ==> has_leaf_key(leaves@, #[trigger] queries@[k]),
        forall|k: int| 0 <= k < leaves@.len() ==> (
            nodes_at_level[0][k].0 == (#[trigger] leaves@[k]).0 &&
            nodes_at_level[0][k].1.0@ == hash_leaf_spec(leaves@[k].1@) &&
            leaves@[k].1.len() == leaf_words &&
            forall|w: int| 0 <= w < zero_prefix ==> leaves@[k].1@[w] == K::ZERO
        ),
        forall|l: int| 0 <= l < height ==>
            #[trigger] level_step_wf(nodes_at_level[l], levels@[l]@, nodes_at_level[l + 1]),
        forall|l: int| 0 <= l < height ==> keys_unique(#[trigger] levels@[l]@),
        forall|l: int| 0 <= l <= height ==> keys_strictly_ascending(#[trigger] nodes_at_level[l]),
    ensures
        out.0.len() == queries.len(),
        out.1.len() == queries.len(),
        forall|i: int| 0 <= i < queries@.len() ==>
            merkle_entry_ok(out.1@[i]@, out.0@[i], queries@[i], leaf_words, zero_prefix, checked, root.0@),
{
    let mut paths: Vec<MerklePath> = Vec::new();
    let mut rows: Vec<Vec<K>> = Vec::new();
    let mut out_i: usize = 0;
    while out_i < queries.len()
        invariant
            0 <= out_i <= queries.len(),
            height < 64,
            zero_prefix <= leaf_words,
            levels.len() == height,
            nodes_at_level.len() == height + 1,
            nodes_at_level[height as int] == nodes@,
            nodes_at_level[0].len() == leaves.len(),
            checked ==> (forall|k: int| 0 <= k < nodes@.len() ==> nodes@[k].1.0@ == root.0@),
            forall|k: int| 0 <= k < queries@.len() ==> has_leaf_key(leaves@, #[trigger] queries@[k]),
            forall|k: int| 0 <= k < leaves@.len() ==> (
                nodes_at_level[0][k].0 == (#[trigger] leaves@[k]).0 &&
                nodes_at_level[0][k].1.0@ == hash_leaf_spec(leaves@[k].1@) &&
                leaves@[k].1.len() == leaf_words &&
                forall|w: int| 0 <= w < zero_prefix ==> leaves@[k].1@[w] == K::ZERO
            ),
            forall|l: int| 0 <= l < height ==>
                #[trigger] level_step_wf(nodes_at_level[l], levels@[l]@, nodes_at_level[l + 1]),
            forall|l: int| 0 <= l < height ==> keys_unique(#[trigger] levels@[l]@),
            forall|l: int| 0 <= l <= height ==> keys_strictly_ascending(#[trigger] nodes_at_level[l]),
            paths.len() == out_i,
            rows.len() == out_i,
            forall|k: int| 0 <= k < out_i ==>
                merkle_entry_ok(rows@[k]@, paths@[k], #[trigger] queries@[k], leaf_words, zero_prefix, checked, root.0@),
        decreases queries.len() - out_i,
    {
        let q = queries[out_i];
        proof {
            assert(has_leaf_key(leaves@, queries@[out_i as int]));
        }
        let leaf_row = find_u64_leaf(leaves, q);
        let leaf_for_path = find_u64_leaf(leaves, q);
        proof {
            let m1 = choose|m: int| 0 <= m < leaves@.len() && leaves@[m].0 == q && leaf_row@ == leaves@[m].1@;
            let m2 = choose|m: int| 0 <= m < leaves@.len() && leaves@[m].0 == q && leaf_for_path@ == leaves@[m].1@;
            assert(keys_strictly_ascending(nodes_at_level[0]));
            assert(nodes_at_level[0][m1].0 == q && nodes_at_level[0][m2].0 == q);
            assert(m1 == m2);
            assert(leaf_row@ == leaf_for_path@);
            assert(leaf_for_path.len() == leaf_words);
            assert(forall|w: int| 0 <= w < zero_prefix ==> leaf_for_path@[w] == K::ZERO);
            assert((q >> 0u64) == q) by (bit_vector);
            assert(0 <= m1 < nodes_at_level[0].len() &&
                nodes_at_level[0][m1].0 == (q >> 0u64) &&
                nodes_at_level[0][m1].1.0@ == merkle_climb_spec(q, leaf_for_path@, Seq::<[u8; 32]>::empty(), 0));
        }
        let mut siblings: Vec<[u8; 32]> = Vec::new();
        let mut step: usize = 0;
        while step < height
            invariant
                0 <= step <= height < 64,
                siblings.len() == step,
                leaf_for_path@ == leaf_row@,
                zero_prefix <= leaf_words,
                leaf_for_path.len() == leaf_words,
                forall|w: int| 0 <= w < zero_prefix ==> leaf_for_path@[w] == K::ZERO,
                exists|n_idx: int|
                    0 <= n_idx < nodes_at_level[step as int].len() &&
                    nodes_at_level[step as int][n_idx].0 == (q >> (step as u64)) &&
                    nodes_at_level[step as int][n_idx].1.0@ ==
                        merkle_climb_spec(q, leaf_for_path@, siblings@, step as nat),
                levels.len() == height,
                nodes_at_level.len() == height + 1,
                forall|l: int| 0 <= l < height ==>
                    #[trigger] level_step_wf(nodes_at_level[l], levels@[l]@, nodes_at_level[l + 1]),
                forall|l: int| 0 <= l < height ==> keys_unique(#[trigger] levels@[l]@),
            decreases height - step,
        {
            let cur_key = q >> (step as u64);
            let sib_target = cur_key ^ 1u64;
            let ghost n_idx = choose|n_idx: int|
                0 <= n_idx < nodes_at_level[step as int].len() &&
                nodes_at_level[step as int][n_idx].0 == cur_key &&
                nodes_at_level[step as int][n_idx].1.0@ ==
                    merkle_climb_spec(q, leaf_for_path@, siblings@, step as nat);
            proof {
                assert(level_step_wf(nodes_at_level[step as int], levels@[step as int]@, nodes_at_level[step as int + 1]));
                assert(has_sibling_and_parent(nodes_at_level[step as int][n_idx], levels@[step as int]@, nodes_at_level[step as int + 1]));
            }
            let ghost old_sibs = siblings@;
            let sib_d = find_u64_digest(levels[step].as_slice(), sib_target);
            siblings.push(sib_d.0);
            proof {
                lemma_merkle_climb_step(
                    q,
                    leaf_for_path@,
                    old_sibs,
                    siblings@,
                    step as nat,
                    nodes_at_level[step as int],
                    levels@[step as int]@,
                    nodes_at_level[step as int + 1],
                    n_idx,
                    sib_d,
                );
            }
            step = step + 1;
        }
        let path = MerklePath {
            leaf_index: q,
            leaf: leaf_for_path,
            siblings,
        };
        let ghost old_paths = paths@;
        let ghost old_rows = rows@;
        proof {
            assert(path.leaf@ == leaf_row@);
            assert(path.leaf_index == queries@[out_i as int]);
            assert(path.leaf.len() == leaf_words);
            assert(forall|w: int| 0 <= w < zero_prefix ==> path.leaf@[w] == K::ZERO);
            if checked {
                let n_idx = choose|n_idx: int|
                    0 <= n_idx < nodes@.len() &&
                    nodes@[n_idx].0 == (q >> (height as u64)) &&
                    nodes@[n_idx].1.0@ == merkle_climb_spec(q, path.leaf@, path.siblings@, height as nat);
                assert(nodes@[n_idx].1.0@ == root.0@);
                assert(merkle_path_root_spec(path) == root.0@);
            }
        }
        paths.push(path);
        rows.push(leaf_row);
        proof {
            assert(merkle_entry_ok(rows@[out_i as int]@, paths@[out_i as int], queries@[out_i as int], leaf_words, zero_prefix, checked, root.0@));
            assert forall|k: int| 0 <= k < out_i + 1 implies
                merkle_entry_ok(rows@[k]@, paths@[k], #[trigger] queries@[k], leaf_words, zero_prefix, checked, root.0@)
            by {
                if k < out_i as int {
                    assert(merkle_entry_ok(old_rows[k]@, old_paths[k], queries@[k], leaf_words, zero_prefix, checked, root.0@));
                    assert(paths@[k] == old_paths[k] && rows@[k] == old_rows[k]);
                } else {
                    assert(k == out_i as int);
                }
            };
        }
        out_i = out_i + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < queries@.len() implies
            merkle_entry_ok(rows@[i]@, paths@[i], queries@[i], leaf_words, zero_prefix, checked, root.0@)
        by {
            assert(queries@[i] == queries@[i]);
        };
    }
    (paths, rows)
}

impl<'a> Transcript<'a> {
    /// Pruned batch Merkle multi-opening verifier:
    /// When `self.checked` and `queries.len() > 0` and `res is Ok(rows)`, EVERY query `i` has
    /// a reconstructed `MerklePath` recorded in `self.read.openings.last()[i]` whose
    /// independent bottom-up root `merkle_path_root_spec(path)` equals `root.0@` AND whose
    /// first `leaf_words - row_words` words are all `K::ZERO`!
    pub fn merkle(
        &mut self,
        root: Digest,
        block_length: u64,
        queries: &[u64],
        row_words: usize,
        leaf_words: usize,
    ) -> (res: Result<Vec<Vec<K>>, VerifierError>)
        requires
            old(self).wf(),
            row_words <= leaf_words,
            leaf_words <= usize::MAX / 8,
            queries.len() <= 1024,
            forall|i: int| 0 <= i < queries@.len() ==> queries@[i] < block_length,
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).proof == old(self).proof,
            final(self).sponge == old(self).sponge,
            res is Ok ==> (
                res.unwrap().len() == queries.len() &&
                final(self).read.openings.len() == old(self).read.openings.len() + 1 &&
                final(self).read.openings@.last().len() == queries.len() &&
                forall|i: int| 0 <= i < queries@.len() ==>
                    merkle_entry_ok(
                        res.unwrap()@[i]@,
                        final(self).read.openings@.last()@[i],
                        queries@[i],
                        leaf_words,
                        (leaf_words - row_words) as usize,
                        old(self).checked,
                        root.0@,
                    )
            ),
    {
        let height = log2_strict(block_length)?;
        let positions = sort_dedup_queries(queries, block_length);

        // Read each distinct leaf from the back cursor.
        let zero_prefix = leaf_words - row_words;
        let row_bytes = 8 * row_words;
        let mut leaves: Vec<(u64, Vec<K>)> = Vec::new();
        let mut li: usize = 0;
        while li < positions.len()
            invariant
                0 <= li <= positions.len(),
                self.wf(),
                self.checked == old(self).checked,
                self.proof == old(self).proof,
                self.sponge == old(self).sponge,
                self.read == old(self).read,
                leaves.len() == li,
                zero_prefix == leaf_words - row_words,
                row_words <= leaf_words,
                leaf_words <= usize::MAX / 8,
                row_bytes == 8 * row_words,
                forall|k: int| 0 <= k < li ==> (
                    (#[trigger] leaves@[k]).0 == positions@[k] &&
                    leaves@[k].1.len() == leaf_words &&
                    forall|w: int| 0 <= w < zero_prefix ==> leaves@[k].1@[w] == K::ZERO
                ),
            decreases positions.len() - li,
        {
            let pos = positions[li];
            let at = self.take_back_range(row_bytes)?;
            let mut leaf: Vec<K> = Vec::new();
            let mut zi: usize = 0;
            while zi < zero_prefix
                invariant
                    0 <= zi <= zero_prefix,
                    leaf.len() == zi,
                    forall|w: int| 0 <= w < zi ==> leaf@[w] == K::ZERO,
                decreases zero_prefix - zi,
            {
                leaf.push(K::ZERO);
                zi = zi + 1;
            }
            let mut wi: usize = 0;
            while wi < row_words
                invariant
                    0 <= wi <= row_words,
                    row_words <= leaf_words,
                    zero_prefix == leaf_words - row_words,
                    leaf_words <= usize::MAX / 8,
                    at + 8 * row_words <= self.proof.len(),
                    leaf.len() == zero_prefix + wi,
                    forall|w: int| 0 <= w < zero_prefix ==> leaf@[w] == K::ZERO,
                decreases row_words - wi,
            {
                let word = read_u64_le(self.proof, at + 8 * wi);
                leaf.push(K(word));
                wi = wi + 1;
            }
            leaves.push((pos, leaf));
            li = li + 1;
        }

        let mut nodes = hash_leaves_to_nodes(leaves.as_slice(), positions.as_slice(), leaf_words);
        let ghost initial_nodes = nodes@;

        // Climb `height` levels, recording each level's `(index, Digest)` table.
        let mut levels: Vec<Vec<(u64, Digest)>> = Vec::new();
        let ghost mut nodes_at_level: Seq<Seq<(u64, Digest)>> = seq![initial_nodes];
        let mut lv: usize = 0;
        while lv < height
            invariant
                0 <= lv <= height < 64,
                self.wf(),
                self.checked == old(self).checked,
                self.proof == old(self).proof,
                self.sponge == old(self).sponge,
                self.read == old(self).read,
                levels.len() == lv,
                nodes_at_level.len() == lv + 1,
                nodes_at_level[0] == initial_nodes,
                nodes_at_level[lv as int] == nodes@,
                forall|p: int, q: int| 0 <= p < q < nodes@.len() ==> nodes@[p].0 < nodes@[q].0,
                forall|l: int| 0 <= l < lv ==>
                    #[trigger] level_step_wf(nodes_at_level[l], levels@[l]@, nodes_at_level[l + 1]),
                forall|l: int| 0 <= l < lv ==> keys_unique(#[trigger] levels@[l]@),
                forall|l: int| 0 <= l <= lv ==> keys_strictly_ascending(#[trigger] nodes_at_level[l]),
            decreases height - lv,
        {
            let mut level: Vec<(u64, Digest)> = Vec::new();
            let mut next_nodes: Vec<(u64, Digest)> = Vec::new();
            let mut idx: usize = 0;
            while idx < nodes.len()
                invariant
                    0 <= idx <= nodes.len(),
                    self.wf(),
                    self.checked == old(self).checked,
                    self.proof == old(self).proof,
                    self.sponge == old(self).sponge,
                    self.read == old(self).read,
                    forall|p: int, q: int| 0 <= p < q < nodes@.len() ==> nodes@[p].0 < nodes@[q].0,
                    forall|a: int, b: int| 0 <= a < b < level@.len() ==> level@[a].0 < level@[b].0,
                    forall|a: int, b: int| 0 <= a < b < next_nodes@.len() ==> next_nodes@[a].0 < next_nodes@[b].0,
                    idx < nodes.len() && level@.len() > 0 ==> level@[level@.len() - 1].0 < (nodes@[idx as int].0 & !1u64),
                    idx < nodes.len() && next_nodes@.len() > 0 ==> next_nodes@[next_nodes@.len() - 1].0 < (nodes@[idx as int].0 >> 1u64),
                    forall|k: int| 0 <= k < idx ==> has_sibling_and_parent(#[trigger] nodes@[k], level@, next_nodes@),
                decreases nodes.len() - idx,
            {
                let (key, node) = nodes[idx];
                let sib_key = key ^ 1u64;
                let has_pair = idx + 1 < nodes.len() && nodes[idx + 1].0 == sib_key;
                let sibling: Digest = if has_pair {
                    nodes[idx + 1].1
                } else {
                    let at = self.take_back_range(32)?;
                    let mut buf: [u8; 32] = [0u8; 32];
                    let mut bi: usize = 0;
                    while bi < 32
                        invariant
                            0 <= bi <= 32,
                            at + 32 <= self.proof.len(),
                        decreases 32 - bi,
                    {
                        buf[bi] = self.proof[at + bi];
                        bi = bi + 1;
                    }
                    Digest(buf)
                };
                let (left_key, left_d, right_key, right_d) = if (key & 1u64) == 0u64 {
                    (key, node, sib_key, sibling)
                } else {
                    (sib_key, sibling, key, node)
                };
                let parent_key = left_key >> 1u64;
                let parent_d = hash_pair(&left_d.0, &right_d.0);
                let ghost old_level = level@;
                let ghost old_next = next_nodes@;
                let ghost old_level_len = level.len();
                let ghost old_next_len = next_nodes.len();
                level.push((left_key, left_d));
                level.push((right_key, right_d));
                next_nodes.push((parent_key, parent_d));
                let next_idx: usize = if has_pair { idx + 2 } else { idx + 1 };
                proof {
                    lemma_merkle_key_even_odd(key);
                    assert(left_key == (key & !1u64) && right_key == add(left_key, 1u64) &&
                        left_key < right_key &&
                        (right_key & 1u64) == 1u64 && right_key == (key | 1u64)) by (bit_vector)
                        requires
                            sib_key == (key ^ 1u64),
                            left_key == (if (key & 1u64) == 0u64 { key } else { sib_key }),
                            right_key == (if (key & 1u64) == 0u64 { sib_key } else { key });
                    assert(forall|a: int, b: int| 0 <= a < b < level@.len() ==> level@[a].0 < level@[b].0) by {
                        assert forall|a: int, b: int| 0 <= a < b < level@.len() implies level@[a].0 < level@[b].0 by {
                            if b < old_level_len as int {
                                assert(level@[a] == old_level[a] && level@[b] == old_level[b]);
                            } else if a < old_level_len as int {
                                assert(level@[a] == old_level[a]);
                                assert(old_level[a].0 <= old_level[old_level_len as int - 1].0);
                                assert(old_level[old_level_len as int - 1].0 < left_key);
                            } else {
                                assert(a == old_level_len as int && b == old_level_len as int + 1);
                            }
                        };
                    };
                    assert(parent_key == (key >> 1u64)) by (bit_vector)
                        requires left_key == (key & !1u64), parent_key == (left_key >> 1u64);
                    if next_idx < nodes.len() {
                        let nk = nodes@[next_idx as int].0;
                        if has_pair {
                            assert(sib_key < nk);
                            assert(key < sib_key);
                            assert((key & 1u64) == 0u64) by (bit_vector) requires key < sib_key, sib_key == (key ^ 1u64);
                            assert(right_key == sib_key);
                            assert(right_key < (nk & !1u64) && parent_key < (nk >> 1u64)) by (bit_vector)
                                requires right_key < nk, (right_key & 1u64) == 1u64, parent_key == (right_key >> 1u64);
                        } else {
                            assert(key < nk && nk != sib_key);
                            lemma_merkle_key_shr_pair(key, nk);
                            assert(right_key < (nk & !1u64)) by (bit_vector)
                                requires (key >> 1u64) < (nk >> 1u64), right_key == (key | 1u64);
                        }
                    }
                    assert forall|k: int| 0 <= k < next_idx implies
                        has_sibling_and_parent(#[trigger] nodes@[k], level@, next_nodes@)
                    by {
                        if k < idx as int {
                            assert(has_sibling_and_parent(nodes@[k], old_level, old_next));
                            let (s_idx, p_idx) = choose|s_idx: int, p_idx: int|
                                0 <= s_idx < old_level.len() &&
                                0 <= p_idx < old_next.len() &&
                                (#[trigger] old_level[s_idx]).0 == (nodes@[k].0 ^ 1u64) &&
                                (#[trigger] old_next[p_idx]).0 == (nodes@[k].0 >> 1u64) &&
                                old_next[p_idx].1.0@ == merkle_step_pair_spec(
                                    nodes@[k].0,
                                    nodes@[k].1.0@,
                                    old_level[s_idx].1.0@,
                                );
                            assert(level@[s_idx] == old_level[s_idx] && next_nodes@[p_idx] == old_next[p_idx]);
                        } else if k == idx as int {
                            let s_idx: int = if (key & 1u64) == 0u64 { old_level_len as int + 1 } else { old_level_len as int };
                            let p_idx: int = old_next_len as int;
                            assert(level@[s_idx].0 == (key ^ 1u64));
                            assert(next_nodes@[p_idx].0 == (key >> 1u64));
                            assert(next_nodes@[p_idx].1.0@ == merkle_step_pair_spec(key, node.0@, level@[s_idx].1.0@));
                        } else {
                            assert(has_pair && k == idx as int + 1);
                            assert(nodes@[k].0 == sib_key && nodes@[k].1 == sibling);
                            assert((key & 1u64) == 0u64 && (sib_key & 1u64) == 1u64) by (bit_vector)
                                requires key < sib_key, sib_key == (key ^ 1u64);
                            let s_idx: int = old_level_len as int;
                            let p_idx: int = old_next_len as int;
                            assert(level@[s_idx].0 == (sib_key ^ 1u64));
                            assert(next_nodes@[p_idx].0 == (sib_key >> 1u64));
                            assert(next_nodes@[p_idx].1.0@ == merkle_step_pair_spec(sib_key, sibling.0@, level@[s_idx].1.0@));
                        }
                    };
                }
                idx = next_idx;
            }
            levels.push(level);
            nodes = next_nodes;
            proof {
                nodes_at_level = nodes_at_level.push(nodes@);
            }
            lv = lv + 1;
        }

        // Check root when `self.checked`.
        if self.checked {
            let mut ri: usize = 0;
            while ri < nodes.len()
                invariant
                    0 <= ri <= nodes.len(),
                    self.wf(),
                    self.checked == old(self).checked,
                    self.proof == old(self).proof,
                    self.sponge == old(self).sponge,
                    self.read == old(self).read,
                    forall|k: int| 0 <= k < ri ==> nodes@[k].1.0@ == root.0@,
                decreases nodes.len() - ri,
            {
                require(nodes[ri].1.eq_digest(&root), VerifierError::MerkleRootMismatch)?;
                ri = ri + 1;
            }
        }

        proof {
            assert forall|k: int| 0 <= k < queries@.len() implies
                has_leaf_key(leaves@, #[trigger] queries@[k])
            by {
                assert(has_u64(positions@, queries@[k]));
                let m = choose|m: int| 0 <= m < positions@.len() && positions@[m] == queries@[k];
                assert(leaves@[m].0 == positions@[m]);
            };
        }

        let (paths, rows) = reconstruct_merkle_paths(
            queries,
            leaves.as_slice(),
            levels.as_slice(),
            nodes.as_slice(),
            Ghost(nodes_at_level),
            height,
            leaf_words,
            zero_prefix,
            self.checked,
            root,
        );
        let ghost paths_s = paths@;
        let ghost rows_s = rows@;
        self.read.openings.push(paths);
        proof {
            assert(self.read.openings@.last()@ == paths_s);
            assert forall|i: int| 0 <= i < queries@.len() implies (
                rows_s[i]@ == self.read.openings@.last()@[i].leaf@ &&
                self.read.openings@.last()@[i].leaf_index == queries@[i] &&
                self.read.openings@.last()@[i].leaf.len() == leaf_words &&
                (forall|w: int| 0 <= w < (leaf_words - row_words) as int ==>
                    self.read.openings@.last()@[i].leaf@[w] == K::ZERO) &&
                (old(self).checked ==>
                    merkle_path_root_spec(self.read.openings@.last()@[i]) == root.0@)
            ) by {
                assert(merkle_entry_ok(rows_s[i]@, paths_s[i], queries@[i], leaf_words, zero_prefix, old(self).checked, root.0@));
            };
        }
        Ok(rows)
    }
}

impl<'a> Transcript<'a> {

    /// Reconstructs sumcheck round polynomial `q(X)` and verifies the round's grinding PoW:
    /// - `eq_factor is None` ==> `q(0) + q(1) == claim`
    /// - `eq_factor is Some(r)` ==> `(1 + r) q(0) + r q(1) == claim`
    pub fn sumcheck_round_poly(
        &mut self,
        count: usize,
        claim: E,
        eq_factor: Option<E>,
    ) -> (res: Result<Vec<E>, VerifierError>)
        requires
            old(self).wf(),
            old(self).sponge.ground is None,
            eq_factor is None ==> count >= 2,
            eq_factor is Some ==> count >= 1,
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).proof == old(self).proof,
            res is Ok ==> (
                res.unwrap().len() == count &&
                match eq_factor {
                    None => e_add_spec(
                        poly_eval_spec(res.unwrap()@, e_zero()),
                        poly_eval_spec(res.unwrap()@, e_one()),
                    ) == claim,
                    Some(r) => e_add_spec(
                        e_mul_spec(e_add_spec(e_one(), r), poly_eval_spec(res.unwrap()@, e_zero())),
                        e_mul_spec(r, poly_eval_spec(res.unwrap()@, e_one())),
                    ) == claim,
                }
            ),
    {
        let poly: Vec<E> = match eq_factor {
            None => {
                let constant = self.next_scalar()?;
                let tail = self.next_scalars(count - 2)?;
                let mut tail_sum = E::ZERO;
                let mut i: usize = 0;
                while i < tail.len()
                    invariant
                        0 <= i <= tail.len(),
                        tail_sum == e_sum_spec(tail@.subrange(0, i as int)),
                    decreases tail.len() - i,
                {
                    tail_sum = tail_sum.add_e(tail[i]);
                    proof {
                        assert(tail@.subrange(0, (i + 1) as int).drop_last() =~= tail@.subrange(0, i as int));
                    }
                    i = i + 1;
                }
                let mut p: Vec<E> = Vec::new();
                p.push(constant);
                p.push(claim.add_e(tail_sum));
                let mut j: usize = 0;
                while j < tail.len()
                    invariant
                        0 <= j <= tail.len(),
                        p@ == seq![constant, e_add_spec(claim, tail_sum)] + tail@.subrange(0, j as int),
                    decreases tail.len() - j,
                {
                    p.push(tail[j]);
                    j = j + 1;
                }
                proof {
                    assert(tail@.subrange(0, tail.len() as int) =~= tail@);
                    assert(p@ =~= seq![constant, e_add_spec(claim, e_sum_spec(tail@))] + tail@);
                    lemma_sumcheck_poly_none_sound(constant, claim, tail@);
                }
                p
            }
            Some(r) => {
                let tail = self.next_scalars(count - 1)?;
                let mut tail_sum = E::ZERO;
                let mut i: usize = 0;
                while i < tail.len()
                    invariant
                        0 <= i <= tail.len(),
                        tail_sum == e_sum_spec(tail@.subrange(0, i as int)),
                    decreases tail.len() - i,
                {
                    tail_sum = tail_sum.add_e(tail[i]);
                    proof {
                        assert(tail@.subrange(0, (i + 1) as int).drop_last() =~= tail@.subrange(0, i as int));
                    }
                    i = i + 1;
                }
                let mut p: Vec<E> = Vec::new();
                p.push(claim.add_e(r.mul_e(tail_sum)));
                let mut j: usize = 0;
                while j < tail.len()
                    invariant
                        0 <= j <= tail.len(),
                        p@ == seq![e_add_spec(claim, e_mul_spec(r, tail_sum))] + tail@.subrange(0, j as int),
                    decreases tail.len() - j,
                {
                    p.push(tail[j]);
                    j = j + 1;
                }
                proof {
                    assert(tail@.subrange(0, tail.len() as int) =~= tail@);
                    assert(p@ =~= seq![e_add_spec(claim, e_mul_spec(r, e_sum_spec(tail@)))] + tail@);
                    lemma_sumcheck_poly_some_sound(claim, r, tail@);
                }
                p
            }
        };
        let extra: usize = match eq_factor {
            Some(_) => 1,
            None => 0,
        };
        let deg: u128 = (count - 1) as u128 + extra as u128;
        self.grind_check(grinding_bits(deg))?;
        Ok(poly)
    }

    /// Cursors must meet exactly: fails with `ProofNotConsumed` if any unread byte remains.
    pub fn finish(self) -> (res: Result<Read, VerifierError>)
        requires
            self.wf(),
        ensures
            res is Ok <==> self.pos_front == self.pos_back,
            res is Err ==> res == Err::<Read, VerifierError>(VerifierError::ProofNotConsumed),
    {
        require(self.pos_front == self.pos_back, VerifierError::ProofNotConsumed)?;
        Ok(self.read)
    }
}

proof fn lemma_merkle_climb_prefix_indep(
    leaf_index: u64,
    leaf: Seq<K>,
    s1: Seq<[u8; 32]>,
    s2: Seq<[u8; 32]>,
    level: nat,
)
    requires
        level <= s1.len(),
        level <= s2.len(),
        forall|i: int| 0 <= i < level ==> s1[i] == s2[i],
    ensures
        merkle_climb_spec(leaf_index, leaf, s1, level) == merkle_climb_spec(leaf_index, leaf, s2, level),
    decreases level,
{
    if level > 0 {
        lemma_merkle_climb_prefix_indep(leaf_index, leaf, s1, s2, (level - 1) as nat);
    }
}

proof fn lemma_merkle_climb_step(
    q: u64,
    leaf: Seq<K>,
    old_sibs: Seq<[u8; 32]>,
    new_sibs: Seq<[u8; 32]>,
    step: nat,
    cur_nodes: Seq<(u64, Digest)>,
    level: Seq<(u64, Digest)>,
    next_nodes: Seq<(u64, Digest)>,
    n_idx: int,
    sib_d: Digest,
)
    requires
        step < 63,
        old_sibs.len() == step,
        new_sibs == old_sibs.push(sib_d.0),
        0 <= n_idx < cur_nodes.len(),
        cur_nodes[n_idx].0 == (q >> (step as u64)),
        cur_nodes[n_idx].1.0@ == merkle_climb_spec(q, leaf, old_sibs, step),
        has_sibling_and_parent(cur_nodes[n_idx], level, next_nodes),
        keys_unique(level),
        exists|s: int| 0 <= s < level.len() && level[s].0 == ((q >> (step as u64)) ^ 1u64) && sib_d == level[s].1,
    ensures
        exists|p_idx: int|
            0 <= p_idx < next_nodes.len() &&
            next_nodes[p_idx].0 == (q >> ((step + 1) as u64)) &&
            next_nodes[p_idx].1.0@ == merkle_climb_spec(q, leaf, new_sibs, step + 1),
{
    lemma_merkle_climb_prefix_indep(q, leaf, old_sibs, new_sibs, step);
    lemma_shr_step_u64(q, step);
    let sib_target = (q >> (step as u64)) ^ 1u64;
    let s_found = choose|s: int| 0 <= s < level.len() && level[s].0 == sib_target && sib_d == level[s].1;
    let (s_idx, p_idx) = choose|s_idx: int, p_idx: int|
        0 <= s_idx < level.len() &&
        0 <= p_idx < next_nodes.len() &&
        (#[trigger] level[s_idx]).0 == (cur_nodes[n_idx].0 ^ 1u64) &&
        (#[trigger] next_nodes[p_idx]).0 == (cur_nodes[n_idx].0 >> 1u64) &&
        next_nodes[p_idx].1.0@ == merkle_step_pair_spec(
            cur_nodes[n_idx].0,
            cur_nodes[n_idx].1.0@,
            level[s_idx].1.0@,
        );
    assert(s_found == s_idx);
    assert(next_nodes[p_idx].0 == (q >> ((step + 1) as u64)));
    assert(next_nodes[p_idx].1.0@ == merkle_climb_spec(q, leaf, new_sibs, step + 1));
}

/// Verified multi-round sumcheck verifier.
pub fn sumcheck(
    transcript: &mut Transcript,
    initial_claim: E,
    count: usize,
    equalities: &[Option<E>],
) -> (res: Result<(Vec<E>, E), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        count >= 2,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().0.len() == equalities.len()
        ),
{
    let mut claim = initial_claim;
    let mut point: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < equalities.len()
        invariant
            0 <= i <= equalities.len(),
            count >= 2,
            transcript.wf(),
            transcript.checked == old(transcript).checked,
            transcript.proof == old(transcript).proof,
            transcript.sponge.ground is None,
            point.len() == i,
        decreases equalities.len() - i,
    {
        let eq_opt = equalities[i];
        let message = transcript.sumcheck_round_poly(count, claim, eq_opt)?;
        let challenge = transcript.sample();
        point.push(challenge);
        claim = poly_eval(message.as_slice(), challenge);
        i = i + 1;
    }
    Ok((point, claim))
}

} // verus!
