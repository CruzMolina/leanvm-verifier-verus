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
    e_sum_spec, lemma_e_sum_concat, lemma_poly_eval_eq_power_sum, lemma_pow2_64, lemma_pow2_mono,
    lemma_pow2_pos, lemma_pow2_u64_shift, log2_strict, poly_eval, poly_eval_spec,
};
use crate::protocol_spec::{
    SPEC_DS_OBSERVE, SPEC_DS_POW_NONCE, SpecSponge, SpecState, lemma_spec_log2_ceil_unique,
    lemma_spec_log2_strict_none, lemma_spec_log2_strict_some, lemma_spec_lookup_leaf_unique,
    lemma_spec_merkle_open_root_mismatch, lemma_spec_sort_dedup_unique, lemma_u64_from_le_subrange, spec_beside, spec_bytes_to_k_words,
    spec_climb_levels, spec_duplex_input, spec_grind, spec_grinding_bits, spec_has_u64,
    spec_hash_leaves, spec_log2_strict, spec_lookup_leaf, spec_merkle_open, spec_pair_up, spec_pow_ok, spec_read_leaves_back,
    spec_read_scalar, spec_read_scalars, spec_sample, spec_samples, spec_seed_input,
    spec_sort_dedup_u64, spec_sponge_absorb, spec_sponge_absorb_nonce, spec_sponge_duplex,
    spec_sponge_init, spec_sponge_squeeze, spec_strictly_ascending_u64, spec_sumcheck,
    spec_sumcheck_round_poly, spec_take_bytes_back, spec_take_row_back, spec_take_scalar,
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

    pub open spec fn spec_view(&self) -> SpecSponge {
        SpecSponge {
            state: self.state@,
            pending: self.pending@.subrange(0, self.n_pending as int),
            ground: self.ground,
        }
    }

    /// One permutation of the IV and the public input, from the zero state.
    pub fn new(fiat_shamir_iv: Digest, public_input: Digest) -> (out: Self)
        ensures
            out.wf(),
            out.state@ == keccak_f_spec(sponge_init_lanes_spec(fiat_shamir_iv, public_input)),
            out.n_pending == 0,
            out.ground is None,
            out.spec_view() == spec_sponge_init(fiat_shamir_iv.0@, public_input.0@),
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
            assert(state@ =~= spec_seed_input(fiat_shamir_iv.0@, public_input.0@));
        }
        keccak_f(&mut state);
        let out = Self {
            state,
            pending: [(E::ZERO, 0u64); RATE_SCALARS],
            n_pending: 0,
            ground: None,
        };
        proof {
            reveal(spec_sponge_init);
            assert(out.pending@.subrange(0, 0) =~= Seq::<(E, u64)>::empty());
            assert(out.spec_view() == spec_sponge_init(fiat_shamir_iv.0@, public_input.0@));
        }
        out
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
            final(self).spec_view() == spec_sponge_duplex(old(self).spec_view()),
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
            assert(input@ =~= spec_duplex_input(self.spec_view()));
        }
        keccak_f(&mut input);
        self.state = input;
        self.n_pending = 0;
        proof {
            reveal(spec_sponge_duplex);
            assert(self.pending@.subrange(0, 0) =~= Seq::<(E, u64)>::empty());
            assert(self.spec_view() == spec_sponge_duplex(old(self).spec_view()));
        }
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
            final(self).spec_view() == spec_sponge_absorb(old(self).spec_view(), value, tag),
    {
        if self.n_pending == RATE_SCALARS {
            self.duplex();
        }
        let ghost pre_view = self.spec_view();
        self.pending[self.n_pending] = (value, tag);
        self.n_pending = self.n_pending + 1;
        proof {
            reveal(spec_sponge_absorb);
            assert(self.pending@.subrange(0, self.n_pending as int) =~= pre_view.pending.push((value, tag)));
            assert(self.spec_view() == spec_sponge_absorb(old(self).spec_view(), value, tag));
        }
    }

    pub fn observe(&mut self, value: E)
        requires
            old(self).wf(),
            old(self).ground is None,
        ensures
            final(self).wf(),
            final(self).ground is None,
            final(self).spec_view() == spec_sponge_absorb(old(self).spec_view(), value, SPEC_DS_OBSERVE),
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
            (out, final(self).spec_view()) == spec_sponge_squeeze(old(self).spec_view()),
    {
        proof { reveal(spec_sponge_squeeze); }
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
            (pow, final(self).spec_view()) == spec_sponge_absorb_nonce(old(self).spec_view(), nonce),
    {
        proof { reveal(sponge_absorb_nonce_state_spec); }
        self.absorb(nonce, DS_POW_NONCE);
        self.duplex();
        self.ground = Some(E::new(self.state[0], self.state[1]));
        let pow = self.state[2];
        proof {
            reveal(spec_sponge_absorb_nonce);
            assert(self.pending@.subrange(0, 0) =~= Seq::<(E, u64)>::empty());
            assert((pow, self.spec_view()) == spec_sponge_absorb_nonce(old(self).spec_view(), nonce));
        }
        pow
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
/// Formally verified to satisfy `(numerator as nat) <= pow2(out as nat + 128 - SECURITY_BITS)`
/// AND `out as nat == spec_grinding_bits(numerator as nat)` for ALL `u128`!
pub fn grinding_bits(numerator: u128) -> (out: u32)
    ensures
        numerator <= 1u128 ==> out == 0u32,
        out <= SECURITY_BITS,
        (numerator as nat) <= pow2((out as nat) + (128u32 - SECURITY_BITS) as nat),
        out as nat == spec_grinding_bits(numerator as nat),
{
    if numerator <= 1 {
        proof {
            assert(pow2(0) == 1);
            assert(pow2(1) == 2);
            assert(pow2(2) == 4);
            assert(pow2(3) == 8);
            lemma_spec_log2_ceil_unique(numerator as nat, 0);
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
            log > 0 ==> (m as nat) >= pow2((log - 1) as nat),
            cur == 0u128 ==> (m as nat) < pow2(log as nat),
        decreases 128 - log,
    {
        proof {
            let lu = log as u128;
            lemma_pow2_u128_shift(log as nat);
            assert((m >> lu) >= 1u128 ==> m >= (1u128 << lu)) by (bit_vector)
                requires lu < 128u128;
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
    proof {
        lemma_spec_log2_ceil_unique(numerator as nat, log as nat);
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

proof fn lemma_pow_mask_lt64(b: nat, pow: u64)
    requires
        b < 64,
    ensures
        ((pow & sub(1u64 << (b as u64), 1u64)) == 0u64) <==> ((pow as nat) % pow2(b) == 0),
    decreases b,
{
    if b == 0 {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
        assert(sub(1u64, 1u64) == 0u64) by (bit_vector);
        assert((pow & 0u64) == 0u64) by (bit_vector);
        assert(pow2(0) == 1);
    } else {
        let b1 = (b - 1) as nat;
        let p_half: u64 = pow >> 1u64;
        lemma_pow_mask_lt64(b1, p_half);
        let bu = b as u64;
        let b1u = b1 as u64;
        assert(
            ((pow & sub(1u64 << bu, 1u64)) == 0u64) <==>
            ((pow & 1u64) == 0u64 && ((pow >> 1u64) & sub(1u64 << b1u, 1u64)) == 0u64)
        ) by (bit_vector)
            requires b1u < 63u64, bu == add(b1u, 1u64);
        assert(((pow & 1u64) == 0u64) <==> (pow % 2u64 == 0u64)) by (bit_vector);
        assert((pow >> 1u64) == (pow / 2u64)) by (bit_vector);
        lemma_pow2_pos(b1);
        let d = pow2(b1);
        let pn = pow as nat;
        assert(pow2(b) == 2 * d);
        if pn % (2 * d) == 0 {
            let q = pn / (2 * d);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(pn as int, (2 * d) as int);
            assert(pn == (2 * d) * q) by (nonlinear_arith)
                requires pn == (2 * d) * q + pn % (2 * d), pn % (2 * d) == 0;
            assert(pn == (d * q) * 2) by (nonlinear_arith)
                requires pn == (2 * d) * q;
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic((d * q) as int, 2);
            vstd::arithmetic::div_mod::lemma_div_by_multiple((d * q) as int, 2);
            assert(pn / 2 == q * d) by (nonlinear_arith)
                requires pn / 2 == d * q;
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q as int, d as int);
        }
        if pn % 2 == 0 && (pn / 2) % d == 0 {
            let h = pn / 2;
            let q = h / d;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(pn as int, 2);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(h as int, d as int);
            assert(pn == q * (2 * d)) by (nonlinear_arith)
                requires pn == 2 * h + pn % 2, pn % 2 == 0, h == d * q + h % d, h % d == 0;
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q as int, (2 * d) as int);
        }
    }
}

proof fn lemma_pow_mask_eq_spec_pow_ok(bits: u32, pow: u64)
    ensures
        ({
            let mask: u64 = if bits < 64u32 { sub(1u64 << (bits as u64), 1u64) } else { u64::MAX };
            ((pow & mask) == 0u64) <==> spec_pow_ok(bits as nat, pow)
        }),
{
    if bits < 64u32 {
        lemma_pow_mask_lt64(bits as nat, pow);
    } else {
        assert((pow & u64::MAX) == pow) by (bit_vector);
        lemma_pow2_64();
        lemma_pow2_mono(64, bits as nat);
        assert((pow as nat) < pow2(bits as nat));
        if pow == 0u64 {
            assert((0nat % pow2(bits as nat)) == 0);
        } else {
            vstd::arithmetic::div_mod::lemma_small_mod(pow as nat, pow2(bits as nat));
            assert((pow as nat) % pow2(bits as nat) == (pow as nat));
        }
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

    pub open spec fn spec_state(&self) -> SpecState {
        SpecState {
            sponge: self.sponge.spec_view(),
            proof: self.proof@.subrange(self.pos_front as int, self.pos_back as int),
        }
    }

    pub fn new(proof: &'a [u8], fiat_shamir_iv: Digest, public_input: Digest, checked: bool) -> (out: Self)
        ensures
            out.wf(),
            out.pos_front == 0,
            out.pos_back == proof.len(),
            out.checked == checked,
            out.sponge.ground is None,
            out.spec_state() == (SpecState {
                sponge: spec_sponge_init(fiat_shamir_iv.0@, public_input.0@),
                proof: proof@,
            }),
    {
        let out = Self {
            proof,
            pos_front: 0,
            pos_back: proof.len(),
            sponge: Sponge::new(fiat_shamir_iv, public_input),
            read: Read::empty(),
            checked,
        };
        proof {
            assert(proof@.subrange(0, proof.len() as int) =~= proof@);
        }
        out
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
            (out, final(self).spec_state()) == spec_sample(old(self).spec_state()),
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
            (out@, final(self).spec_state()) == spec_samples(old(self).spec_state(), count as nat),
    {
        let mut out: Vec<E> = Vec::new();
        let mut i: usize = 0;
        proof {
            let (xs, _st) = spec_samples(self.spec_state(), count as nat);
            assert(Seq::<E>::empty() + xs =~= xs);
        }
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
                ({
                    let (tail, st_end) = spec_samples(self.spec_state(), (count - i) as nat);
                    spec_samples(old(self).spec_state(), count as nat) == (out@ + tail, st_end)
                }),
            decreases count - i,
        {
            let ghost st_before = self.spec_state();
            let ghost out_before = out@;
            let v = self.sample();
            out.push(v);
            proof {
                let (tail1, st_end) = spec_samples(self.spec_state(), (count - i - 1) as nat);
                assert(spec_samples(st_before, (count - i) as nat) == (seq![v] + tail1, st_end));
                assert((out_before.push(v)) + tail1 =~= out_before + (seq![v] + tail1));
            }
            i = i + 1;
        }
        proof {
            assert(out@ + Seq::<E>::empty() =~= out@);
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
            res is Ok <==> spec_take_bytes_back(n as nat, old(self).spec_state().proof) is Some,
            res is Ok ==> (
                n <= old(self).pos_back - old(self).pos_front &&
                final(self).pos_back == old(self).pos_back - n &&
                res.unwrap() == final(self).pos_back &&
                res.unwrap() + n <= old(self).proof@.len() &&
                spec_take_bytes_back(n as nat, old(self).spec_state().proof) ==
                    Some((old(self).proof@.subrange(res.unwrap() as int, (res.unwrap() + n) as int), final(self).spec_state().proof))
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
        proof {
            let p_old = old(self).spec_state().proof;
            let split = (p_old.len() - n) as int;
            assert(p_old.subrange(split, p_old.len() as int) =~=
                old(self).proof@.subrange(at as int, (at + n) as int));
            assert(p_old.subrange(0, split) =~= self.spec_state().proof);
        }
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
            res is Ok <==> spec_take_scalar(old(self).spec_state().proof) is Some,
            res is Ok ==> (
                final(self).pos_front == old(self).pos_front + 16 &&
                final(self).pos_back == old(self).pos_back &&
                spec_take_scalar(old(self).spec_state().proof) == Some((res.unwrap(), final(self).spec_state().proof))
            ),
    {
        let ghost lo = self.pos_front as int;
        let ghost hi = self.pos_back as int;
        let c0 = self.read_front_u64()?;
        let c1 = self.read_front_u64()?;
        let value = E::new(c0.0, c1.0);
        self.read.scalars.push(value);
        proof {
            lemma_u64_from_le_subrange(old(self).proof@, lo, hi, 0);
            lemma_u64_from_le_subrange(old(self).proof@, lo, hi, 8);
            assert(old(self).spec_state().proof.subrange(16, (hi - lo) as int) =~= self.spec_state().proof);
        }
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
            res is Ok <==> spec_read_scalar(old(self).spec_state()) is Some,
            res is Ok ==> spec_read_scalar(old(self).spec_state()) == Some((res.unwrap(), final(self).spec_state())),
    {
        proof { reveal(spec_read_scalar); }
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
            res is Ok <==> spec_read_scalars(old(self).spec_state(), count as nat) is Some,
            res is Ok ==> (
                res.unwrap().len() == count &&
                spec_read_scalars(old(self).spec_state(), count as nat) == Some((res.unwrap()@, final(self).spec_state()))
            ),
    {
        let mut out: Vec<E> = Vec::new();
        let mut i: usize = 0;
        proof {
            match spec_read_scalars(self.spec_state(), count as nat) {
                None => {}
                Some((xs, _st)) => {
                    assert(Seq::<E>::empty() + xs =~= xs);
                }
            }
        }
        while i < count
            invariant
                0 <= i <= count,
                self.wf(),
                self.checked == old(self).checked,
                self.proof == old(self).proof,
                self.sponge.ground is None,
                out.len() == i,
                spec_read_scalars(old(self).spec_state(), count as nat) == match spec_read_scalars(self.spec_state(), (count - i) as nat) {
                    None => None,
                    Some((tail, st_end)) => Some((out@ + tail, st_end)),
                },
            decreases count - i,
        {
            let ghost st_before = self.spec_state();
            let ghost out_before = out@;
            let v = match self.next_scalar() {
                Ok(val) => val,
                Err(e) => {
                    proof {
                        assert(spec_read_scalar(st_before) is None);
                        assert(spec_read_scalars(st_before, (count - i) as nat) is None);
                    }
                    return Err(e);
                }
            };
            out.push(v);
            proof {
                match spec_read_scalars(self.spec_state(), (count - i - 1) as nat) {
                    None => {
                        assert(spec_read_scalars(st_before, (count - i) as nat) is None);
                    }
                    Some((tail1, st_end)) => {
                        assert(spec_read_scalars(st_before, (count - i) as nat) == Some((seq![v] + tail1, st_end)));
                        assert((out_before.push(v)) + tail1 =~= out_before + (seq![v] + tail1));
                    }
                }
            }
            i = i + 1;
        }
        proof {
            assert(out@ + Seq::<E>::empty() =~= out@);
        }
        Ok(out)
    }

    /// Proof-of-work grinding check: when `bits > 0` and `self.checked`, returning `Ok(())`
    /// guarantees the Keccak-f third output lane has its low `bits` bits all zero
    /// AND refines `spec_grind` with exact `<==>`!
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
            old(self).checked ==> (res is Ok <==> spec_grind(old(self).spec_state(), bits as nat) is Some),
            (old(self).checked && res is Ok) ==> spec_grind(old(self).spec_state(), bits as nat) == Some(final(self).spec_state()),
    {
        proof { reveal(spec_grind); }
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
                lemma_pow_mask_eq_spec_pow_ok(bits, pow);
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
        positions@ == spec_sort_dedup_u64(queries@),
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
        assert forall|k: int| 0 <= k < sorted.len() implies has_u64(queries@, #[trigger] sorted@[k]) by {
            assert(0 <= k < queries.len() && queries@[k] == sorted@[k]);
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
            forall|k: int| 0 <= k < sorted.len() ==> has_u64(queries@, #[trigger] sorted@[k]),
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
                forall|k: int| 0 <= k < sorted.len() ==> has_u64(queries@, #[trigger] sorted@[k]),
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
                assert forall|k: int| 0 <= k < sorted.len() implies has_u64(queries@, #[trigger] sorted@[k]) by {
                    if k == sj as int {
                        assert(has_u64(queries@, old_s[(sj - 1) as int]));
                    } else if k == (sj - 1) as int {
                        assert(has_u64(queries@, old_s[sj as int]));
                    } else {
                        assert(has_u64(queries@, old_s[k]));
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
            forall|k: int| 0 <= k < sorted.len() ==> has_u64(queries@, #[trigger] sorted@[k]),
            forall|k: int| 0 <= k < positions.len() ==> has_u64(queries@, #[trigger] positions@[k]),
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
            assert forall|k: int| 0 <= k < positions.len() implies has_u64(queries@, #[trigger] positions@[k]) by {
                if k < old_pos.len() {
                    assert(positions@[k] == old_pos[k]);
                } else {
                    assert(positions@[k] == sorted@[di as int]);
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
        assert forall|x: u64| spec_has_u64(positions@, x) <==> spec_has_u64(queries@, x) by {
            if spec_has_u64(positions@, x) {
                let i = choose|i: int| 0 <= i < positions@.len() && positions@[i] == x;
                assert(has_u64(queries@, positions@[i]));
            }
            if spec_has_u64(queries@, x) {
                let i = choose|i: int| 0 <= i < queries@.len() && queries@[i] == x;
                assert(has_u64(positions@, queries@[i]));
            }
        };
        assert(spec_strictly_ascending_u64(positions@));
        lemma_spec_sort_dedup_unique(queries@, positions@);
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

pub open spec fn leaves_spec_view(leaves: Seq<(u64, Vec<K>)>) -> Seq<(u64, Seq<K>)> {
    Seq::new(leaves.len(), |i: int| (leaves[i].0, leaves[i].1@))
}

pub open spec fn nodes_spec_view(nodes: Seq<(u64, Digest)>) -> Seq<(u64, Seq<u8>)> {
    Seq::new(nodes.len(), |i: int| (nodes[i].0, nodes[i].1.0@))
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
        forall|i: int| 0 <= i < queries@.len() ==> (
            merkle_entry_ok(out.1@[i]@, out.0@[i], queries@[i], leaf_words, zero_prefix, checked, root.0@) &&
            out.1@[i]@ == spec_lookup_leaf(leaves_spec_view(leaves@), queries@[i])
        ),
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
            forall|k: int| 0 <= k < out_i ==> (
                merkle_entry_ok(rows@[k]@, paths@[k], #[trigger] queries@[k], leaf_words, zero_prefix, checked, root.0@) &&
                rows@[k]@ == spec_lookup_leaf(leaves_spec_view(leaves@), queries@[k])
            ),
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
            let lv = leaves_spec_view(leaves@);
            assert forall|a: int, b: int| 0 <= a < b < lv.len() implies lv[a].0 < lv[b].0 by {
                assert(nodes_at_level[0][a].0 == leaves@[a].0 && nodes_at_level[0][b].0 == leaves@[b].0);
            };
            lemma_spec_lookup_leaf_unique(lv, m1);
            assert(leaf_row@ == spec_lookup_leaf(lv, q));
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
                leaf_row@ == spec_lookup_leaf(leaves_spec_view(leaves@), q),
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
            assert forall|k: int| 0 <= k < out_i + 1 implies (
                merkle_entry_ok(rows@[k]@, paths@[k], #[trigger] queries@[k], leaf_words, zero_prefix, checked, root.0@) &&
                rows@[k]@ == spec_lookup_leaf(leaves_spec_view(leaves@), queries@[k])
            ) by {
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
        assert forall|i: int| 0 <= i < queries@.len() implies (
            merkle_entry_ok(rows@[i]@, paths@[i], queries@[i], leaf_words, zero_prefix, checked, root.0@) &&
            rows@[i]@ == spec_lookup_leaf(leaves_spec_view(leaves@), queries@[i])
        ) by {
            assert(queries@[i] == queries@[i]);
        };
    }
    (paths, rows)
}

proof fn lemma_climb_pair_up_step(
    nv: Seq<(u64, Seq<u8>)>,
    init_proof: Seq<u8>,
    p_before: Seq<u8>,
    p_after: Seq<u8>,
    idx: int,
    next_idx: int,
    has_pair: bool,
    key: u64,
    sib_key: u64,
    node_bytes: Seq<u8>,
    sib_bytes: Seq<u8>,
    step_pair: (u64, Seq<u8>, Seq<u8>),
    old_acc: Seq<(u64, Seq<u8>, Seq<u8>)>,
)
    requires
        0 <= idx < next_idx <= nv.len(),
        has_pair ==> (next_idx == idx + 2 && nv[idx] == (key, node_bytes) && nv[idx + 1] == (sib_key, sib_bytes) &&
            key % 2u64 == 0u64 && sib_key == key + 1 && p_after == p_before &&
            step_pair == (key / 2, node_bytes, sib_bytes)),
        !has_pair ==> (next_idx == idx + 1 && nv[idx] == (key, node_bytes) &&
            (idx + 1 < nv.len() ==> !(key % 2u64 == 0u64 && nv[idx + 1].0 == key + 1)) &&
            spec_take_bytes_back(32, p_before) == Some((sib_bytes, p_after)) &&
            step_pair == spec_beside(key, node_bytes, sib_bytes)),
        spec_pair_up(nv, init_proof) == match spec_pair_up(nv.subrange(idx, nv.len() as int), p_before) {
            None => None,
            Some((tail_pairs, fin_p)) => Some((old_acc + tail_pairs, fin_p)),
        },
    ensures
        spec_pair_up(nv, init_proof) == match spec_pair_up(nv.subrange(next_idx, nv.len() as int), p_after) {
            None => None,
            Some((tail_pairs, fin_p)) => Some((old_acc.push(step_pair) + tail_pairs, fin_p)),
        },
{
    let nv_sub = nv.subrange(idx, nv.len() as int);
    let nv_next = nv.subrange(next_idx, nv.len() as int);
    let new_acc = old_acc.push(step_pair);
    if has_pair {
        assert(nv_sub.len() >= 2);
        assert(nv_sub[0] == (key, node_bytes));
        assert(nv_sub[1] == (sib_key, sib_bytes));
        assert(nv_sub.subrange(2, nv_sub.len() as int) =~= nv_next);
        match spec_pair_up(nv_next, p_after) {
            None => {
                assert(spec_pair_up(nv_sub, p_before) is None);
            }
            Some((tail1, fin_p)) => {
                assert(spec_pair_up(nv_sub, p_before) == Some((seq![step_pair] + tail1, fin_p)));
                assert(new_acc + tail1 =~= old_acc + (seq![step_pair] + tail1));
            }
        }
    } else {
        assert(nv_sub[0] == (key, node_bytes));
        assert(nv_sub.subrange(1, nv_sub.len() as int) =~= nv_next);
        if nv_sub.len() == 1 {
            assert(nv_next =~= Seq::<(u64, Seq<u8>)>::empty());
            assert(spec_pair_up(nv_sub, p_before) == Some((seq![step_pair], p_after)));
            assert(old_acc + seq![step_pair] =~= new_acc);
            assert(new_acc + Seq::<(u64, Seq<u8>, Seq<u8>)>::empty() =~= new_acc);
        } else {
            match spec_pair_up(nv_next, p_after) {
                None => {
                    assert(spec_pair_up(nv_sub, p_before) is None);
                }
                Some((tail1, fin_p)) => {
                    assert(spec_pair_up(nv_sub, p_before) == Some((seq![step_pair] + tail1, fin_p)));
                    assert(new_acc + tail1 =~= old_acc + (seq![step_pair] + tail1));
                }
            }
        }
    }
}

proof fn lemma_climb_level_step(
    nodes: Seq<(u64, Digest)>,
    old_level: Seq<(u64, Digest)>,
    level: Seq<(u64, Digest)>,
    old_next: Seq<(u64, Digest)>,
    next_nodes: Seq<(u64, Digest)>,
    idx: int,
    next_idx: int,
    has_pair: bool,
    key: u64,
    node: Digest,
    sib_key: u64,
    sibling: Digest,
    left_key: u64,
    left_d: Digest,
    right_key: u64,
    right_d: Digest,
    parent_key: u64,
    parent_d: Digest,
)
    requires
        0 <= idx < next_idx <= nodes.len(),
        nodes[idx] == (key, node),
        sib_key == (key ^ 1u64),
        has_pair ==> (next_idx == idx + 2 && nodes[idx + 1] == (sib_key, sibling)),
        !has_pair ==> (next_idx == idx + 1 && (idx + 1 < nodes.len() ==> nodes[idx + 1].0 != sib_key)),
        left_key == (if (key & 1u64) == 0u64 { key } else { sib_key }),
        left_d == (if (key & 1u64) == 0u64 { node } else { sibling }),
        right_key == (if (key & 1u64) == 0u64 { sib_key } else { key }),
        right_d == (if (key & 1u64) == 0u64 { sibling } else { node }),
        parent_key == (left_key >> 1u64),
        parent_d.0@ == hash_pair_spec(left_d.0@, right_d.0@),
        level == old_level.push((left_key, left_d)).push((right_key, right_d)),
        next_nodes == old_next.push((parent_key, parent_d)),
        forall|p: int, q: int| 0 <= p < q < nodes.len() ==> nodes[p].0 < nodes[q].0,
        forall|a: int, b: int| 0 <= a < b < old_level.len() ==> old_level[a].0 < old_level[b].0,
        forall|a: int, b: int| 0 <= a < b < old_next.len() ==> old_next[a].0 < old_next[b].0,
        old_level.len() > 0 ==> old_level[old_level.len() - 1].0 < (key & !1u64),
        old_next.len() > 0 ==> old_next[old_next.len() - 1].0 < (key >> 1u64),
        forall|k: int| 0 <= k < idx ==> has_sibling_and_parent(#[trigger] nodes[k], old_level, old_next),
    ensures
        parent_key == (key >> 1u64),
        forall|a: int, b: int| 0 <= a < b < level.len() ==> level[a].0 < level[b].0,
        forall|a: int, b: int| 0 <= a < b < next_nodes.len() ==> next_nodes[a].0 < next_nodes[b].0,
        next_idx < nodes.len() ==> level[level.len() - 1].0 < (nodes[next_idx].0 & !1u64),
        next_idx < nodes.len() ==> next_nodes[next_nodes.len() - 1].0 < (nodes[next_idx].0 >> 1u64),
        forall|k: int| 0 <= k < next_idx ==> has_sibling_and_parent(#[trigger] nodes[k], level, next_nodes),
{
    let old_level_len = old_level.len() as int;
    let old_next_len = old_next.len() as int;
    lemma_merkle_key_even_odd(key);
    assert(left_key == (key & !1u64) && right_key == add(left_key, 1u64) &&
        left_key < right_key &&
        (right_key & 1u64) == 1u64 && right_key == (key | 1u64)) by (bit_vector)
        requires
            sib_key == (key ^ 1u64),
            left_key == (if (key & 1u64) == 0u64 { key } else { sib_key }),
            right_key == (if (key & 1u64) == 0u64 { sib_key } else { key });
    assert forall|a: int, b: int| 0 <= a < b < level.len() implies level[a].0 < level[b].0 by {
        if b < old_level_len {
            assert(level[a] == old_level[a] && level[b] == old_level[b]);
        } else if a < old_level_len {
            assert(level[a] == old_level[a]);
            assert(old_level[a].0 <= old_level[old_level_len - 1].0);
            assert(old_level[old_level_len - 1].0 < left_key);
        } else {
            assert(a == old_level_len && b == old_level_len + 1);
        }
    };
    assert(parent_key == (key >> 1u64)) by (bit_vector)
        requires left_key == (key & !1u64), parent_key == (left_key >> 1u64);
    assert forall|a: int, b: int| 0 <= a < b < next_nodes.len() implies next_nodes[a].0 < next_nodes[b].0 by {
        if b < old_next_len {
            assert(next_nodes[a] == old_next[a] && next_nodes[b] == old_next[b]);
        } else {
            assert(a < old_next_len && b == old_next_len);
            assert(old_next[a].0 <= old_next[old_next_len - 1].0);
        }
    };
    if next_idx < nodes.len() {
        let nk = nodes[next_idx].0;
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
        has_sibling_and_parent(#[trigger] nodes[k], level, next_nodes)
    by {
        if k < idx {
            assert(has_sibling_and_parent(nodes[k], old_level, old_next));
            let (s_idx, p_idx) = choose|s_idx: int, p_idx: int|
                0 <= s_idx < old_level.len() &&
                0 <= p_idx < old_next.len() &&
                (#[trigger] old_level[s_idx]).0 == (nodes[k].0 ^ 1u64) &&
                (#[trigger] old_next[p_idx]).0 == (nodes[k].0 >> 1u64) &&
                old_next[p_idx].1.0@ == merkle_step_pair_spec(
                    nodes[k].0,
                    nodes[k].1.0@,
                    old_level[s_idx].1.0@,
                );
            assert(level[s_idx] == old_level[s_idx] && next_nodes[p_idx] == old_next[p_idx]);
        } else if k == idx {
            let s_idx: int = if (key & 1u64) == 0u64 { old_level_len + 1 } else { old_level_len };
            let p_idx: int = old_next_len;
            assert(level[s_idx].0 == (key ^ 1u64));
            assert(next_nodes[p_idx].0 == (key >> 1u64));
            assert(next_nodes[p_idx].1.0@ == merkle_step_pair_spec(key, node.0@, level[s_idx].1.0@));
        } else {
            assert(has_pair && k == idx + 1);
            assert(nodes[k].0 == sib_key && nodes[k].1 == sibling);
            assert((key & 1u64) == 0u64 && (sib_key & 1u64) == 1u64) by (bit_vector)
                requires key < sib_key, sib_key == (key ^ 1u64);
            let s_idx: int = old_level_len;
            let p_idx: int = old_next_len;
            assert(level[s_idx].0 == (sib_key ^ 1u64));
            assert(next_nodes[p_idx].0 == (sib_key >> 1u64));
            assert(next_nodes[p_idx].1.0@ == merkle_step_pair_spec(sib_key, sibling.0@, level[s_idx].1.0@));
        }
    };
}

impl<'a> Transcript<'a> {
    fn read_leaves_from_back(
        &mut self,
        positions: &[u64],
        row_words: usize,
        leaf_words: usize,
    ) -> (res: Result<Vec<(u64, Vec<K>)>, VerifierError>)
        requires
            old(self).wf(),
            row_words <= leaf_words,
            leaf_words <= usize::MAX / 8,
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).proof == old(self).proof,
            final(self).sponge == old(self).sponge,
            final(self).read == old(self).read,
            final(self).pos_front == old(self).pos_front,
            res is Ok <==> spec_read_leaves_back(positions@, row_words as nat, leaf_words as nat, old(self).spec_state().proof) is Some,
            res is Ok ==> (
                res.unwrap().len() == positions.len() &&
                spec_read_leaves_back(positions@, row_words as nat, leaf_words as nat, old(self).spec_state().proof) ==
                    Some((leaves_spec_view(res.unwrap()@), final(self).spec_state().proof)) &&
                forall|k: int| 0 <= k < positions@.len() ==> (
                    (#[trigger] res.unwrap()@[k]).0 == positions@[k] &&
                    res.unwrap()@[k].1.len() == leaf_words &&
                    forall|w: int| 0 <= w < (leaf_words - row_words) as int ==> res.unwrap()@[k].1@[w] == K::ZERO
                )
            ),
    {
        let zero_prefix = leaf_words - row_words;
        let row_bytes = 8 * row_words;
        let mut leaves: Vec<(u64, Vec<K>)> = Vec::new();
        let mut li: usize = 0;
        let ghost init_proof = self.spec_state().proof;
        proof {
            assert(positions@.subrange(0, positions.len() as int) =~= positions@);
            match spec_read_leaves_back(positions@, row_words as nat, leaf_words as nat, init_proof) {
                None => {}
                Some((ls, _p)) => {
                    assert(Seq::<(u64, Seq<K>)>::empty() + ls =~= ls);
                }
            }
        }
        while li < positions.len()
            invariant
                0 <= li <= positions.len(),
                self.wf(),
                self.checked == old(self).checked,
                self.proof == old(self).proof,
                self.sponge == old(self).sponge,
                self.read == old(self).read,
                self.pos_front == old(self).pos_front,
                leaves.len() == li,
                zero_prefix == leaf_words - row_words,
                row_words <= leaf_words,
                leaf_words <= usize::MAX / 8,
                row_bytes == 8 * row_words,
                init_proof == old(self).spec_state().proof,
                spec_read_leaves_back(positions@, row_words as nat, leaf_words as nat, init_proof) ==
                    match spec_read_leaves_back(positions@.subrange(li as int, positions.len() as int), row_words as nat, leaf_words as nat, self.spec_state().proof) {
                        None => None,
                        Some((tail, fin_p)) => Some((leaves_spec_view(leaves@) + tail, fin_p)),
                    },
                forall|k: int| 0 <= k < li ==> (
                    (#[trigger] leaves@[k]).0 == positions@[k] &&
                    leaves@[k].1.len() == leaf_words &&
                    forall|w: int| 0 <= w < zero_prefix ==> leaves@[k].1@[w] == K::ZERO
                ),
            decreases positions.len() - li,
        {
            let pos = positions[li];
            let ghost p_before = self.spec_state().proof;
            let ghost pos_sub = positions@.subrange(li as int, positions.len() as int);
            let ghost leaves_before = leaves_spec_view(leaves@);
            let at = match self.take_back_range(row_bytes) {
                Ok(a) => a,
                Err(e) => {
                    proof {
                        assert(spec_take_row_back(row_words as nat, p_before) is None);
                        assert(spec_read_leaves_back(pos_sub, row_words as nat, leaf_words as nat, p_before) is None);
                    }
                    return Err(e);
                }
            };
            let ghost chunk = self.proof@.subrange(at as int, (at + row_bytes) as int);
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
                    chunk == self.proof@.subrange(at as int, (at + 8 * row_words) as int),
                    leaf.len() == zero_prefix + wi,
                    forall|w: int| 0 <= w < zero_prefix ==> leaf@[w] == K::ZERO,
                    leaf@.subrange(zero_prefix as int, (zero_prefix + wi) as int) == spec_bytes_to_k_words(chunk, wi as nat),
                decreases row_words - wi,
            {
                let word = read_u64_le(self.proof, at + 8 * wi);
                let ghost old_leaf = leaf@;
                leaf.push(K(word));
                proof {
                    lemma_u64_from_le_subrange(self.proof@, at as int, (at + 8 * row_words) as int, 8 * (wi as int));
                    let sub_old = old_leaf.subrange(zero_prefix as int, (zero_prefix + wi) as int);
                    let sub_new = leaf@.subrange(zero_prefix as int, (zero_prefix + wi + 1) as int);
                    let spec_new = spec_bytes_to_k_words(chunk, (wi + 1) as nat);
                    assert forall|k: int| 0 <= k < wi + 1 implies sub_new[k] == spec_new[k] by {
                        if k < wi as int {
                            assert(sub_new[k] == old_leaf[(zero_prefix + k) as int]);
                            assert(sub_old[k] == spec_bytes_to_k_words(chunk, wi as nat)[k]);
                        } else {
                            assert(sub_new[k] == K(word));
                        }
                    };
                    assert(sub_new =~= spec_new);
                }
                wi = wi + 1;
            }
            proof {
                let spec_prefix = Seq::new(zero_prefix as nat, |_i: int| K(0u64));
                let spec_words = spec_bytes_to_k_words(chunk, row_words as nat);
                assert(leaf@.subrange(0, zero_prefix as int) =~= spec_prefix);
                assert(leaf@.subrange(zero_prefix as int, leaf.len() as int) =~= spec_words);
                assert(leaf@ =~= spec_prefix + spec_words);
                assert(spec_take_row_back(row_words as nat, p_before) == Some((spec_words, self.spec_state().proof)));
            }
            let ghost leaf_seq = leaf@;
            leaves.push((pos, leaf));
            proof {
                assert(leaves_spec_view(leaves@) =~= leaves_before.push((pos, leaf_seq)));
                let pos_next = positions@.subrange((li + 1) as int, positions.len() as int);
                assert(pos_sub[0] == pos);
                assert(pos_sub.subrange(1, pos_sub.len() as int) =~= pos_next);
                match spec_read_leaves_back(pos_next, row_words as nat, leaf_words as nat, self.spec_state().proof) {
                    None => {
                        assert(spec_read_leaves_back(pos_sub, row_words as nat, leaf_words as nat, p_before) is None);
                    }
                    Some((tail1, fin_p)) => {
                        assert(spec_read_leaves_back(pos_sub, row_words as nat, leaf_words as nat, p_before) ==
                            Some((seq![(pos, leaf_seq)] + tail1, fin_p)));
                        assert((leaves_before.push((pos, leaf_seq))) + tail1 =~= leaves_before + (seq![(pos, leaf_seq)] + tail1));
                    }
                }
            }
            li = li + 1;
        }
        proof {
            assert(positions@.subrange(positions.len() as int, positions.len() as int) =~= Seq::<u64>::empty());
            assert(leaves_spec_view(leaves@) + Seq::<(u64, Seq<K>)>::empty() =~= leaves_spec_view(leaves@));
        }
        Ok(leaves)
    }

    fn climb_one_level(
        &mut self,
        nodes: &[(u64, Digest)],
    ) -> (res: Result<(Vec<(u64, Digest)>, Vec<(u64, Digest)>), VerifierError>)
        requires
            old(self).wf(),
            keys_strictly_ascending(nodes@),
        ensures
            final(self).wf(),
            final(self).checked == old(self).checked,
            final(self).proof == old(self).proof,
            final(self).sponge == old(self).sponge,
            final(self).read == old(self).read,
            final(self).pos_front == old(self).pos_front,
            res is Ok <==> spec_pair_up(nodes_spec_view(nodes@), old(self).spec_state().proof) is Some,
            res is Ok ==> ({
                let (level, next_nodes) = res.unwrap();
                let (pairs, fin_p) = spec_pair_up(nodes_spec_view(nodes@), old(self).spec_state().proof).unwrap();
                keys_strictly_ascending(level@) &&
                keys_unique(level@) &&
                keys_strictly_ascending(next_nodes@) &&
                level_step_wf(nodes@, level@, next_nodes@) &&
                final(self).spec_state().proof == fin_p &&
                nodes_spec_view(next_nodes@) == Seq::new(pairs.len(), |k: int| (pairs[k].0, hash_pair_spec(pairs[k].1, pairs[k].2)))
            }),
    {
        let mut level: Vec<(u64, Digest)> = Vec::new();
        let mut next_nodes: Vec<(u64, Digest)> = Vec::new();
        let mut idx: usize = 0;
        let ghost init_proof = self.spec_state().proof;
        let ghost nv = nodes_spec_view(nodes@);
        let ghost mut acc_pairs: Seq<(u64, Seq<u8>, Seq<u8>)> = Seq::empty();
        proof {
            assert(nv.subrange(0, nodes.len() as int) =~= nv);
            match spec_pair_up(nv, init_proof) {
                None => {}
                Some((ps, _fp)) => {
                    assert(Seq::<(u64, Seq<u8>, Seq<u8>)>::empty() + ps =~= ps);
                }
            }
        }
        while idx < nodes.len()
            invariant
                0 <= idx <= nodes.len(),
                self.wf(),
                self.checked == old(self).checked,
                self.proof == old(self).proof,
                self.sponge == old(self).sponge,
                self.read == old(self).read,
                self.pos_front == old(self).pos_front,
                init_proof == old(self).spec_state().proof,
                nv == nodes_spec_view(nodes@),
                next_nodes.len() == acc_pairs.len(),
                forall|k: int| 0 <= k < acc_pairs.len() ==> (
                    next_nodes@[k].0 == acc_pairs[k].0 &&
                    next_nodes@[k].1.0@ == hash_pair_spec(acc_pairs[k].1, acc_pairs[k].2)
                ),
                spec_pair_up(nv, init_proof) == match spec_pair_up(nv.subrange(idx as int, nodes.len() as int), self.spec_state().proof) {
                    None => None,
                    Some((tail_pairs, fin_p)) => Some((acc_pairs + tail_pairs, fin_p)),
                },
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
            let ghost p_before = self.spec_state().proof;
            let ghost nv_sub = nv.subrange(idx as int, nodes.len() as int);
            proof {
                lemma_merkle_key_even_odd(key);
                assert(((key & 1u64) == 0u64) <==> (key % 2u64 == 0u64)) by (bit_vector);
                assert((key >> 1u64) == (key / 2u64)) by (bit_vector);
                if idx + 1 < nodes.len() {
                    let nk = nodes@[(idx + 1) as int].0;
                    assert(key < nk);
                    assert((nk == sib_key) <==> (key % 2u64 == 0u64 && nk == key + 1)) by (bit_vector)
                        requires key < nk, sib_key == (key ^ 1u64);
                }
            }
            let sibling: Digest = if has_pair {
                nodes[idx + 1].1
            } else {
                let at = match self.take_back_range(32) {
                    Ok(a) => a,
                    Err(e) => {
                        proof {
                            assert(spec_take_bytes_back(32, p_before) is None);
                            assert(spec_pair_up(nv_sub, p_before) is None);
                        }
                        return Err(e);
                    }
                };
                let mut buf: [u8; 32] = [0u8; 32];
                let mut bi: usize = 0;
                while bi < 32
                    invariant
                        0 <= bi <= 32,
                        at + 32 <= self.proof.len(),
                        forall|k: int| 0 <= k < bi ==> buf@[k] == self.proof@[(at + k) as int],
                    decreases 32 - bi,
                {
                    buf[bi] = self.proof[at + bi];
                    bi = bi + 1;
                }
                proof {
                    assert(buf@ =~= self.proof@.subrange(at as int, (at + 32) as int));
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
            level.push((left_key, left_d));
            level.push((right_key, right_d));
            next_nodes.push((parent_key, parent_d));
            let next_idx: usize = if has_pair { idx + 2 } else { idx + 1 };
            proof {
                lemma_climb_level_step(
                    nodes@,
                    old_level,
                    level@,
                    old_next,
                    next_nodes@,
                    idx as int,
                    next_idx as int,
                    has_pair,
                    key,
                    node,
                    sib_key,
                    sibling,
                    left_key,
                    left_d,
                    right_key,
                    right_d,
                    parent_key,
                    parent_d,
                );
                let step_pair = (parent_key, left_d.0@, right_d.0@);
                let ghost old_acc = acc_pairs;
                lemma_climb_pair_up_step(
                    nv,
                    init_proof,
                    p_before,
                    self.spec_state().proof,
                    idx as int,
                    next_idx as int,
                    has_pair,
                    key,
                    sib_key,
                    node.0@,
                    sibling.0@,
                    step_pair,
                    old_acc,
                );
                acc_pairs = old_acc.push(step_pair);
            }
            idx = next_idx;
        }
        proof {
            assert(nv.subrange(nodes.len() as int, nodes.len() as int) =~= Seq::<(u64, Seq<u8>)>::empty());
            assert(acc_pairs + Seq::<(u64, Seq<u8>, Seq<u8>)>::empty() =~= acc_pairs);
            assert(nodes_spec_view(next_nodes@) =~= Seq::new(acc_pairs.len(), |k: int| (acc_pairs[k].0, hash_pair_spec(acc_pairs[k].1, acc_pairs[k].2))));
        }
        Ok((level, next_nodes))
    }

    /// Pruned batch Merkle multi-opening verifier:
    /// When `self.checked`, refines `spec_merkle_open` with exact `<==>` AND reconstructs
    /// an independent bottom-up `MerklePath` per query whose root equals `root.0@`!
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
            old(self).checked ==> (
                res is Ok <==> spec_merkle_open(
                    old(self).spec_state(),
                    root.0@,
                    block_length,
                    queries@,
                    row_words as nat,
                    leaf_words as nat,
                ) is Some
            ),
            (old(self).checked && res is Ok) ==> ({
                let (spec_rows, spec_st) = spec_merkle_open(
                    old(self).spec_state(),
                    root.0@,
                    block_length,
                    queries@,
                    row_words as nat,
                    leaf_words as nat,
                ).unwrap();
                let got_rows = Seq::new(res.unwrap()@.len(), |i: int| res.unwrap()@[i]@);
                got_rows == spec_rows && final(self).spec_state() == spec_st
            }),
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
        proof { reveal(spec_merkle_open); }
        let ghost init_st = self.spec_state();
        let height = match log2_strict(block_length) {
            Ok(h) => {
                proof { lemma_spec_log2_strict_some(block_length as nat, h as nat); }
                h
            }
            Err(e) => {
                proof { lemma_spec_log2_strict_none(block_length as nat); }
                return Err(e);
            }
        };
        let positions = sort_dedup_queries(queries, block_length);
        let zero_prefix = leaf_words - row_words;
        let leaves = self.read_leaves_from_back(positions.as_slice(), row_words, leaf_words)?;
        let mut nodes = hash_leaves_to_nodes(leaves.as_slice(), positions.as_slice(), leaf_words);
        let ghost initial_nodes = nodes@;
        let ghost proof1 = self.spec_state().proof;
        let ghost nodes0_v = nodes_spec_view(initial_nodes);
        proof {
            let lv = leaves_spec_view(leaves@);
            assert(nodes0_v =~= spec_hash_leaves(lv));
        }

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
                self.pos_front == old(self).pos_front,
                levels.len() == lv,
                nodes_at_level.len() == lv + 1,
                nodes_at_level[0] == initial_nodes,
                nodes_at_level[lv as int] == nodes@,
                init_st == old(self).spec_state(),
                spec_log2_strict(block_length as nat) == Some(height as nat),
                positions@ == spec_sort_dedup_u64(queries@),
                spec_read_leaves_back(positions@, row_words as nat, leaf_words as nat, init_st.proof) ==
                    Some((leaves_spec_view(leaves@), proof1)),
                nodes0_v == spec_hash_leaves(leaves_spec_view(leaves@)),
                spec_climb_levels(height as nat, nodes0_v, proof1) ==
                    spec_climb_levels((height - lv) as nat, nodes_spec_view(nodes@), self.spec_state().proof),
                forall|p: int, q: int| 0 <= p < q < nodes@.len() ==> nodes@[p].0 < nodes@[q].0,
                forall|l: int| 0 <= l < lv ==>
                    #[trigger] level_step_wf(nodes_at_level[l], levels@[l]@, nodes_at_level[l + 1]),
                forall|l: int| 0 <= l < lv ==> keys_unique(#[trigger] levels@[l]@),
                forall|l: int| 0 <= l <= lv ==> keys_strictly_ascending(#[trigger] nodes_at_level[l]),
            decreases height - lv,
        {
            let ghost cur_nv = nodes_spec_view(nodes@);
            let ghost cur_p = self.spec_state().proof;
            let (level, next_nodes) = match self.climb_one_level(nodes.as_slice()) {
                Ok(pair) => pair,
                Err(e) => {
                    proof {
                        reveal(spec_merkle_open);
                        assert(spec_pair_up(cur_nv, cur_p) is None);
                        assert(spec_climb_levels((height - lv) as nat, cur_nv, cur_p) is None);
                        assert(spec_climb_levels(height as nat, nodes0_v, proof1) is None);
                    }
                    return Err(e);
                }
            };
            levels.push(level);
            nodes = next_nodes;
            proof {
                nodes_at_level = nodes_at_level.push(nodes@);
            }
            lv = lv + 1;
        }
        proof {
            assert(spec_climb_levels(height as nat, nodes0_v, proof1) == Some((nodes_spec_view(nodes@), self.spec_state().proof)));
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
                    self.pos_front == old(self).pos_front,
                    init_st == old(self).spec_state(),
                spec_log2_strict(block_length as nat) == Some(height as nat),
                    positions@ == spec_sort_dedup_u64(queries@),
                    spec_read_leaves_back(positions@, row_words as nat, leaf_words as nat, init_st.proof) ==
                        Some((leaves_spec_view(leaves@), proof1)),
                    nodes0_v == spec_hash_leaves(leaves_spec_view(leaves@)),
                    spec_climb_levels(height as nat, nodes0_v, proof1) ==
                        Some((nodes_spec_view(nodes@), self.spec_state().proof)),
                    forall|k: int| 0 <= k < ri ==> nodes@[k].1.0@ == root.0@,
                decreases nodes.len() - ri,
            {
                if !nodes[ri].1.eq_digest(&root) {
                    proof {
                        lemma_spec_merkle_open_root_mismatch(
                            init_st,
                            root.0@,
                            block_length,
                            queries@,
                            row_words as nat,
                            leaf_words as nat,
                            height as nat,
                            leaves_spec_view(leaves@),
                            proof1,
                            nodes_spec_view(nodes@),
                            self.spec_state().proof,
                            ri as int,
                        );
                    }
                    return Err(VerifierError::MerkleRootMismatch);
                }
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
            if old(self).checked {
                let top = nodes_spec_view(nodes@);
                assert(forall|i: int| 0 <= i < top.len() ==> top[i].1 == root.0@);
                let got_rows = Seq::new(rows_s.len(), |i: int| rows_s[i]@);
                let spec_rows = Seq::new(queries@.len(), |i: int| spec_lookup_leaf(leaves_spec_view(leaves@), queries@[i]));
                assert(got_rows =~= spec_rows);
                assert(spec_merkle_open(init_st, root.0@, block_length, queries@, row_words as nat, leaf_words as nat) ==
                    Some((got_rows, self.spec_state())));
            }
        }
        Ok(rows)
    }
}

impl<'a> Transcript<'a> {

    /// Reconstructs sumcheck round polynomial `q(X)` and verifies the round's grinding PoW:
    /// - `eq_factor is None` ==> `q(0) + q(1) == claim`
    /// - `eq_factor is Some(r)` ==> `(1 + r) q(0) + r q(1) == claim`
    /// - When `old(self).checked`, refines `spec_sumcheck_round_poly` with exact `<==>`!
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
            old(self).checked ==> (
                res is Ok <==> spec_sumcheck_round_poly(old(self).spec_state(), count as nat, claim, eq_factor) is Some
            ),
            (old(self).checked && res is Ok) ==> (
                spec_sumcheck_round_poly(old(self).spec_state(), count as nat, claim, eq_factor) ==
                    Some((res.unwrap()@, final(self).spec_state()))
            ),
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
        proof { reveal(spec_sumcheck_round_poly); }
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
            res is Ok <==> self.spec_state().proof.len() == 0,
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

/// Verified multi-round sumcheck verifier: refines `spec_sumcheck` with exact `<==>` when `checked`.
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
        old(transcript).checked ==> (
            res is Ok <==> spec_sumcheck(old(transcript).spec_state(), initial_claim, count as nat, equalities@) is Some
        ),
        (old(transcript).checked && res is Ok) ==> (
            spec_sumcheck(old(transcript).spec_state(), initial_claim, count as nat, equalities@) ==
                Some((res.unwrap().0@, res.unwrap().1, final(transcript).spec_state()))
        ),
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().0.len() == equalities.len()
        ),
{
    let mut claim = initial_claim;
    let mut point: Vec<E> = Vec::new();
    let mut i: usize = 0;
    let ghost init_st = transcript.spec_state();
    proof {
        assert(equalities@.subrange(0, equalities.len() as int) =~= equalities@);
        match spec_sumcheck(init_st, initial_claim, count as nat, equalities@) {
            None => {}
            Some((pts, _fin, _st)) => {
                assert(Seq::<E>::empty() + pts =~= pts);
            }
        }
    }
    while i < equalities.len()
        invariant
            0 <= i <= equalities.len(),
            count >= 2,
            transcript.wf(),
            transcript.checked == old(transcript).checked,
            transcript.proof == old(transcript).proof,
            transcript.sponge.ground is None,
            point.len() == i,
            init_st == old(transcript).spec_state(),
            transcript.checked ==> (
                spec_sumcheck(init_st, initial_claim, count as nat, equalities@) ==
                    match spec_sumcheck(transcript.spec_state(), claim, count as nat, equalities@.subrange(i as int, equalities.len() as int)) {
                        None => None,
                        Some((tail_pts, fin_c, fin_st)) => Some((point@ + tail_pts, fin_c, fin_st)),
                    }
            ),
        decreases equalities.len() - i,
    {
        let eq_opt = equalities[i];
        let ghost st_before = transcript.spec_state();
        let ghost eq_sub = equalities@.subrange(i as int, equalities.len() as int);
        let ghost pt_before = point@;
        let ghost claim_before = claim;
        let message = match transcript.sumcheck_round_poly(count, claim, eq_opt) {
            Ok(m) => m,
            Err(e) => {
                proof {
                    if transcript.checked {
                        assert(eq_sub[0] == eq_opt);
                        assert(spec_sumcheck_round_poly(st_before, count as nat, claim_before, eq_opt) is None);
                        assert(spec_sumcheck(st_before, claim_before, count as nat, eq_sub) is None);
                    }
                }
                return Err(e);
            }
        };
        let challenge = transcript.sample();
        point.push(challenge);
        claim = poly_eval(message.as_slice(), challenge);
        proof {
            if transcript.checked {
                let eq_next = equalities@.subrange((i + 1) as int, equalities.len() as int);
                assert(eq_sub[0] == eq_opt);
                assert(eq_sub.subrange(1, eq_sub.len() as int) =~= eq_next);
                match spec_sumcheck(transcript.spec_state(), claim, count as nat, eq_next) {
                    None => {
                        assert(spec_sumcheck(st_before, claim_before, count as nat, eq_sub) is None);
                    }
                    Some((tail_pts, fin_c, fin_st)) => {
                        assert(spec_sumcheck(st_before, claim_before, count as nat, eq_sub) ==
                            Some((seq![challenge] + tail_pts, fin_c, fin_st)));
                        assert((pt_before.push(challenge)) + tail_pts =~= pt_before + (seq![challenge] + tail_pts));
                    }
                }
            }
        }
        i = i + 1;
    }
    proof {
        if transcript.checked {
            assert(equalities@.subrange(equalities.len() as int, equalities.len() as int) =~= Seq::<Option<E>>::empty());
            assert(point@ + Seq::<E>::empty() =~= point@);
        }
    }
    Ok((point, claim))
}

} // verus!
