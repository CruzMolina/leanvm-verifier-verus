//! Verified Keccak GKR reduction over its 24 rounds, RMFE multiplication homomorphism,
//! and exact adjointness `<w, L(a)> == <L^T(w), a>` of the Keccak linear layer `theta; rho; pi`.
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/keccak.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::error::{VerifierError, require};
use crate::field::{
    E, K, e_add_spec, e_mul_spec, e_one, e_zero, pow2,
    lemma_e_add_assoc, lemma_e_add_comm, lemma_e_add_zero,
    lemma_e_mul_assoc, lemma_e_mul_comm, lemma_e_mul_distrib_left, lemma_e_mul_distrib_right,
    lemma_e_mul_one, lemma_e_mul_zero,
};
use crate::hash::{
    KECCAK_PI, KECCAK_RC, KECCAK_RHO, ROUNDS, STATE_LANES,
    keccak_pi_inv_spec, keccak_pi_spec, lemma_keccak_pi_bijection,
};
use crate::multilinear::{
    bit_e, bits_e_spec, dot, dot_spec, e_sum_spec, eq_eval_spec, eq_kernel, eq_kernel_spec,
    lemma_dot_eq_sum, lemma_e_sum_add_pointwise, lemma_e_sum_concat, lemma_e_sum_scale_right,
    lemma_eq_eval_concat, lemma_pow2_mono, lemma_pow2_pos, lemma_pow2_u64_shift,
    log2_ceil, multilinear_eval, poly_eval, poly_eval_spec,
};
use crate::protocol_spec::{
    SpecKeccakClaim, SpecKeccakOpenings, SpecKeccakShape, lemma_spec_log2_ceil_unique,
    lemma_spec_powers_eq, lemma_u64_shr_eq_div_pow2, spec_keccak_along,
    spec_keccak_instance_weights, spec_keccak_layers, spec_keccak_linear_transpose,
    spec_keccak_local_ok, spec_keccak_open, spec_keccak_pre_w, spec_keccak_product_ok,
    spec_keccak_slot_bits, spec_keccak_slot_weight_cell, spec_powers, spec_rmfe_embed,
    spec_rmfe_project, spec_verify_keccak, spec_verify_keccak_layer,
};
use crate::ring_switch::{K_BITS, lemma_e_sum_scale_left, lemma_e_sum_swap};
use crate::transcript::{Transcript, grinding_bits, sumcheck};

verus! {

pub const PACK_BITS: usize = 4;
pub const PACK: usize = 16; // 1 << PACK_BITS
pub const EMBED_BITS: usize = 24;
pub const PRODUCT_BITS: usize = 47; // 2 * EMBED_BITS - 1
/// The state's bit positions: `j = z + 64 * (x + 5 * y)` is bit `z` of lane `x + 5 * y`.
pub const BITS: usize = 64 * STATE_LANES;
/// The variables of the cube a bit position embeds in, `z` low, then the lane.
pub const LOCAL_BITS: usize = 11;
/// The variables of a lane's index.
pub const LANE_BITS: usize = 5;

/// Sixteen bits embed in a binary polynomial of degree at most 23, and a product of two embeddings projects to the
/// AND of what they embed: each unit vector's embedding, and per bit of the projection the product coefficients it is
/// the parity of.
pub const RMFE_EMBED: [u32; PACK] = [
    0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246,
    0x097cdc, 0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16,
];

pub const RMFE_PROJECT: [u64; PACK] = [
    0x1,
    0x7fffffffffff,
    0x274e9d3a74e9,
    0x1d3a74e9d3a7,
    0x65cb972e5cb9,
    0x5cb972e5cb97,
    0x6690aec7cd21,
    0x5d8f9a42bb1f,
    0x73485763e690,
    0x3750967c6ea1,
    0x12cf8dd4259f,
    0x1ba84b3e3750,
    0x0ad0c9f715a1,
    0x064fb8ad0c9f,
    0x456864fb8ad0,
    0x400000000000,
];

// ============================================================================
// Universal RMFE Multiplication Homomorphism Proof:
// For ALL a, b: u16 (all 2^32 pairs!),
//     rmfe_project_spec(clmul_24_spec(rmfe_embed_spec(a), rmfe_embed_spec(b))) == (a & b)
// Replaces upstream's 1,000-sample PRNG test with a universal formal proof!
// ============================================================================

pub open spec fn rmfe_embed_const(i: nat) -> u64 {
    if i == 0 { 0x40c50bu64 }
    else if i == 1 { 0x7f79f2u64 }
    else if i == 2 { 0x4b4e0au64 }
    else if i == 3 { 0x72740cu64 }
    else if i == 4 { 0x5357dau64 }
    else if i == 5 { 0x1d1c9eu64 }
    else if i == 6 { 0x04be6eu64 }
    else if i == 7 { 0x785246u64 }
    else if i == 8 { 0x097cdcu64 }
    else if i == 9 { 0x109e7eu64 }
    else if i == 10 { 0x1f1454u64 }
    else if i == 11 { 0x213cfcu64 }
    else if i == 12 { 0x4cfcc8u64 }
    else if i == 13 { 0x775770u64 }
    else if i == 14 { 0x187386u64 }
    else if i == 15 { 0x818a16u64 }
    else { 0u64 }
}

pub open spec fn rmfe_project_const(i: nat) -> u64 {
    if i == 0 { 0x1u64 }
    else if i == 1 { 0x7fffffffffffu64 }
    else if i == 2 { 0x274e9d3a74e9u64 }
    else if i == 3 { 0x1d3a74e9d3a7u64 }
    else if i == 4 { 0x65cb972e5cb9u64 }
    else if i == 5 { 0x5cb972e5cb97u64 }
    else if i == 6 { 0x6690aec7cd21u64 }
    else if i == 7 { 0x5d8f9a42bb1fu64 }
    else if i == 8 { 0x73485763e690u64 }
    else if i == 9 { 0x3750967c6ea1u64 }
    else if i == 10 { 0x12cf8dd4259fu64 }
    else if i == 11 { 0x1ba84b3e3750u64 }
    else if i == 12 { 0x0ad0c9f715a1u64 }
    else if i == 13 { 0x064fb8ad0c9fu64 }
    else if i == 14 { 0x456864fb8ad0u64 }
    else if i == 15 { 0x400000000000u64 }
    else { 0u64 }
}

/// Bitwise parity of a 64-bit word (`x.count_ones() & 1`), in pure bitvector form.
pub open spec fn parity_u64_spec(x: u64) -> u64 {
    let x1 = x ^ (x >> 32u64);
    let x2 = x1 ^ (x1 >> 16u64);
    let x3 = x2 ^ (x2 >> 8u64);
    let x4 = x3 ^ (x3 >> 4u64);
    let x5 = x4 ^ (x4 >> 2u64);
    let x6 = x5 ^ (x5 >> 1u64);
    x6 & 1u64
}

/// Carry-less product of two degree-<=23 binary polynomials in `u64` (24-bit inputs -> 47-bit output).
pub open spec fn clmul_24_prefix(a: u64, b: u64, k: nat) -> u64
    decreases k,
{
    if k == 0 {
        0u64
    } else {
        let j = (k - 1) as nat;
        let term = if ((b >> (j as u64)) & 1u64) == 1u64 { a << (j as u64) } else { 0u64 };
        clmul_24_prefix(a, b, j) ^ term
    }
}

pub open spec fn clmul_24_spec(a: u64, b: u64) -> u64 {
    clmul_24_prefix(a, b, 24)
}

/// RMFE embedding of `a: u16` as XOR over bits `0..k`.
pub open spec fn rmfe_embed_prefix(a: u16, k: nat) -> u64
    decreases k,
{
    if k == 0 {
        0u64
    } else {
        let i = (k - 1) as nat;
        let bit = ((a >> (i as u16)) & 1u16) == 1u16;
        rmfe_embed_prefix(a, i) ^ (if bit { rmfe_embed_const(i) } else { 0u64 })
    }
}

pub open spec fn rmfe_embed_spec(a: u16) -> u64 {
    rmfe_embed_prefix(a, 16)
}

/// RMFE projection of a 47-bit product polynomial `p` back to 16 bits.
pub open spec fn rmfe_project_prefix(p: u64, k: nat) -> u16
    decreases k,
{
    if k == 0 {
        0u16
    } else {
        let i = (k - 1) as nat;
        let bit = (parity_u64_spec(p & rmfe_project_const(i)) as u16) << (i as u16);
        rmfe_project_prefix(p, i) | bit
    }
}

pub open spec fn rmfe_project_spec(p: u64) -> u16 {
    rmfe_project_prefix(p, 16)
}

proof fn lemma_parity_xor(x: u64, y: u64)
    ensures
        parity_u64_spec(x ^ y) == (parity_u64_spec(x) ^ parity_u64_spec(y)),
{
    assert(parity_u64_spec(x ^ y) == (parity_u64_spec(x) ^ parity_u64_spec(y))) by (bit_vector);
}

proof fn lemma_rmfe_project_prefix_xor(p: u64, q: u64, k: nat)
    requires
        k <= 16,
    ensures
        rmfe_project_prefix(p ^ q, k) == (rmfe_project_prefix(p, k) ^ rmfe_project_prefix(q, k)),
        (rmfe_project_prefix(p, k) >> (k as u16)) == 0u16 || k == 16,
        (rmfe_project_prefix(q, k) >> (k as u16)) == 0u16 || k == 16,
    decreases k,
{
    if k == 0 {
        assert((0u16 ^ 0u16) == 0u16 && (0u16 >> 0u16) == 0u16) by (bit_vector);
    } else {
        let i = (k - 1) as nat;
        lemma_rmfe_project_prefix_xor(p, q, i);
        let m = rmfe_project_const(i);
        assert(((p ^ q) & m) == ((p & m) ^ (q & m))) by (bit_vector);
        lemma_parity_xor(p & m, q & m);
        let p_bit = parity_u64_spec(p & m);
        let q_bit = parity_u64_spec(q & m);
        let pq_bit = parity_u64_spec((p ^ q) & m);
        let bp = p_bit as u16;
        let bq = q_bit as u16;
        let bpq = pq_bit as u16;
        let pp = rmfe_project_prefix(p, i);
        let pq = rmfe_project_prefix(q, i);
        assert(bp <= 1u16 && bq <= 1u16 && bpq == (bp ^ bq)) by (bit_vector)
            requires
                p_bit == parity_u64_spec(p & m),
                q_bit == parity_u64_spec(q & m),
                pq_bit == (p_bit ^ q_bit),
                bp == (p_bit as u16),
                bq == (q_bit as u16),
                bpq == (pq_bit as u16);
        let iu = i as u16;
        let ku = k as u16;
        assert(
            ((pp ^ pq) | ((bp ^ bq) << iu)) == ((pp | (bp << iu)) ^ (pq | (bq << iu))) &&
            (ku == 16u16 || (((pp | (bp << iu)) >> ku) == 0u16 && ((pq | (bq << iu)) >> ku) == 0u16))
        ) by (bit_vector)
            requires
                iu < 16u16,
                ku == add(iu, 1u16),
                bp <= 1u16,
                bq <= 1u16,
                (pp >> iu) == 0u16,
                (pq >> iu) == 0u16;
    }
}

proof fn lemma_rmfe_project_xor(p: u64, q: u64)
    ensures
        rmfe_project_spec(p ^ q) == (rmfe_project_spec(p) ^ rmfe_project_spec(q)),
{
    lemma_rmfe_project_prefix_xor(p, q, 16);
}

proof fn lemma_rmfe_project_zero()
    ensures
        rmfe_project_spec(0u64) == 0u16,
{
    assert(rmfe_project_spec(0u64) == 0u16) by (bit_vector);
}

proof fn lemma_clmul_24_xor_left(a1: u64, a2: u64, b: u64, k: nat)
    requires
        k <= 24,
    ensures
        clmul_24_prefix(a1 ^ a2, b, k) == (clmul_24_prefix(a1, b, k) ^ clmul_24_prefix(a2, b, k)),
    decreases k,
{
    if k == 0 {
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
    } else {
        let j = (k - 1) as nat;
        lemma_clmul_24_xor_left(a1, a2, b, j);
        let ju = j as u64;
        assert(((a1 ^ a2) << ju) == ((a1 << ju) ^ (a2 << ju))) by (bit_vector)
            requires ju < 24u64;
        let t1 = if ((b >> ju) & 1u64) == 1u64 { a1 << ju } else { 0u64 };
        let t2 = if ((b >> ju) & 1u64) == 1u64 { a2 << ju } else { 0u64 };
        let t12 = if ((b >> ju) & 1u64) == 1u64 { (a1 ^ a2) << ju } else { 0u64 };
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
        assert(t12 == (t1 ^ t2));
        let p1 = clmul_24_prefix(a1, b, j);
        let p2 = clmul_24_prefix(a2, b, j);
        assert(((p1 ^ p2) ^ (t1 ^ t2)) == ((p1 ^ t1) ^ (p2 ^ t2))) by (bit_vector);
    }
}

proof fn lemma_clmul_24_xor_right(a: u64, b1: u64, b2: u64, k: nat)
    requires
        k <= 24,
    ensures
        clmul_24_prefix(a, b1 ^ b2, k) == (clmul_24_prefix(a, b1, k) ^ clmul_24_prefix(a, b2, k)),
    decreases k,
{
    if k == 0 {
        assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
    } else {
        let j = (k - 1) as nat;
        lemma_clmul_24_xor_right(a, b1, b2, j);
        let ju = j as u64;
        let t1 = if ((b1 >> ju) & 1u64) == 1u64 { a << ju } else { 0u64 };
        let t2 = if ((b2 >> ju) & 1u64) == 1u64 { a << ju } else { 0u64 };
        let t12 = if (((b1 ^ b2) >> ju) & 1u64) == 1u64 { a << ju } else { 0u64 };
        let p1 = clmul_24_prefix(a, b1, j);
        let p2 = clmul_24_prefix(a, b2, j);
        assert(t12 == (t1 ^ t2)) by (bit_vector)
            requires
                ju < 24u64,
                t1 == (if ((b1 >> ju) & 1u64) == 1u64 { a << ju } else { 0u64 }),
                t2 == (if ((b2 >> ju) & 1u64) == 1u64 { a << ju } else { 0u64 }),
                t12 == (if (((b1 ^ b2) >> ju) & 1u64) == 1u64 { a << ju } else { 0u64 });
        assert(((p1 ^ p2) ^ (t1 ^ t2)) == ((p1 ^ t1) ^ (p2 ^ t2))) by (bit_vector);
    }
}

proof fn lemma_clmul_24_zero(a: u64, k: nat)
    requires
        k <= 24,
    ensures
        clmul_24_prefix(0u64, a, k) == 0u64,
        clmul_24_prefix(a, 0u64, k) == 0u64,
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_clmul_24_zero(a, j);
        let ju = j as u64;
        assert((0u64 << ju) == 0u64 && ((0u64 >> ju) & 1u64) == 0u64 && (0u64 ^ 0u64) == 0u64) by (bit_vector)
            requires ju < 24u64;
    }
}

/// Closed-form non-recursive 24-bit carry-less multiply for instant constant `by (bit_vector)` evaluation.
pub open spec fn clmul_24_flat(a: u64, b: u64) -> u64 {
    (if ((b >> 0u64) & 1u64) == 1u64 { a << 0u64 } else { 0u64 })
    ^ (if ((b >> 1u64) & 1u64) == 1u64 { a << 1u64 } else { 0u64 })
    ^ (if ((b >> 2u64) & 1u64) == 1u64 { a << 2u64 } else { 0u64 })
    ^ (if ((b >> 3u64) & 1u64) == 1u64 { a << 3u64 } else { 0u64 })
    ^ (if ((b >> 4u64) & 1u64) == 1u64 { a << 4u64 } else { 0u64 })
    ^ (if ((b >> 5u64) & 1u64) == 1u64 { a << 5u64 } else { 0u64 })
    ^ (if ((b >> 6u64) & 1u64) == 1u64 { a << 6u64 } else { 0u64 })
    ^ (if ((b >> 7u64) & 1u64) == 1u64 { a << 7u64 } else { 0u64 })
    ^ (if ((b >> 8u64) & 1u64) == 1u64 { a << 8u64 } else { 0u64 })
    ^ (if ((b >> 9u64) & 1u64) == 1u64 { a << 9u64 } else { 0u64 })
    ^ (if ((b >> 10u64) & 1u64) == 1u64 { a << 10u64 } else { 0u64 })
    ^ (if ((b >> 11u64) & 1u64) == 1u64 { a << 11u64 } else { 0u64 })
    ^ (if ((b >> 12u64) & 1u64) == 1u64 { a << 12u64 } else { 0u64 })
    ^ (if ((b >> 13u64) & 1u64) == 1u64 { a << 13u64 } else { 0u64 })
    ^ (if ((b >> 14u64) & 1u64) == 1u64 { a << 14u64 } else { 0u64 })
    ^ (if ((b >> 15u64) & 1u64) == 1u64 { a << 15u64 } else { 0u64 })
    ^ (if ((b >> 16u64) & 1u64) == 1u64 { a << 16u64 } else { 0u64 })
    ^ (if ((b >> 17u64) & 1u64) == 1u64 { a << 17u64 } else { 0u64 })
    ^ (if ((b >> 18u64) & 1u64) == 1u64 { a << 18u64 } else { 0u64 })
    ^ (if ((b >> 19u64) & 1u64) == 1u64 { a << 19u64 } else { 0u64 })
    ^ (if ((b >> 20u64) & 1u64) == 1u64 { a << 20u64 } else { 0u64 })
    ^ (if ((b >> 21u64) & 1u64) == 1u64 { a << 21u64 } else { 0u64 })
    ^ (if ((b >> 22u64) & 1u64) == 1u64 { a << 22u64 } else { 0u64 })
    ^ (if ((b >> 23u64) & 1u64) == 1u64 { a << 23u64 } else { 0u64 })
}

pub open spec fn rmfe_project_flat(p: u64) -> u16 {
    ((parity_u64_spec(p & 0x1u64) as u16) << 0u16)
    | ((parity_u64_spec(p & 0x7fffffffffffu64) as u16) << 1u16)
    | ((parity_u64_spec(p & 0x274e9d3a74e9u64) as u16) << 2u16)
    | ((parity_u64_spec(p & 0x1d3a74e9d3a7u64) as u16) << 3u16)
    | ((parity_u64_spec(p & 0x65cb972e5cb9u64) as u16) << 4u16)
    | ((parity_u64_spec(p & 0x5cb972e5cb97u64) as u16) << 5u16)
    | ((parity_u64_spec(p & 0x6690aec7cd21u64) as u16) << 6u16)
    | ((parity_u64_spec(p & 0x5d8f9a42bb1fu64) as u16) << 7u16)
    | ((parity_u64_spec(p & 0x73485763e690u64) as u16) << 8u16)
    | ((parity_u64_spec(p & 0x3750967c6ea1u64) as u16) << 9u16)
    | ((parity_u64_spec(p & 0x12cf8dd4259fu64) as u16) << 10u16)
    | ((parity_u64_spec(p & 0x1ba84b3e3750u64) as u16) << 11u16)
    | ((parity_u64_spec(p & 0x0ad0c9f715a1u64) as u16) << 12u16)
    | ((parity_u64_spec(p & 0x064fb8ad0c9fu64) as u16) << 13u16)
    | ((parity_u64_spec(p & 0x456864fb8ad0u64) as u16) << 14u16)
    | ((parity_u64_spec(p & 0x400000000000u64) as u16) << 15u16)
}

proof fn lemma_clmul_24_eq_flat(a: u64, b: u64)
    ensures
        clmul_24_spec(a, b) == clmul_24_flat(a, b),
{
    reveal_with_fuel(clmul_24_prefix, 25);
    let t0 = if ((b >> 0u64) & 1u64) == 1u64 { a << 0u64 } else { 0u64 };
    assert((0u64 ^ t0) == t0) by (bit_vector);
}

proof fn lemma_rmfe_project_eq_flat(p: u64)
    ensures
        rmfe_project_spec(p) == rmfe_project_flat(p),
{
    reveal_with_fuel(rmfe_project_prefix, 17);
    let b0 = (parity_u64_spec(p & 0x1u64) as u16) << 0u16;
    assert((0u16 | b0) == b0) by (bit_vector);
}

/// Checks one row `i` against all 16 basis vectors `j < 16` via pure constant bitvector evaluation.
proof fn lemma_rmfe_basis_row(ei: u64, i: u16, ej: u64, expected: u16)
    requires
        rmfe_project_flat(clmul_24_flat(ei, ej)) == expected,
    ensures
        rmfe_project_spec(clmul_24_spec(ei, ej)) == expected,
{
    lemma_clmul_24_eq_flat(ei, ej);
    lemma_rmfe_project_eq_flat(clmul_24_flat(ei, ej));
}

/// Checks `rmfe_project_flat(clmul_24_flat(ei, ej)) == expected` for one fixed row `i` and any `j < 16`.
proof fn lemma_rmfe_row_check(ei: u64, iu: u64, ju: u64, ej: u64)
    requires
        iu < 16u64,
        ju < 16u64,
        ei == rmfe_embed_const(iu as nat),
        ej == rmfe_embed_const(ju as nat),
        (iu == 0u64 && ei == 0x40c50bu64) ||
        (iu == 1u64 && ei == 0x7f79f2u64) ||
        (iu == 2u64 && ei == 0x4b4e0au64) ||
        (iu == 3u64 && ei == 0x72740cu64) ||
        (iu == 4u64 && ei == 0x5357dau64) ||
        (iu == 5u64 && ei == 0x1d1c9eu64) ||
        (iu == 6u64 && ei == 0x04be6eu64) ||
        (iu == 7u64 && ei == 0x785246u64) ||
        (iu == 8u64 && ei == 0x097cdcu64) ||
        (iu == 9u64 && ei == 0x109e7eu64) ||
        (iu == 10u64 && ei == 0x1f1454u64) ||
        (iu == 11u64 && ei == 0x213cfcu64) ||
        (iu == 12u64 && ei == 0x4cfcc8u64) ||
        (iu == 13u64 && ei == 0x775770u64) ||
        (iu == 14u64 && ei == 0x187386u64) ||
        (iu == 15u64 && ei == 0x818a16u64),
    ensures
        rmfe_project_flat(clmul_24_flat(ei, ej)) == (if iu == ju { 1u16 << (iu as u16) } else { 0u16 }),
{
    // Dispatch on `ju` (16 concrete cases) so each `by (bit_vector)` evaluates a single constant product!
    if ju == 0u64 {
        assert(ej == 0x40c50bu64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x40c50bu64)) == (if iu == 0u64 { 1u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 1u64 {
        assert(ej == 0x7f79f2u64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x7f79f2u64)) == (if iu == 1u64 { 2u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 2u64 {
        assert(ej == 0x4b4e0au64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x4b4e0au64)) == (if iu == 2u64 { 4u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 3u64 {
        assert(ej == 0x72740cu64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x72740cu64)) == (if iu == 3u64 { 8u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 4u64 {
        assert(ej == 0x5357dau64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x5357dau64)) == (if iu == 4u64 { 16u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 5u64 {
        assert(ej == 0x1d1c9eu64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x1d1c9eu64)) == (if iu == 5u64 { 32u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 6u64 {
        assert(ej == 0x04be6eu64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x04be6eu64)) == (if iu == 6u64 { 64u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 7u64 {
        assert(ej == 0x785246u64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x785246u64)) == (if iu == 7u64 { 128u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 8u64 {
        assert(ej == 0x097cdcu64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x097cdcu64)) == (if iu == 8u64 { 256u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 9u64 {
        assert(ej == 0x109e7eu64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x109e7eu64)) == (if iu == 9u64 { 512u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 10u64 {
        assert(ej == 0x1f1454u64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x1f1454u64)) == (if iu == 10u64 { 1024u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 11u64 {
        assert(ej == 0x213cfcu64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x213cfcu64)) == (if iu == 11u64 { 2048u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 12u64 {
        assert(ej == 0x4cfcc8u64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x4cfcc8u64)) == (if iu == 12u64 { 4096u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 13u64 {
        assert(ej == 0x775770u64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x775770u64)) == (if iu == 13u64 { 8192u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else if ju == 14u64 {
        assert(ej == 0x187386u64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x187386u64)) == (if iu == 14u64 { 16384u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    } else {
        assert(ju == 15u64 && ej == 0x818a16u64);
        assert(rmfe_project_flat(clmul_24_flat(ei, 0x818a16u64)) == (if iu == 15u64 { 32768u16 } else { 0u16 })) by (bit_vector)
            requires
                (iu == 0u64 && ei == 0x40c50bu64) || (iu == 1u64 && ei == 0x7f79f2u64) ||
                (iu == 2u64 && ei == 0x4b4e0au64) || (iu == 3u64 && ei == 0x72740cu64) ||
                (iu == 4u64 && ei == 0x5357dau64) || (iu == 5u64 && ei == 0x1d1c9eu64) ||
                (iu == 6u64 && ei == 0x04be6eu64) || (iu == 7u64 && ei == 0x785246u64) ||
                (iu == 8u64 && ei == 0x097cdcu64) || (iu == 9u64 && ei == 0x109e7eu64) ||
                (iu == 10u64 && ei == 0x1f1454u64) || (iu == 11u64 && ei == 0x213cfcu64) ||
                (iu == 12u64 && ei == 0x4cfcc8u64) || (iu == 13u64 && ei == 0x775770u64) ||
                (iu == 14u64 && ei == 0x187386u64) || (iu == 15u64 && ei == 0x818a16u64);
    }
    assert(
        (if iu == ju { 1u16 << (iu as u16) } else { 0u16 }) == (
            if iu != ju { 0u16 }
            else if ju == 0u64 { 1u16 } else if ju == 1u64 { 2u16 } else if ju == 2u64 { 4u16 }
            else if ju == 3u64 { 8u16 } else if ju == 4u64 { 16u16 } else if ju == 5u64 { 32u16 }
            else if ju == 6u64 { 64u16 } else if ju == 7u64 { 128u16 } else if ju == 8u64 { 256u16 }
            else if ju == 9u64 { 512u16 } else if ju == 10u64 { 1024u16 } else if ju == 11u64 { 2048u16 }
            else if ju == 12u64 { 4096u16 } else if ju == 13u64 { 8192u16 } else if ju == 14u64 { 16384u16 }
            else { 32768u16 }
        )
    ) by (bit_vector)
        requires iu < 16u64, ju < 16u64;
}

proof fn lemma_rmfe_basis_pair_bv(i: nat, j: nat)
    requires
        i < 16,
        j < 16,
    ensures
        rmfe_project_flat(clmul_24_flat(rmfe_embed_const(i), rmfe_embed_const(j))) ==
            (if i == j { 1u16 << (i as u16) } else { 0u16 }),
{
    lemma_rmfe_row_check(rmfe_embed_const(i), i as u64, j as u64, rmfe_embed_const(j));
}

proof fn lemma_rmfe_single_right(i: nat, b: u16, kb: nat)
    requires
        i < 16,
        kb <= 16,
    ensures
        rmfe_project_spec(clmul_24_spec(rmfe_embed_const(i), rmfe_embed_prefix(b, kb))) ==
            (if i < kb && ((b >> (i as u16)) & 1u16) == 1u16 { 1u16 << (i as u16) } else { 0u16 }),
    decreases kb,
{
    if kb == 0 {
        lemma_clmul_24_zero(rmfe_embed_const(i), 24);
        lemma_rmfe_project_zero();
    } else {
        let j = (kb - 1) as nat;
        lemma_rmfe_single_right(i, b, j);
        let bit = ((b >> (j as u16)) & 1u16) == 1u16;
        let term = if bit { rmfe_embed_const(j) } else { 0u64 };
        lemma_clmul_24_xor_right(rmfe_embed_const(i), rmfe_embed_prefix(b, j), term, 24);
        lemma_rmfe_project_xor(
            clmul_24_spec(rmfe_embed_const(i), rmfe_embed_prefix(b, j)),
            clmul_24_spec(rmfe_embed_const(i), term),
        );
        if bit {
            lemma_rmfe_basis_pair_bv(i, j);
            lemma_clmul_24_eq_flat(rmfe_embed_const(i), rmfe_embed_const(j));
            lemma_rmfe_project_eq_flat(clmul_24_flat(rmfe_embed_const(i), rmfe_embed_const(j)));
        } else {
            lemma_clmul_24_zero(rmfe_embed_const(i), 24);
            lemma_rmfe_project_zero();
        }
        let lhs = rmfe_project_spec(clmul_24_spec(rmfe_embed_const(i), rmfe_embed_prefix(b, j)));
        let rhs = rmfe_project_spec(clmul_24_spec(rmfe_embed_const(i), term));
        assert((0u16 ^ rhs) == rhs && (lhs ^ 0u16) == lhs) by (bit_vector);
    }
}

proof fn lemma_rmfe_prefix_and(a: u16, b: u16, ka: nat)
    requires
        ka <= 16,
    ensures
        rmfe_project_spec(clmul_24_spec(rmfe_embed_prefix(a, ka), rmfe_embed_spec(b))) ==
            (if ka == 16 { a & b } else { (a & b) & sub(1u16 << (ka as u16), 1u16) }),
    decreases ka,
{
    if ka == 0 {
        lemma_clmul_24_zero(rmfe_embed_spec(b), 24);
        lemma_rmfe_project_zero();
        assert(((a & b) & sub(1u16 << 0u16, 1u16)) == 0u16) by (bit_vector);
    } else {
        let i = (ka - 1) as nat;
        lemma_rmfe_prefix_and(a, b, i);
        let bit_a = ((a >> (i as u16)) & 1u16) == 1u16;
        let term = if bit_a { rmfe_embed_const(i) } else { 0u64 };
        lemma_clmul_24_xor_left(rmfe_embed_prefix(a, i), term, rmfe_embed_spec(b), 24);
        lemma_rmfe_project_xor(
            clmul_24_spec(rmfe_embed_prefix(a, i), rmfe_embed_spec(b)),
            clmul_24_spec(term, rmfe_embed_spec(b)),
        );
        if bit_a {
            lemma_rmfe_single_right(i, b, 16);
        } else {
            lemma_clmul_24_zero(rmfe_embed_spec(b), 24);
            lemma_rmfe_project_zero();
        }
        let iu = i as u16;
        let kau = ka as u16;
        let prev = (a & b) & sub(1u16 << iu, 1u16);
        let cur = if bit_a && ((b >> iu) & 1u16) == 1u16 { 1u16 << iu } else { 0u16 };
        let want = if kau == 16u16 { a & b } else { (a & b) & sub(1u16 << kau, 1u16) };
        assert((prev ^ cur) == want) by (bit_vector)
            requires
                iu < 16u16,
                kau == add(iu, 1u16),
                bit_a == (((a >> iu) & 1u16) == 1u16),
                prev == ((a & b) & sub(1u16 << iu, 1u16)),
                cur == (if bit_a && ((b >> iu) & 1u16) == 1u16 { 1u16 << iu } else { 0u16 }),
                want == (if kau == 16u16 { a & b } else { (a & b) & sub(1u16 << kau, 1u16) });
    }
}

/// UNIVERSAL RMFE THEOREM:
/// For ALL `a, b: u16` (all 2^32 pairs), multiplying their degree-<=23 binary polynomial
/// embeddings and projecting back yields their exact bitwise AND `a & b`!
pub proof fn lemma_rmfe_embed_project_and(a: u16, b: u16)
    ensures
        rmfe_project_spec(clmul_24_spec(rmfe_embed_spec(a), rmfe_embed_spec(b))) == (a & b),
{
    lemma_rmfe_prefix_and(a, b, 16);
}

// ============================================================================
// KeccakShape, `along`, `linear_transpose` + Universal Adjointness Theorem
// ============================================================================

/// A batch: `2^log_steps` permutations, a state committed every `depth` rounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakShape {
    pub log_steps: usize,
    pub depth: usize,
}

impl KeccakShape {
    pub open spec fn spec_view(&self) -> SpecKeccakShape {
        SpecKeccakShape {
            log_steps: self.log_steps as nat,
            depth: self.depth as nat,
        }
    }

    pub open spec fn wf(&self) -> bool {
        self.depth > 0 &&
        self.depth <= ROUNDS &&
        ROUNDS % self.depth == 0 &&
        self.log_steps >= PACK_BITS &&
        self.log_steps <= 30
    }

    pub open spec fn segments_spec(&self) -> nat {
        (ROUNDS as nat) / (self.depth as nat)
    }

    pub fn segments(&self) -> (out: usize)
        requires
            self.depth > 0,
            self.depth <= ROUNDS,
        ensures
            out == self.segments_spec(),
            1 <= out <= ROUNDS,
    {
        ROUNDS / self.depth
    }

    pub fn pack_bits(&self) -> (out: usize)
        requires
            self.log_steps >= PACK_BITS,
        ensures
            out == self.log_steps - PACK_BITS,
    {
        self.log_steps - PACK_BITS
    }

    /// The slot index of q_keccak: lane `l` of the state segment `m` starts from is slot `25 m + l`.
    pub fn slot_bits(&self) -> (out: usize)
        requires
            self.depth > 0,
            self.depth <= ROUNDS,
        ensures
            out as nat == log2_ceil_keccak_slots(*self),
            out as nat == spec_keccak_slot_bits(self.spec_view()),
            5 <= out <= 10,
            (STATE_LANES * self.segments_spec()) <= pow2(out as nat),
    {
        let total = (STATE_LANES * self.segments()) as u64;
        let bits = log2_ceil(total);
        proof {
            lemma_spec_log2_ceil_unique(total as nat, bits as nat);
            lemma_pow2_u64_shift(4);
            lemma_pow2_u64_shift(5);
            lemma_pow2_u64_shift(6);
            lemma_pow2_u64_shift(7);
            lemma_pow2_u64_shift(8);
            lemma_pow2_u64_shift(9);
            lemma_pow2_u64_shift(10);
            assert(
                (1u64 << 4u64) == 16u64 &&
                (1u64 << 5u64) == 32u64 &&
                (1u64 << 6u64) == 64u64 &&
                (1u64 << 7u64) == 128u64 &&
                (1u64 << 8u64) == 256u64 &&
                (1u64 << 9u64) == 512u64 &&
                (1u64 << 10u64) == 1024u64
            ) by (bit_vector);
            assert(25 <= total && total <= 600);
            if bits < 5 {
                lemma_pow2_mono(bits as nat, 4);
                assert(false);
            }
            if bits > 10 {
                lemma_pow2_mono(10, (bits - 1) as nat);
                assert(false);
            }
            // Match exact bucket in `log2_ceil_keccak_slots`:
            if total <= 32 {
                if bits > 5 { lemma_pow2_mono(5, (bits - 1) as nat); assert(false); }
            } else if total <= 64 {
                if bits <= 5 { lemma_pow2_mono(bits as nat, 5); assert(false); }
                if bits > 6 { lemma_pow2_mono(6, (bits - 1) as nat); assert(false); }
            } else if total <= 128 {
                if bits <= 6 { lemma_pow2_mono(bits as nat, 6); assert(false); }
                if bits > 7 { lemma_pow2_mono(7, (bits - 1) as nat); assert(false); }
            } else if total <= 256 {
                if bits <= 7 { lemma_pow2_mono(bits as nat, 7); assert(false); }
                if bits > 8 { lemma_pow2_mono(8, (bits - 1) as nat); assert(false); }
            } else if total <= 512 {
                if bits <= 8 { lemma_pow2_mono(bits as nat, 8); assert(false); }
                if bits > 9 { lemma_pow2_mono(9, (bits - 1) as nat); assert(false); }
            } else {
                if bits <= 9 { lemma_pow2_mono(bits as nat, 9); assert(false); }
            }
        }
        bits
    }
}

pub open spec fn along_spec(j: nat, k: nat) -> nat {
    let lane = j / 64;
    let z = j % 64;
    64 * (((lane % 5) + k) % 5 + 5 * (lane / 5)) + z
}

/// The position `k` columns along from `j`, in the same row and slice.
pub fn along(j: usize, k: usize) -> (out: usize)
    requires
        j < BITS,
        k <= 5,
    ensures
        out == along_spec(j as nat, k as nat),
        out < BITS,
        out % 64 == j % 64,
        out / 320 == j / 320,
{
    let lane = j / 64;
    let z = j % 64;
    64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z
}

/// Inverse property of `along`: moving `k` columns and then `5 - k` columns returns to `j`!
pub proof fn lemma_along_inverse(j: nat, k: nat)
    requires
        j < BITS,
        k <= 5,
    ensures
        along_spec(along_spec(j, k), (5 - k) as nat) == j,
{
    let lane = j / 64;
    let z = j % 64;
    let x = lane % 5;
    let y = lane / 5;
    let lane2 = (x + k) % 5 + 5 * y;
    assert(lane2 / 5 == y && lane2 % 5 == (x + k) % 5);
    assert(((x + k) % 5 + (5 - k)) % 5 == x);
}

// ============================================================================
// Pure algebraic specs of Keccak linear layer `L = PiRho ∘ Theta` and its transpose `L^T`
// ============================================================================

#[verifier::opaque]
pub open spec fn keccak_rho_spec(lane: nat) -> nat {
    if lane < 25 { KECCAK_RHO@[lane as int] as nat } else { 0 }
}

pub proof fn lemma_keccak_rho_props(lane: nat)
    requires
        lane < 25,
    ensures
        keccak_rho_spec(lane) == KECCAK_RHO@[lane as int] as nat,
        keccak_rho_spec(lane) < 64,
{
    reveal(keccak_rho_spec);
    lemma_keccak_pi_bijection(lane, lane);
}

pub open spec fn pirho_dest_spec(j: nat) -> nat {
    let lane = j / 64;
    let z = j % 64;
    64 * keccak_pi_spec(lane) + (z + keccak_rho_spec(lane)) % 64
}

pub open spec fn pirho_src_spec(dst: nat) -> nat {
    let d_lane = dst / 64;
    let d_z = dst % 64;
    let s_lane = keccak_pi_inv_spec(d_lane);
    let r = keccak_rho_spec(s_lane) % 64;
    let s_z = ((d_z + 64 - r) % 64) as nat;
    64 * s_lane + s_z
}

proof fn lemma_div_mod_64(a: nat, b: nat, r: nat)
    requires
        a < 25,
        b < 64,
        r < 64,
    ensures
        (64 * a + b) < 1600,
        (64 * a + b) / 64 == a,
        (64 * a + b) % 64 == b,
        (((b + r) % 64) + 64 - r) % 64 == b,
        ((((b + 64 - r) % 64) + r) % 64) == b,
{
    let au = a as u64;
    let bu = b as u64;
    let ru = r as u64;
    assert(
        add(mul(64u64, au), bu) < 1600u64 &&
        add(mul(64u64, au), bu) / 64u64 == au &&
        add(mul(64u64, au), bu) % 64u64 == bu &&
        sub(add(add(bu, ru) % 64u64, 64u64), ru) % 64u64 == bu &&
        add(sub(add(bu, 64u64), ru) % 64u64, ru) % 64u64 == bu
    ) by (bit_vector)
        requires au < 25u64, bu < 64u64, ru < 64u64;
}

pub proof fn lemma_pirho_bijection(j: nat)
    requires
        j < BITS,
    ensures
        pirho_dest_spec(j) < BITS,
        pirho_src_spec(j) < BITS,
        pirho_src_spec(pirho_dest_spec(j)) == j,
        pirho_dest_spec(pirho_src_spec(j)) == j,
{
    let lane = j / 64;
    let z = j % 64;
    assert(lane < 25 && z < 64 && 64 * lane + z == j);
    lemma_keccak_pi_bijection(lane, lane);
    lemma_keccak_rho_props(lane);
    let dl = keccak_pi_spec(lane);
    let r = keccak_rho_spec(lane);
    let dz = (z + r) % 64;
    lemma_div_mod_64(dl, dz, r);
    lemma_div_mod_64(dl, z, r);
    let dst = pirho_dest_spec(j);
    assert(dst == 64 * dl + dz);
    assert(dst / 64 == dl && dst % 64 == dz);
    assert(keccak_pi_inv_spec(dl) == lane);
    assert(r % 64 == r);
    assert(pirho_src_spec(dst) == 64 * lane + z);

    let sl = keccak_pi_inv_spec(lane);
    lemma_keccak_pi_bijection(sl, lane);
    lemma_keccak_rho_props(sl);
    let rs = keccak_rho_spec(sl);
    assert(rs % 64 == rs);
    let sz = ((z + 64 - rs) % 64) as nat;
    lemma_div_mod_64(sl, sz, rs);
    lemma_div_mod_64(sl, z, rs);
    let src = pirho_src_spec(j);
    assert(src == 64 * sl + sz);
    assert(src / 64 == sl && src % 64 == sz);
    assert(keccak_pi_spec(sl) == lane);
    assert(pirho_dest_spec(src) == 64 * lane + z);
}

/// Column parity `col_sum(v)[x, z] = sum_{y < 5} v[64 * (x + 5*y) + z]` over `E`.
pub open spec fn col_sum_spec(v: Seq<E>, x: nat, z: nat) -> E {
    e_sum_spec(Seq::new(5, |y: int| v[64 * (x as int + 5 * y) + z as int]))
}

/// Forward `Theta` over `E`: `Theta(a)[64*(x+5y)+z] = a[64*(x+5y)+z] + C[(x+4)%5, z] + C[(x+1)%5, (z+63)%64]`.
pub open spec fn theta_forward_spec(a: Seq<E>) -> Seq<E> {
    Seq::new(BITS as nat, |j: int| {
        let x = ((j / 64) % 5) as nat;
        let z = (j % 64) as nat;
        e_add_spec(
            e_add_spec(a[j], col_sum_spec(a, (x + 4) % 5, z)),
            col_sum_spec(a, (x + 1) % 5, (z + 63) % 64),
        )
    })
}

/// Forward `L = PiRho ∘ Theta` over `E`: `L(a)[dst] = Theta(a)[pirho_src(dst)]`.
pub open spec fn linear_forward_spec(a: Seq<E>) -> Seq<E> {
    let t = theta_forward_spec(a);
    Seq::new(BITS as nat, |dst: int| t[pirho_src_spec(dst as nat) as int])
}

/// Transpose `PiRho^T(w)[j] = w[pirho_dest(j)]`.
pub open spec fn pirho_transpose_spec(w: Seq<E>) -> Seq<E> {
    Seq::new(BITS as nat, |j: int| w[pirho_dest_spec(j as nat) as int])
}

/// Transpose `L^T(w)` matching `linear_transpose`: `Theta^T(PiRho^T(w))`.
pub open spec fn linear_transpose_spec(w: Seq<E>) -> Seq<E> {
    let g = pirho_transpose_spec(w);
    Seq::new(BITS as nat, |j: int| {
        let x = ((j / 64) % 5) as nat;
        let z = (j % 64) as nat;
        e_add_spec(
            e_add_spec(g[j], col_sum_spec(g, (x + 1) % 5, z)),
            col_sum_spec(g, (x + 4) % 5, (z + 1) % 64),
        )
    })
}

/// Rotating a sequence of length `n` by `shift` preserves `e_sum_spec`.
proof fn lemma_e_sum_rotate(s: Seq<E>, shift: nat)
    requires
        s.len() > 0,
        shift < s.len(),
    ensures
        e_sum_spec(s) == e_sum_spec(Seq::new(s.len(), |i: int| s[((i + shift as int) % (s.len() as int))])),
{
    let n = s.len() as int;
    let rot = Seq::new(s.len(), |i: int| s[(i + shift as int) % n]);
    let p1 = s.subrange(0, shift as int);
    let p2 = s.subrange(shift as int, n);
    let cat = p2 + p1;
    assert(s =~= p1 + p2);
    assert forall|i: int| 0 <= i < n implies rot[i] == cat[i] by {
        if i < n - (shift as int) {
            vstd::arithmetic::div_mod::lemma_small_mod((i + shift as int) as nat, n as nat);
            assert((i + shift as int) % n == i + shift as int);
        } else {
            let rem = i + (shift as int) - n;
            vstd::arithmetic::div_mod::lemma_small_mod(rem as nat, n as nat);
            vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(rem, n);
            assert((rem + n) % n == rem);
            assert((i + shift as int) % n == rem);
        }
    };
    assert(rot =~= cat);
    crate::multilinear::lemma_e_sum_concat(p1, p2);
    crate::multilinear::lemma_e_sum_concat(p2, p1);
    lemma_e_add_comm(e_sum_spec(p1), e_sum_spec(p2));
}

proof fn lemma_e_sum_5_shift(f: spec_fn(int) -> E, shift: int)
    requires
        0 <= shift < 5,
    ensures
        e_sum_spec(Seq::new(5, |x: int| f(x))) ==
            e_sum_spec(Seq::new(5, |x: int| f((x + shift) % 5))),
{
    let s1 = Seq::new(5, |x: int| f(x));
    lemma_e_sum_rotate(s1, shift as nat);
    let rot = Seq::new(5, |i: int| s1[(i + shift) % 5]);
    assert(rot =~= Seq::new(5, |x: int| f((x + shift) % 5)));
}

/// Grouping a flat 1600-element sum into `sum_{lane < 25} sum_{z < 64} f(64*lane + z)`.
proof fn lemma_e_sum_1600_to_25x64(s: Seq<E>, lanes: nat)
    requires
        s.len() == BITS,
        lanes <= STATE_LANES,
    ensures
        e_sum_spec(s.subrange(0, (64 * lanes) as int)) ==
            e_sum_spec(Seq::new(lanes, |l: int| e_sum_spec(Seq::new(64, |z: int| s[64 * l + z])))),
    decreases lanes,
{
    if lanes == 0 {
        assert(s.subrange(0, 0) =~= Seq::<E>::empty());
    } else {
        let l1 = (lanes - 1) as nat;
        lemma_e_sum_1600_to_25x64(s, l1);
        let prev = s.subrange(0, (64 * l1) as int);
        let blk = Seq::new(64, |z: int| s[64 * (l1 as int) + z]);
        assert(s.subrange(0, (64 * lanes) as int) =~= prev + blk);
        crate::multilinear::lemma_e_sum_concat(prev, blk);
        let outer = Seq::new(lanes, |l: int| e_sum_spec(Seq::new(64, |z: int| s[64 * l + z])));
        assert(outer.drop_last() =~= Seq::new(l1, |l: int| e_sum_spec(Seq::new(64, |z: int| s[64 * l + z]))));
    }
}

/// Splitting a 25-element sum over `lane = x + 5*y` into `sum_{x < 5} sum_{y < 5} f(x + 5*y)`.
proof fn lemma_e_sum_25_to_5x5(f: spec_fn(int) -> E)
    ensures
        e_sum_spec(Seq::new(25, |l: int| f(l))) ==
            e_sum_spec(Seq::new(5, |x: int| e_sum_spec(Seq::new(5, |y: int| f(x + 5 * y))))),
{
    let by_y = Seq::new(5, |y: int| e_sum_spec(Seq::new(5, |x: int| f(x + 5 * y))));
    // First split 0..25 into 5 rows of 5 (`y = 0..5`, `x = 0..5`):
    let flat = Seq::new(25, |l: int| f(l));
    assert(flat.subrange(0, 5) =~= Seq::new(5, |x: int| f(x + 5 * 0)));
    assert(flat.subrange(5, 10) =~= Seq::new(5, |x: int| f(x + 5 * 1)));
    assert(flat.subrange(10, 15) =~= Seq::new(5, |x: int| f(x + 5 * 2)));
    assert(flat.subrange(15, 20) =~= Seq::new(5, |x: int| f(x + 5 * 3)));
    assert(flat.subrange(20, 25) =~= Seq::new(5, |x: int| f(x + 5 * 4)));
    assert(flat.subrange(0, 10) =~= flat.subrange(0, 5) + flat.subrange(5, 10));
    assert(flat.subrange(0, 15) =~= flat.subrange(0, 10) + flat.subrange(10, 15));
    assert(flat.subrange(0, 20) =~= flat.subrange(0, 15) + flat.subrange(15, 20));
    assert(flat =~= flat.subrange(0, 20) + flat.subrange(20, 25));
    crate::multilinear::lemma_e_sum_concat(flat.subrange(0, 5), flat.subrange(5, 10));
    crate::multilinear::lemma_e_sum_concat(flat.subrange(0, 10), flat.subrange(10, 15));
    crate::multilinear::lemma_e_sum_concat(flat.subrange(0, 15), flat.subrange(15, 20));
    crate::multilinear::lemma_e_sum_concat(flat.subrange(0, 20), flat.subrange(20, 25));
    reveal_with_fuel(e_sum_spec, 6);
    lemma_e_add_comm(e_zero(), e_sum_spec(flat.subrange(0, 5)));
    lemma_e_add_zero(e_sum_spec(flat.subrange(0, 5)));
    assert(e_sum_spec(flat) == e_sum_spec(by_y));
    // Now swap the 5x5 double sum!
    lemma_e_sum_swap(5, 5, |y: int, x: int| f(x + 5 * y));
}

/// Sums over the 25 lanes are invariant under the `KECCAK_PI` permutation!
proof fn lemma_e_sum_25_keccak_pi(f: spec_fn(int) -> E)
    ensures
        e_sum_spec(Seq::new(25, |l: int| f(l))) ==
            e_sum_spec(Seq::new(25, |l: int| f(keccak_pi_spec(l as nat) as int))),
{
    let s1 = Seq::new(25, |l: int| f(l));
    let s2 = Seq::new(25, |l: int| f(keccak_pi_spec(l as nat) as int));
    let perm = |l: int| keccak_pi_spec(l as nat) as int;
    let inv = |l: int| keccak_pi_inv_spec(l as nat) as int;
    assert forall|i: int| 0 <= i < 25 implies is_perm_entry(s1, s2, perm, inv, i) by {
        lemma_keccak_pi_bijection(i as nat, i as nat);
    };
    lemma_e_sum_perm_general(s1, s2, perm, inv);
}

pub open spec fn is_perm_entry(s1: Seq<E>, s2: Seq<E>, perm: spec_fn(int) -> int, inv: spec_fn(int) -> int, i: int) -> bool {
    0 <= perm(i) < s1.len() &&
    0 <= inv(i) < s1.len() &&
    inv(perm(i)) == i &&
    perm(inv(i)) == i &&
    s2[i] == s1[perm(i)]
}

proof fn lemma_e_sum_remove_at(s: Seq<E>, idx: int)
    requires
        0 <= idx < s.len(),
    ensures
        e_sum_spec(s) == e_add_spec(s[idx], e_sum_spec(s.subrange(0, idx) + s.subrange(idx + 1, s.len() as int))),
{
    let left = s.subrange(0, idx);
    let mid = seq![s[idx]];
    let right = s.subrange(idx + 1, s.len() as int);
    assert(s =~= (left + mid) + right);
    crate::multilinear::lemma_e_sum_concat(left, mid);
    crate::multilinear::lemma_e_sum_concat(left + mid, right);
    crate::multilinear::lemma_e_sum_concat(left, right);
    reveal_with_fuel(e_sum_spec, 2);
    lemma_e_add_comm(e_zero(), s[idx]);
    lemma_e_add_zero(s[idx]);
    lemma_e_add_comm(e_sum_spec(left), s[idx]);
    lemma_e_add_assoc(s[idx], e_sum_spec(left), e_sum_spec(right));
}

proof fn lemma_e_sum_perm_general(s1: Seq<E>, s2: Seq<E>, perm: spec_fn(int) -> int, inv: spec_fn(int) -> int)
    requires
        s1.len() == s2.len(),
        forall|i: int| 0 <= i < s1.len() ==> #[trigger] is_perm_entry(s1, s2, perm, inv, i),
    ensures
        e_sum_spec(s1) == e_sum_spec(s2),
    decreases s1.len(),
{
    let n = s1.len() as int;
    if n == 0 {
        assert(s1 =~= Seq::<E>::empty() && s2 =~= Seq::<E>::empty());
    } else {
        assert(is_perm_entry(s1, s2, perm, inv, 0));
        let p0 = perm(0);
        lemma_e_sum_remove_at(s1, p0);
        lemma_e_sum_remove_at(s2, 0);
        let r1 = s1.subrange(0, p0) + s1.subrange(p0 + 1, n);
        let r2 = s2.subrange(1, n);
        assert(s2.subrange(0, 0) + r2 =~= r2);
        let perm2 = |i: int| {
            let q = perm(i + 1);
            if q < p0 { q } else { q - 1 }
        };
        let inv2 = |j: int| {
            let orig = if j < p0 { j } else { j + 1 };
            inv(orig) - 1
        };
        assert forall|i: int| 0 <= i < n - 1 implies #[trigger] is_perm_entry(r1, r2, perm2, inv2, i) by {
            assert(is_perm_entry(s1, s2, perm, inv, i + 1));
            let q = perm(i + 1);
            assert(q != p0) by {
                if q == p0 {
                    assert(inv(q) == inv(p0));
                }
            };
            let orig = if i < p0 { i } else { i + 1 };
            assert(0 <= orig < n && orig != p0);
            assert(is_perm_entry(s1, s2, perm, inv, orig));
            assert(inv(orig) != 0) by {
                if inv(orig) == 0 {
                    assert(orig == perm(0) == p0);
                }
            };
        };
        lemma_e_sum_perm_general(r1, r2, perm2, inv2);
    }
}

/// Per-lane equality for `PiRho` adjointness: lane `sl` of `p_rhs` equals lane `KECCAK_PI[sl]`
/// of `p_lhs` rotated by `KECCAK_RHO[sl]`.
proof fn lemma_pirho_lane_eq(w: Seq<E>, b: Seq<E>, p_lhs: Seq<E>, p_rhs: Seq<E>, sl: int)
    requires
        w.len() == BITS,
        b.len() == BITS,
        0 <= sl < 25,
        p_lhs == Seq::new(BITS as nat, |dst: int| e_mul_spec(w[dst], b[pirho_src_spec(dst as nat) as int])),
        p_rhs == Seq::new(BITS as nat, |j: int| e_mul_spec(w[pirho_dest_spec(j as nat) as int], b[j])),
    ensures
        e_sum_spec(Seq::new(64, |sz: int| p_rhs[64 * sl + sz])) ==
            e_sum_spec(Seq::new(64, |dz: int| p_lhs[64 * (keccak_pi_spec(sl as nat) as int) + dz])),
{
    lemma_keccak_pi_bijection(sl as nat, sl as nat);
    lemma_keccak_rho_props(sl as nat);
    let dl = keccak_pi_spec(sl as nat) as int;
    let r = keccak_rho_spec(sl as nat);
    let s_lhs_lane = Seq::new(64, |dz: int| p_lhs[64 * dl + dz]);
    lemma_e_sum_rotate(s_lhs_lane, r);
    let rot = Seq::new(64, |sz: int| s_lhs_lane[(sz + r as int) % 64]);
    let s_rhs_lane = Seq::new(64, |sz: int| p_rhs[64 * sl + sz]);
    assert forall|sz: int| 0 <= sz < 64 implies s_rhs_lane[sz] == rot[sz] by {
        let j = (64 * sl + sz) as nat;
        assert(j / 64 == sl as nat && j % 64 == sz as nat);
        lemma_pirho_bijection(j);
        let dz = (sz + r as int) % 64;
        let dst = (64 * dl + dz) as nat;
        assert(dst / 64 == dl as nat && dst % 64 == dz as nat);
        assert(pirho_dest_spec(j) == dst);
        assert(pirho_src_spec(dst) == j);
    };
    assert(s_rhs_lane =~= rot);
}

/// Adjointness of `PiRho`: `<w, PiRho(b)> == <PiRho^T(w), b>` for ALL `w, b` of length `BITS`.
proof fn lemma_pirho_adjoint(w: Seq<E>, b: Seq<E>)
    requires
        w.len() == BITS,
        b.len() == BITS,
    ensures
        dot_spec(w, Seq::new(BITS as nat, |dst: int| b[pirho_src_spec(dst as nat) as int])) ==
            dot_spec(pirho_transpose_spec(w), b),
{
    let fwd = Seq::new(BITS as nat, |dst: int| b[pirho_src_spec(dst as nat) as int]);
    let tr = pirho_transpose_spec(w);
    lemma_dot_eq_sum(w, fwd);
    lemma_dot_eq_sum(tr, b);
    let p_lhs = Seq::new(BITS as nat, |dst: int| e_mul_spec(w[dst], b[pirho_src_spec(dst as nat) as int]));
    let p_rhs = Seq::new(BITS as nat, |j: int| e_mul_spec(w[pirho_dest_spec(j as nat) as int], b[j]));
    assert(Seq::new(BITS as nat, |dst: int| e_mul_spec(w[dst], fwd[dst])) =~= p_lhs);
    assert(Seq::new(BITS as nat, |j: int| e_mul_spec(tr[j], b[j])) =~= p_rhs);
    lemma_e_sum_1600_to_25x64(p_lhs, 25);
    lemma_e_sum_1600_to_25x64(p_rhs, 25);
    assert(p_lhs.subrange(0, BITS as int) =~= p_lhs);
    assert(p_rhs.subrange(0, BITS as int) =~= p_rhs);

    let lane_sum_lhs = |dl: int| e_sum_spec(Seq::new(64, |dz: int| p_lhs[64 * dl + dz]));
    let lane_sum_rhs = |sl: int| e_sum_spec(Seq::new(64, |sz: int| p_rhs[64 * sl + sz]));
    let seq_lhs = Seq::new(25, |dl: int| lane_sum_lhs(dl));
    let seq_rhs = Seq::new(25, |sl: int| lane_sum_rhs(sl));
    let seq_lhs_pi = Seq::new(25, |sl: int| lane_sum_lhs(keccak_pi_spec(sl as nat) as int));
    assert(Seq::new(25, |l: int| e_sum_spec(Seq::new(64, |z: int| p_lhs[64 * l + z]))) =~= seq_lhs);
    assert(Seq::new(25, |l: int| e_sum_spec(Seq::new(64, |z: int| p_rhs[64 * l + z]))) =~= seq_rhs);
    assert forall|sl: int| 0 <= sl < 25 implies seq_rhs[sl] == seq_lhs_pi[sl] by {
        lemma_pirho_lane_eq(w, b, p_lhs, p_rhs, sl);
    };
    assert(seq_rhs =~= seq_lhs_pi);
    lemma_e_sum_25_keccak_pi(lane_sum_lhs);
}

/// Helper: `sum_{x < 5, z < 64, y < 5} g[x, y, z] * term(x, z) == sum_{x < 5, z < 64} col_sum(g, x, z) * term(x, z)`.
proof fn lemma_factor_col_sum(g: Seq<E>, term: spec_fn(int, int) -> E)
    requires
        g.len() == BITS,
    ensures
        e_sum_spec(Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], term((j / 64) % 5, j % 64)))) ==
            e_sum_spec(Seq::new(5, |x: int| e_sum_spec(Seq::new(64, |z: int|
                e_mul_spec(col_sum_spec(g, x as nat, z as nat), term(x, z))
            )))),
{
    let flat = Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], term((j / 64) % 5, j % 64)));
    lemma_e_sum_1600_to_25x64(flat, 25);
    assert(flat.subrange(0, BITS as int) =~= flat);
    let lane_fn = |l: int| e_sum_spec(Seq::new(64, |z: int| flat[64 * l + z]));
    assert(Seq::new(25, |l: int| e_sum_spec(Seq::new(64, |z: int| flat[64 * l + z]))) =~= Seq::new(25, |l: int| lane_fn(l)));
    lemma_e_sum_25_to_5x5(lane_fn);
    let outer1 = Seq::new(5, |x: int| e_sum_spec(Seq::new(5, |y: int| lane_fn(x + 5 * y))));
    let outer2 = Seq::new(5, |x: int| e_sum_spec(Seq::new(64, |z: int|
        e_mul_spec(col_sum_spec(g, x as nat, z as nat), term(x, z))
    )));
    assert forall|x: int| 0 <= x < 5 implies outer1[x] == outer2[x] by {
        let cell = |y: int, z: int| e_mul_spec(g[64 * (x + 5 * y) + z], term(x, z));
        let seq_y1 = Seq::new(5, |y: int| lane_fn(x + 5 * y));
        let seq_y2 = Seq::new(5, |y: int| e_sum_spec(Seq::new(64, |z: int| cell(y, z))));
        assert forall|y: int| 0 <= y < 5 implies seq_y1[y] == seq_y2[y] by {
            let s_flat = Seq::new(64, |z: int| flat[64 * (x + 5 * y) + z]);
            let s_cell = Seq::new(64, |z: int| cell(y, z));
            assert forall|z: int| 0 <= z < 64 implies s_flat[z] == s_cell[z] by {
                let j = 64 * (x + 5 * y) + z;
                assert(j / 64 == x + 5 * y && (j / 64) % 5 == x && j % 64 == z);
            };
            assert(s_flat =~= s_cell);
        };
        assert(seq_y1 =~= seq_y2);
        lemma_e_sum_swap(5, 64, cell);
        let seq_z1 = Seq::new(64, |z: int| e_sum_spec(Seq::new(5, |y: int| cell(y, z))));
        let seq_z2 = Seq::new(64, |z: int| e_mul_spec(col_sum_spec(g, x as nat, z as nat), term(x, z)));
        assert forall|z: int| 0 <= z < 64 implies seq_z1[z] == seq_z2[z] by {
            let col = Seq::new(5, |y: int| g[64 * (x + 5 * y) + z]);
            lemma_e_sum_scale_right(col, term(x, z));
            assert(Seq::new(5, |y: int| e_mul_spec(col[y], term(x, z))) =~= Seq::new(5, |y: int| cell(y, z)));
        };
        assert(seq_z1 =~= seq_z2);
    };
    assert(outer1 =~= outer2);
}

proof fn lemma_theta_term1_eq(g: Seq<E>, a: Seq<E>)
    requires
        g.len() == BITS,
        a.len() == BITS,
    ensures
        e_sum_spec(Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], col_sum_spec(a, (((j / 64) % 5) + 4) as nat % 5, (j % 64) as nat)))) ==
            e_sum_spec(Seq::new(BITS as nat, |j: int| e_mul_spec(a[j], col_sum_spec(g, (((j / 64) % 5) + 1) as nat % 5, (j % 64) as nat)))),
{
    let l1 = Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], col_sum_spec(a, (((j / 64) % 5) + 4) as nat % 5, (j % 64) as nat)));
    let r1 = Seq::new(BITS as nat, |j: int| e_mul_spec(a[j], col_sum_spec(g, (((j / 64) % 5) + 1) as nat % 5, (j % 64) as nat)));
    let t1_l = |x: int, z: int| col_sum_spec(a, ((x + 4) % 5) as nat, z as nat);
    let t1_r = |x: int, z: int| col_sum_spec(g, ((x + 1) % 5) as nat, z as nat);
    assert(l1 =~= Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], t1_l((j / 64) % 5, j % 64))));
    assert(r1 =~= Seq::new(BITS as nat, |j: int| e_mul_spec(a[j], t1_r((j / 64) % 5, j % 64))));
    lemma_factor_col_sum(g, t1_l);
    lemma_factor_col_sum(a, t1_r);
    let f1_l = |x: int| e_sum_spec(Seq::new(64, |z: int| e_mul_spec(col_sum_spec(g, x as nat, z as nat), t1_l(x, z))));
    let f1_r = |x: int| e_sum_spec(Seq::new(64, |z: int| e_mul_spec(col_sum_spec(a, x as nat, z as nat), t1_r(x, z))));
    assert(Seq::new(5, |x: int| e_sum_spec(Seq::new(64, |z: int| e_mul_spec(col_sum_spec(g, x as nat, z as nat), t1_l(x, z))))) =~= Seq::new(5, |x: int| f1_l(x)));
    assert(Seq::new(5, |x: int| e_sum_spec(Seq::new(64, |z: int| e_mul_spec(col_sum_spec(a, x as nat, z as nat), t1_r(x, z))))) =~= Seq::new(5, |x: int| f1_r(x)));
    let seq1_r = Seq::new(5, |x: int| f1_r(x));
    let seq1_l = Seq::new(5, |x: int| f1_l((x + 1) % 5));
    assert forall|x: int| 0 <= x < 5 implies seq1_r[x] == seq1_l[x] by {
        let x1 = (x + 1) % 5;
        assert(((x1 + 4) % 5) == x);
        let sz_r = Seq::new(64, |z: int| e_mul_spec(col_sum_spec(a, x as nat, z as nat), t1_r(x, z)));
        let sz_l = Seq::new(64, |z: int| e_mul_spec(col_sum_spec(g, x1 as nat, z as nat), t1_l(x1, z)));
        assert forall|z: int| 0 <= z < 64 implies sz_r[z] == sz_l[z] by {
            lemma_e_mul_comm(col_sum_spec(a, x as nat, z as nat), col_sum_spec(g, x1 as nat, z as nat));
        };
        assert(sz_r =~= sz_l);
    };
    assert(seq1_r =~= seq1_l);
    lemma_e_sum_5_shift(f1_l, 1);
}

proof fn lemma_theta_term2_eq(g: Seq<E>, a: Seq<E>)
    requires
        g.len() == BITS,
        a.len() == BITS,
    ensures
        e_sum_spec(Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], col_sum_spec(a, (((j / 64) % 5) + 1) as nat % 5, ((j % 64) + 63) as nat % 64)))) ==
            e_sum_spec(Seq::new(BITS as nat, |j: int| e_mul_spec(a[j], col_sum_spec(g, (((j / 64) % 5) + 4) as nat % 5, ((j % 64) + 1) as nat % 64)))),
{
    let l2 = Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], col_sum_spec(a, (((j / 64) % 5) + 1) as nat % 5, ((j % 64) + 63) as nat % 64)));
    let r2 = Seq::new(BITS as nat, |j: int| e_mul_spec(a[j], col_sum_spec(g, (((j / 64) % 5) + 4) as nat % 5, ((j % 64) + 1) as nat % 64)));
    let t2_l = |x: int, z: int| col_sum_spec(a, ((x + 1) % 5) as nat, ((z + 63) % 64) as nat);
    let t2_r = |x: int, z: int| col_sum_spec(g, ((x + 4) % 5) as nat, ((z + 1) % 64) as nat);
    assert(l2 =~= Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], t2_l((j / 64) % 5, j % 64))));
    assert(r2 =~= Seq::new(BITS as nat, |j: int| e_mul_spec(a[j], t2_r((j / 64) % 5, j % 64))));
    lemma_factor_col_sum(g, t2_l);
    lemma_factor_col_sum(a, t2_r);
    let f2_l = |x: int| e_sum_spec(Seq::new(64, |z: int| e_mul_spec(col_sum_spec(g, x as nat, z as nat), t2_l(x, z))));
    let f2_r = |x: int| e_sum_spec(Seq::new(64, |z: int| e_mul_spec(col_sum_spec(a, x as nat, z as nat), t2_r(x, z))));
    assert(Seq::new(5, |x: int| e_sum_spec(Seq::new(64, |z: int| e_mul_spec(col_sum_spec(g, x as nat, z as nat), t2_l(x, z))))) =~= Seq::new(5, |x: int| f2_l(x)));
    assert(Seq::new(5, |x: int| e_sum_spec(Seq::new(64, |z: int| e_mul_spec(col_sum_spec(a, x as nat, z as nat), t2_r(x, z))))) =~= Seq::new(5, |x: int| f2_r(x)));
    let seq2_r = Seq::new(5, |x: int| f2_r(x));
    let seq2_l = Seq::new(5, |x: int| f2_l((x + 4) % 5));
    assert forall|x: int| 0 <= x < 5 implies seq2_r[x] == seq2_l[x] by {
        let x4 = (x + 4) % 5;
        assert(((x4 + 1) % 5) == x);
        let sl = Seq::new(64, |z: int| e_mul_spec(col_sum_spec(g, x4 as nat, z as nat), t2_l(x4, z)));
        lemma_e_sum_rotate(sl, 1);
        let sr = Seq::new(64, |z: int| e_mul_spec(col_sum_spec(a, x as nat, z as nat), t2_r(x, z)));
        let rot = Seq::new(64, |z: int| sl[(z + 1) % 64]);
        assert forall|z: int| 0 <= z < 64 implies sr[z] == rot[z] by {
            let z1 = (z + 1) % 64;
            assert(((z1 + 63) % 64) == z);
            lemma_e_mul_comm(col_sum_spec(a, x as nat, z as nat), col_sum_spec(g, x4 as nat, z1 as nat));
        };
        assert(sr =~= rot);
    };
    assert(seq2_r =~= seq2_l);
    lemma_e_sum_5_shift(f2_l, 4);
}

/// Adjointness of `Theta`: `<g, Theta(a)> == <Theta^T(g), a>` for ALL `g, a` of length `BITS`.
proof fn lemma_theta_adjoint(g: Seq<E>, a: Seq<E>)
    requires
        g.len() == BITS,
        a.len() == BITS,
    ensures
        dot_spec(g, theta_forward_spec(a)) ==
            dot_spec(
                Seq::new(BITS as nat, |j: int| {
                    let x = ((j / 64) % 5) as nat;
                    let z = (j % 64) as nat;
                    e_add_spec(
                        e_add_spec(g[j], col_sum_spec(g, (x + 1) % 5, z)),
                        col_sum_spec(g, (x + 4) % 5, (z + 1) % 64),
                    )
                }),
                a,
            ),
{
    let tf = theta_forward_spec(a);
    let tt = Seq::new(BITS as nat, |j: int| {
        let x = ((j / 64) % 5) as nat;
        let z = (j % 64) as nat;
        e_add_spec(
            e_add_spec(g[j], col_sum_spec(g, (x + 1) % 5, z)),
            col_sum_spec(g, (x + 4) % 5, (z + 1) % 64),
        )
    });
    lemma_dot_eq_sum(g, tf);
    lemma_dot_eq_sum(tt, a);

    // Decompose LHS `<g, Theta(a)>` into `s0 + s1 + s2`:
    let l0 = Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], a[j]));
    let l1 = Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], col_sum_spec(a, (((j / 64) % 5) + 4) as nat % 5, (j % 64) as nat)));
    let l2 = Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], col_sum_spec(a, (((j / 64) % 5) + 1) as nat % 5, ((j % 64) + 63) as nat % 64)));
    let l01 = Seq::new(BITS as nat, |j: int| e_add_spec(l0[j], l1[j]));
    let l_all = Seq::new(BITS as nat, |j: int| e_mul_spec(g[j], tf[j]));
    assert forall|j: int| 0 <= j < BITS implies l_all[j] == e_add_spec(l01[j], l2[j]) by {
        let x = ((j / 64) % 5) as nat;
        let z = (j % 64) as nat;
        let c1 = col_sum_spec(a, (x + 4) % 5, z);
        let c2 = col_sum_spec(a, (x + 1) % 5, (z + 63) % 64);
        lemma_e_mul_distrib_right(g[j], e_add_spec(a[j], c1), c2);
        lemma_e_mul_distrib_right(g[j], a[j], c1);
    };
    assert(l_all =~= Seq::new(BITS as nat, |j: int| e_add_spec(l01[j], l2[j])));
    lemma_e_sum_add_pointwise(l01, l2);
    lemma_e_sum_add_pointwise(l0, l1);

    // Decompose RHS `<Theta^T(g), a>` into `r0 + r1 + r2`:
    let r1 = Seq::new(BITS as nat, |j: int| e_mul_spec(a[j], col_sum_spec(g, (((j / 64) % 5) + 1) as nat % 5, (j % 64) as nat)));
    let r2 = Seq::new(BITS as nat, |j: int| e_mul_spec(a[j], col_sum_spec(g, (((j / 64) % 5) + 4) as nat % 5, ((j % 64) + 1) as nat % 64)));
    let r01 = Seq::new(BITS as nat, |j: int| e_add_spec(l0[j], r1[j]));
    let r_all = Seq::new(BITS as nat, |j: int| e_mul_spec(tt[j], a[j]));
    assert forall|j: int| 0 <= j < BITS implies r_all[j] == e_add_spec(r01[j], r2[j]) by {
        let x = ((j / 64) % 5) as nat;
        let z = (j % 64) as nat;
        let d1 = col_sum_spec(g, (x + 1) % 5, z);
        let d2 = col_sum_spec(g, (x + 4) % 5, (z + 1) % 64);
        lemma_e_mul_distrib_left(e_add_spec(g[j], d1), d2, a[j]);
        lemma_e_mul_distrib_left(g[j], d1, a[j]);
        lemma_e_mul_comm(d1, a[j]);
        lemma_e_mul_comm(d2, a[j]);
    };
    assert(r_all =~= Seq::new(BITS as nat, |j: int| e_add_spec(r01[j], r2[j])));
    lemma_e_sum_add_pointwise(r01, r2);
    lemma_e_sum_add_pointwise(l0, r1);

    lemma_theta_term1_eq(g, a);
    lemma_theta_term2_eq(g, a);
}

/// UNIVERSAL ADJOINTNESS THEOREM FOR KECCAK LINEAR LAYER `L = PiRho ∘ Theta`:
/// For ALL weight vectors `w` and state vectors `a` in `E^1600`,
///     `<w, L(a)> == <L^T(w), a>`!
pub proof fn lemma_linear_transpose_adjoint(w: Seq<E>, a: Seq<E>)
    requires
        w.len() == BITS,
        a.len() == BITS,
    ensures
        dot_spec(w, linear_forward_spec(a)) == dot_spec(linear_transpose_spec(w), a),
{
    lemma_pirho_adjoint(w, theta_forward_spec(a));
    lemma_theta_adjoint(pirho_transpose_spec(w), a);
}

proof fn lemma_linear_transpose_matches_spec(w: Seq<E>)
    requires
        w.len() == BITS,
    ensures
        linear_transpose_spec(w) == spec_keccak_linear_transpose(w),
{
    reveal(spec_keccak_linear_transpose);
    let g1 = pirho_transpose_spec(w);
    let g2 = Seq::new(BITS as nat, |j: int| {
        let lane = (j / 64) as nat;
        let z = (j % 64) as nat;
        let dst = 64 * keccak_pi_spec(lane) + (z + (KECCAK_RHO[lane as int] as nat)) % 64;
        w[dst as int]
    });
    assert forall|j: int| 0 <= j < BITS implies g1[j] == g2[j] by {
        lemma_keccak_rho_props((j / 64) as nat);
    };
    assert(g1 =~= g2);
    assert forall|j: int| 0 <= j < BITS implies linear_transpose_spec(w)[j] == spec_keccak_linear_transpose(w)[j] by {
        let x = ((j / 64) % 5) as nat;
        let z = (j % 64) as nat;
        let x1 = (x + 1) % 5;
        let x2 = (x + 4) % 5;
        let z2 = (z + 1) % 64;
        assert(Seq::new(5, |y: int| g1[64 * (x1 as int + 5 * y) + z as int])
            =~= Seq::new(5, |y: int| g2[(64 * (x1 + 5 * (y as nat)) + z) as int]));
        assert(Seq::new(5, |y: int| g1[64 * (x2 as int + 5 * y) + z2 as int])
            =~= Seq::new(5, |y: int| g2[(64 * (x2 + 5 * (y as nat)) + z2) as int]));
    };
    assert(linear_transpose_spec(w) =~= spec_keccak_linear_transpose(w));
}

/// The transpose of theta, rho, pi on weight vectors: `<w, L(a)> = <L^T(w), a>`.
#[verifier::rlimit(20)]
pub fn linear_transpose(w: &[E]) -> (out: Vec<E>)
    requires
        w.len() == BITS,
    ensures
        out@ == linear_transpose_spec(w@),
        out@ == spec_keccak_linear_transpose(w@),
        out.len() == BITS,
{
    let mut g: Vec<E> = Vec::new();
    let mut gi: usize = 0;
    while gi < BITS
        invariant
            0 <= gi <= BITS,
            w.len() == BITS,
            g.len() == gi,
            forall|j: int| 0 <= j < gi ==> g@[j] == w@[pirho_dest_spec(j as nat) as int],
        decreases BITS - gi,
    {
        let lane = gi / 64;
        let z = gi % 64;
        proof {
            lemma_keccak_pi_bijection(lane as nat, lane as nat);
            lemma_keccak_rho_props(lane as nat);
            lemma_pirho_bijection(gi as nat);
        }
        let dst = 64 * KECCAK_PI[lane] + (z + KECCAK_RHO[lane] as usize) % 64;
        proof {
            assert(dst as nat == pirho_dest_spec(gi as nat) && dst < BITS);
        }
        g.push(w[dst]);
        gi = gi + 1;
    }
    proof {
        assert(g@ =~= pirho_transpose_spec(w@));
    }

    // Accumulate column sums `columns[64 * x + z] = sum_{y < 5} g[64 * (x + 5*y) + z]`.
    let mut columns: Vec<E> = Vec::new();
    let mut cx: usize = 0;
    while cx < 5
        invariant
            0 <= cx <= 5,
            g@ == pirho_transpose_spec(w@),
            columns.len() == 64 * cx,
            forall|idx: int| 0 <= idx < columns@.len() ==>
                columns@[idx] == col_sum_spec(g@, (idx / 64) as nat, (idx % 64) as nat),
        decreases 5 - cx,
    {
        let mut cz: usize = 0;
        while cz < 64
            invariant
                0 <= cx < 5,
                0 <= cz <= 64,
                g@ == pirho_transpose_spec(w@),
                columns.len() == 64 * cx + cz,
                forall|idx: int| 0 <= idx < columns@.len() ==>
                    columns@[idx] == col_sum_spec(g@, (idx / 64) as nat, (idx % 64) as nat),
            decreases 64 - cz,
        {
            let mut acc = E::ZERO;
            let mut y: usize = 0;
            while y < 5
                invariant
                    0 <= y <= 5,
                    cx < 5,
                    cz < 64,
                    g.len() == BITS,
                    acc == e_sum_spec(Seq::new(y as nat, |yi: int| g@[64 * (cx as int + 5 * yi) + cz as int])),
                decreases 5 - y,
            {
                let v = g[64 * (cx + 5 * y) + cz];
                acc = acc.add_e(v);
                proof {
                    let next_s = Seq::new((y + 1) as nat, |yi: int| g@[64 * (cx as int + 5 * yi) + cz as int]);
                    assert(next_s.drop_last() =~= Seq::new(y as nat, |yi: int| g@[64 * (cx as int + 5 * yi) + cz as int]));
                }
                y = y + 1;
            }
            proof {
                let idx = 64 * (cx as int) + (cz as int);
                assert(idx / 64 == cx as int && idx % 64 == cz as int);
            }
            columns.push(acc);
            cz = cz + 1;
        }
        cx = cx + 1;
    }

    let mut out: Vec<E> = Vec::new();
    let mut j: usize = 0;
    while j < BITS
        invariant
            0 <= j <= BITS,
            g@ == pirho_transpose_spec(w@),
            columns.len() == 5 * 64,
            forall|idx: int| 0 <= idx < columns@.len() ==>
                columns@[idx] == col_sum_spec(g@, (idx / 64) as nat, (idx % 64) as nat),
            out.len() == j,
            forall|k: int| 0 <= k < j ==> out@[k] == linear_transpose_spec(w@)[k],
        decreases BITS - j,
    {
        let x = (j / 64) % 5;
        let z = j % 64;
        let idx1 = 64 * ((x + 1) % 5) + z;
        let idx2 = 64 * ((x + 4) % 5) + (z + 1) % 64;
        proof {
            assert((idx1 as int) / 64 == ((x + 1) % 5) as int && (idx1 as int) % 64 == z as int);
            assert((idx2 as int) / 64 == ((x + 4) % 5) as int && (idx2 as int) % 64 == ((z + 1) % 64) as int);
        }
        let c1 = columns[idx1];
        let c2 = columns[idx2];
        out.push(g[j].add_e(c1).add_e(c2));
        j = j + 1;
    }
    proof {
        assert(out@ =~= linear_transpose_spec(w@));
        lemma_linear_transpose_matches_spec(w@);
    }
    out
}

// ============================================================================
// GKR Claim, Instance Weights, Layer Reduction, and `verify_keccak`
// ============================================================================

struct Claim {
    value: E,
    mu: Vec<E>,      // length PACK (16)
    point: Vec<E>,   // length shape.pack_bits() + segment_bits
    weights: Vec<E>, // length BITS (1600)
}

impl Claim {
    spec fn spec_view(&self) -> SpecKeccakClaim {
        SpecKeccakClaim {
            value: self.value,
            mu: self.mu@,
            point: self.point@,
            weights: self.weights@,
        }
    }

    spec fn wf(&self, shape: KeccakShape, segment_bits: usize) -> bool {
        self.mu.len() == PACK &&
        self.point.len() == shape.log_steps - PACK_BITS + segment_bits &&
        self.weights.len() == BITS
    }
}

/// The instance weights of a claim made at the polynomial point `s`: each unit vector's embedding at `s`.
fn instance_weights(s: E) -> (out: Vec<E>)
    ensures
        out.len() == PACK,
        out@ == spec_keccak_instance_weights(s),
{
    let mut pows: Vec<E> = Vec::new();
    pows.push(E::ONE);
    proof {
        assert(crate::field::e_pow_spec(s, 0) == e_one());
    }
    let mut b: usize = 1;
    while b < EMBED_BITS
        invariant
            1 <= b <= EMBED_BITS,
            pows.len() == b,
            forall|k: int| 0 <= k < b ==> pows@[k] == crate::field::e_pow_spec(s, k as nat),
        decreases EMBED_BITS - b,
    {
        let prev = pows[b - 1];
        pows.push(prev.mul_e(s));
        b = b + 1;
    }
    proof {
        lemma_spec_powers_eq(s, EMBED_BITS as nat);
        assert(pows@ =~= spec_powers(s, EMBED_BITS as nat));
    }
    let mut out: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < PACK
        invariant
            0 <= i <= PACK,
            pows.len() == EMBED_BITS,
            pows@ == spec_powers(s, EMBED_BITS as nat),
            out.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == ({
                let e = spec_rmfe_embed(k as nat);
                e_sum_spec(Seq::new(EMBED_BITS as nat, |bit: int|
                    if ((e as nat) / pow2(bit as nat)) % 2 == 1 { pows@[bit] } else { e_zero() }
                ))
            }),
        decreases PACK - i,
    {
        let e = RMFE_EMBED[i];
        let ghost eu: u64 = e as u64;
        proof {
            assert(eu == spec_rmfe_embed(i as nat));
        }
        let mut acc = E::ZERO;
        let mut bit: usize = 0;
        while bit < EMBED_BITS
            invariant
                0 <= bit <= EMBED_BITS,
                pows.len() == EMBED_BITS,
                pows@ == spec_powers(s, EMBED_BITS as nat),
                eu == e as u64,
                eu == spec_rmfe_embed(i as nat),
                acc == e_sum_spec(Seq::new(bit as nat, |k: int|
                    if ((eu as nat) / pow2(k as nat)) % 2 == 1 { pows@[k] } else { e_zero() }
                )),
            decreases EMBED_BITS - bit,
        {
            let ghost prev_acc = acc;
            let bit_set = ((e >> (bit as u32)) & 1u32) == 1u32;
            if bit_set {
                acc = acc.add_e(pows[bit]);
            }
            proof {
                lemma_u64_shr_eq_div_pow2(eu, bit as nat);
                let b64 = bit as u64;
                let b32 = bit as u32;
                assert((((e >> b32) & 1u32) == 1u32) <==> (((eu >> b64) % 2u64) == 1u64)) by (bit_vector)
                    requires eu == (e as u64), b32 < 24u32, b64 == (b32 as u64);
                let s_next = Seq::new((bit + 1) as nat, |k: int|
                    if ((eu as nat) / pow2(k as nat)) % 2 == 1 { pows@[k] } else { e_zero() }
                );
                assert(s_next.drop_last() =~= Seq::new(bit as nat, |k: int|
                    if ((eu as nat) / pow2(k as nat)) % 2 == 1 { pows@[k] } else { e_zero() }
                ));
                if !bit_set {
                    lemma_e_add_zero(prev_acc);
                }
            }
            bit = bit + 1;
        }
        out.push(acc);
        i = i + 1;
    }
    proof {
        reveal(spec_keccak_instance_weights);
        assert(out@ =~= spec_keccak_instance_weights(s));
    }
    out
}

proof fn lemma_rmfe_project_eq_spec(i: nat)
    requires
        i < PACK,
    ensures
        RMFE_PROJECT@[i as int] == spec_rmfe_project(i),
{
}

proof fn lemma_pow2_small_11()
    ensures
        pow2(0) == 1 && pow2(1) == 2 && pow2(2) == 4 && pow2(3) == 8 &&
        pow2(4) == 16 && pow2(5) == 32 && pow2(6) == 64 && pow2(7) == 128 &&
        pow2(8) == 256 && pow2(9) == 512 && pow2(10) == 1024 && pow2(11) == 2048,
{
    reveal_with_fuel(pow2, 12);
}

proof fn lemma_bits_e_split_6_5(lane: nat, z: nat)
    requires
        lane < 32,
        z < 64,
    ensures
        bits_e_spec(64 * lane + z, LOCAL_BITS as nat) =~= bits_e_spec(z, 6) + bits_e_spec(lane, 5),
{
    let idx = 64 * lane + z;
    let idx_u = idx as u64;
    let z_u = z as u64;
    let l_u = lane as u64;
    let lhs = bits_e_spec(idx, LOCAL_BITS as nat);
    let rhs = bits_e_spec(z, 6) + bits_e_spec(lane, 5);
    assert forall|k: int| 0 <= k < 11 implies lhs[k] == rhs[k] by {
        let ku = k as u64;
        lemma_u64_shr_eq_div_pow2(idx_u, k as nat);
        if k < 6 {
            lemma_u64_shr_eq_div_pow2(z_u, k as nat);
            assert(((idx_u >> ku) % 2u64) == ((z_u >> ku) % 2u64)) by (bit_vector)
                requires l_u < 32u64, z_u < 64u64, idx_u == add(mul(64u64, l_u), z_u), ku < 6u64;
        } else {
            let k2u = (k - 6) as u64;
            lemma_u64_shr_eq_div_pow2(l_u, (k - 6) as nat);
            assert(((idx_u >> ku) % 2u64) == ((l_u >> k2u) % 2u64)) by (bit_vector)
                requires l_u < 32u64, z_u < 64u64, idx_u == add(mul(64u64, l_u), z_u), 6u64 <= ku, ku < 11u64, k2u == sub(ku, 6u64);
        }
    };
}

proof fn lemma_eq_kernel_split_6_5(local: Seq<E>, lane: nat, z: nat)
    requires
        local.len() == LOCAL_BITS,
        lane < 32,
        z < 64,
    ensures
        eq_kernel_spec(local)[(64 * lane + z) as int] ==
            e_mul_spec(
                eq_kernel_spec(local.subrange(0, 6))[z as int],
                eq_kernel_spec(local.subrange(6, 11))[lane as int],
            ),
{
    lemma_pow2_small_11();
    let lo = local.subrange(0, 6);
    let hi = local.subrange(6, 11);
    assert(lo + hi =~= local);
    lemma_bits_e_split_6_5(lane, z);
    lemma_eq_eval_concat(bits_e_spec(z, 6), bits_e_spec(lane, 5), lo, hi);
}

proof fn lemma_e_sum_zero_seq(xs: Seq<E>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> xs[i] == e_zero(),
    ensures
        e_sum_spec(xs) == e_zero(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_e_sum_zero_seq(xs.drop_last());
        lemma_e_add_zero(e_zero());
    }
}

fn check_keccak_product(
    shape: KeccakShape,
    segment_bits: usize,
    step: usize,
    claim: &Claim,
    product: &[E],
) -> (res: Result<(), VerifierError>)
    requires
        shape.wf(),
        step < shape.depth,
        segment_bits <= 5,
        shape.segments_spec() <= pow2(segment_bits as nat),
        claim.wf(shape, segment_bits),
        product.len() == PRODUCT_BITS,
    ensures
        res is Ok <==> spec_keccak_product_ok(shape.spec_view(), step as nat, claim.spec_view(), product@),
{
    proof { reveal(spec_keccak_product_ok); }
    let pb = shape.pack_bits();
    let segs = shape.segments();
    let mut projected = E::ZERO;
    let mut c: usize = 0;
    while c < PRODUCT_BITS
        invariant
            0 <= c <= PRODUCT_BITS,
            product.len() == PRODUCT_BITS,
            claim.mu.len() == PACK,
            projected == e_sum_spec(Seq::new(c as nat, |cc: int| {
                let coeff = e_sum_spec(Seq::new(16, |i: int|
                    if ((spec_rmfe_project(i as nat) as nat) / pow2(cc as nat)) % 2 == 1 {
                        claim.mu@[i]
                    } else {
                        e_zero()
                    }
                ));
                e_mul_spec(coeff, product@[cc])
            })),
        decreases PRODUCT_BITS - c,
    {
        let mut functional = E::ZERO;
        let mut i: usize = 0;
        while i < PACK
            invariant
                0 <= i <= PACK,
                claim.mu.len() == PACK,
                c < PRODUCT_BITS,
                functional == e_sum_spec(Seq::new(i as nat, |ii: int|
                    if ((spec_rmfe_project(ii as nat) as nat) / pow2(c as nat)) % 2 == 1 {
                        claim.mu@[ii]
                    } else {
                        e_zero()
                    }
                )),
            decreases PACK - i,
        {
            let prev_f = functional;
            let mask = RMFE_PROJECT[i];
            let bit_set = ((mask >> (c as u64)) & 1u64) == 1u64;
            if bit_set {
                functional = functional.add_e(claim.mu[i]);
            }
            proof {
                lemma_rmfe_project_eq_spec(i as nat);
                lemma_u64_shr_eq_div_pow2(mask, c as nat);
                let c64 = c as u64;
                assert((((mask >> c64) & 1u64) == 1u64) <==> (((mask >> c64) % 2u64) == 1u64)) by (bit_vector)
                    requires c64 < 47u64;
                let s_next = Seq::new((i + 1) as nat, |ii: int|
                    if ((spec_rmfe_project(ii as nat) as nat) / pow2(c as nat)) % 2 == 1 {
                        claim.mu@[ii]
                    } else {
                        e_zero()
                    }
                );
                assert(s_next.drop_last() =~= Seq::new(i as nat, |ii: int|
                    if ((spec_rmfe_project(ii as nat) as nat) / pow2(c as nat)) % 2 == 1 {
                        claim.mu@[ii]
                    } else {
                        e_zero()
                    }
                ));
                if !bit_set {
                    lemma_e_add_zero(prev_f);
                }
            }
            i = i + 1;
        }
        projected = projected.add_e(functional.mul_e(product[c]));
        proof {
            let p_next = Seq::new((c + 1) as nat, |cc: int| {
                let coeff = e_sum_spec(Seq::new(16, |ii: int|
                    if ((spec_rmfe_project(ii as nat) as nat) / pow2(cc as nat)) % 2 == 1 {
                        claim.mu@[ii]
                    } else {
                        e_zero()
                    }
                ));
                e_mul_spec(coeff, product@[cc])
            });
            assert(p_next.drop_last() =~= Seq::new(c as nat, |cc: int| {
                let coeff = e_sum_spec(Seq::new(16, |ii: int|
                    if ((spec_rmfe_project(ii as nat) as nat) / pow2(cc as nat)) % 2 == 1 {
                        claim.mu@[ii]
                    } else {
                        e_zero()
                    }
                ));
                e_mul_spec(coeff, product@[cc])
            }));
        }
        c = c + 1;
    }
    // iota flips known positions of lane 0 in every instance.
    let mut seg_pt: Vec<E> = Vec::new();
    let mut si: usize = pb;
    while si < claim.point.len()
        invariant
            pb <= si <= claim.point.len(),
            claim.point.len() == pb + segment_bits,
            seg_pt.len() == si - pb,
            seg_pt@ =~= claim.point@.subrange(pb as int, si as int),
        decreases claim.point.len() - si,
    {
        seg_pt.push(claim.point[si]);
        si = si + 1;
    }
    let segments = eq_kernel(seg_pt.as_slice());
    let mut iota = E::ZERO;
    let mut seg: usize = 0;
    while seg < segs
        invariant
            0 <= seg <= segs,
            segs == shape.segments_spec(),
            shape.wf(),
            step < shape.depth,
            seg_pt@ =~= claim.point@.subrange(pb as int, claim.point@.len() as int),
            segments@ == eq_kernel_spec(seg_pt@),
            segments.len() as nat == pow2(segment_bits as nat),
            segs <= segments.len(),
            claim.weights.len() == BITS,
            iota == e_sum_spec(Seq::new(seg as nat, |sg: int| {
                let rc = KECCAK_RC[(shape.depth * ((sg as nat) + 1) - step - 1) as int];
                let bit_sum = e_sum_spec(Seq::new(64, |z: int|
                    if ((rc as nat) / pow2(z as nat)) % 2 == 1 { claim.weights@[z] } else { e_zero() }
                ));
                e_mul_spec(segments@[sg], bit_sum)
            })),
        decreases segs - seg,
    {
        proof {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ROUNDS as int, shape.depth as int);
            assert(segs * shape.depth == ROUNDS) by (nonlinear_arith)
                requires ROUNDS == shape.depth * segs + ROUNDS % shape.depth, ROUNDS % shape.depth == 0;
            assert(shape.depth * (seg + 1) <= ROUNDS) by (nonlinear_arith)
                requires seg < segs, segs * shape.depth == ROUNDS, shape.depth > 0;
            assert(shape.depth * (seg + 1) >= shape.depth) by (nonlinear_arith)
                requires shape.depth > 0;
        }
        let rc_idx = shape.depth * (seg + 1) - step - 1;
        let constant = KECCAK_RC[rc_idx];
        let mut lane0_sum = E::ZERO;
        let mut z: usize = 0;
        while z < 64
            invariant
                0 <= z <= 64,
                claim.weights.len() == BITS,
                lane0_sum == e_sum_spec(Seq::new(z as nat, |zz: int|
                    if ((constant as nat) / pow2(zz as nat)) % 2 == 1 { claim.weights@[zz] } else { e_zero() }
                )),
            decreases 64 - z,
        {
            let prev_l = lane0_sum;
            let bit_set = ((constant >> (z as u64)) & 1u64) == 1u64;
            if bit_set {
                lane0_sum = lane0_sum.add_e(claim.weights[z]);
            }
            proof {
                lemma_u64_shr_eq_div_pow2(constant, z as nat);
                let z64 = z as u64;
                assert((((constant >> z64) & 1u64) == 1u64) <==> (((constant >> z64) % 2u64) == 1u64)) by (bit_vector)
                    requires z64 < 64u64;
                let s_next = Seq::new((z + 1) as nat, |zz: int|
                    if ((constant as nat) / pow2(zz as nat)) % 2 == 1 { claim.weights@[zz] } else { e_zero() }
                );
                assert(s_next.drop_last() =~= Seq::new(z as nat, |zz: int|
                    if ((constant as nat) / pow2(zz as nat)) % 2 == 1 { claim.weights@[zz] } else { e_zero() }
                ));
                if !bit_set {
                    lemma_e_add_zero(prev_l);
                }
            }
            z = z + 1;
        }
        iota = iota.add_e(segments[seg].mul_e(lane0_sum));
        proof {
            let i_next = Seq::new((seg + 1) as nat, |sg: int| {
                let rc = KECCAK_RC[(shape.depth * ((sg as nat) + 1) - step - 1) as int];
                let bit_sum = e_sum_spec(Seq::new(64, |zz: int|
                    if ((rc as nat) / pow2(zz as nat)) % 2 == 1 { claim.weights@[zz] } else { e_zero() }
                ));
                e_mul_spec(segments@[sg], bit_sum)
            });
            assert(i_next.drop_last() =~= Seq::new(seg as nat, |sg: int| {
                let rc = KECCAK_RC[(shape.depth * ((sg as nat) + 1) - step - 1) as int];
                let bit_sum = e_sum_spec(Seq::new(64, |zz: int|
                    if ((rc as nat) / pow2(zz as nat)) % 2 == 1 { claim.weights@[zz] } else { e_zero() }
                ));
                e_mul_spec(segments@[sg], bit_sum)
            }));
        }
        seg = seg + 1;
    }
    let mut mu_sum = E::ZERO;
    let mut mi: usize = 0;
    while mi < PACK
        invariant
            0 <= mi <= PACK,
            claim.mu.len() == PACK,
            mu_sum == e_sum_spec(claim.mu@.subrange(0, mi as int)),
        decreases PACK - mi,
    {
        mu_sum = mu_sum.add_e(claim.mu[mi]);
        proof {
            assert(claim.mu@.subrange(0, (mi + 1) as int).drop_last() =~= claim.mu@.subrange(0, mi as int));
        }
        mi = mi + 1;
    }
    proof {
        assert(claim.mu@.subrange(0, PACK as int) =~= claim.mu@);
        let sc = claim.spec_view();
        let sh = shape.spec_view();
        let s_proj_1 = Seq::new(PRODUCT_BITS as nat, |cc: int| {
            let coeff = e_sum_spec(Seq::new(16, |i: int|
                if ((spec_rmfe_project(i as nat) as nat) / pow2(cc as nat)) % 2 == 1 {
                    claim.mu@[i]
                } else {
                    e_zero()
                }
            ));
            e_mul_spec(coeff, product@[cc])
        });
        let s_proj_2 = Seq::new(PRODUCT_BITS as nat, |c: int| {
            let coeff = e_sum_spec(Seq::new(16, |i: int|
                if ((spec_rmfe_project(i as nat) as nat) / pow2(c as nat)) % 2 == 1 {
                    sc.mu[i]
                } else {
                    e_zero()
                }
            ));
            e_mul_spec(coeff, product@[c])
        });
        assert forall|c: int| 0 <= c < PRODUCT_BITS implies s_proj_1[c] == s_proj_2[c] by {
            assert(Seq::new(16, |i: int|
                if ((spec_rmfe_project(i as nat) as nat) / pow2(c as nat)) % 2 == 1 {
                    claim.mu@[i]
                } else {
                    e_zero()
                }
            ) =~= Seq::new(16, |i: int|
                if ((spec_rmfe_project(i as nat) as nat) / pow2(c as nat)) % 2 == 1 {
                    sc.mu[i]
                } else {
                    e_zero()
                }
            ));
        };
        assert(s_proj_1 =~= s_proj_2);
        let seg_eq_spec = eq_kernel_spec(sc.point.subrange((sh.log_steps - 4) as int, sc.point.len() as int));
        assert(segments@ == seg_eq_spec);
        let s_iota_1 = Seq::new(segs as nat, |sg: int| {
            let rc = KECCAK_RC[(shape.depth * ((sg as nat) + 1) - step - 1) as int];
            let bit_sum = e_sum_spec(Seq::new(64, |z: int|
                if ((rc as nat) / pow2(z as nat)) % 2 == 1 { claim.weights@[z] } else { e_zero() }
            ));
            e_mul_spec(segments@[sg], bit_sum)
        });
        let s_iota_2 = Seq::new((ROUNDS as nat) / sh.depth, |seg: int| {
            let rc = KECCAK_RC[(sh.depth * ((seg as nat) + 1) - (step as nat) - 1) as int];
            let bit_sum = e_sum_spec(Seq::new(64, |z: int|
                if ((rc as nat) / pow2(z as nat)) % 2 == 1 { sc.weights[z] } else { e_zero() }
            ));
            e_mul_spec(seg_eq_spec[seg], bit_sum)
        });
        assert forall|sg: int| 0 <= sg < segs implies s_iota_1[sg] == s_iota_2[sg] by {
            let rc = KECCAK_RC[(shape.depth * ((sg as nat) + 1) - step - 1) as int];
            assert(Seq::new(64, |z: int|
                if ((rc as nat) / pow2(z as nat)) % 2 == 1 { claim.weights@[z] } else { e_zero() }
            ) =~= Seq::new(64, |z: int|
                if ((rc as nat) / pow2(z as nat)) % 2 == 1 { sc.weights[z] } else { e_zero() }
            ));
        };
        assert(s_iota_1 =~= s_iota_2);
    }
    require(
        projected.add_e(iota.mul_e(mu_sum)).eq_e(claim.value),
        VerifierError::KeccakProduct,
    )
}

fn check_keccak_local(
    eq_z: &[E],
    eq_lane: &[E],
    Ghost(local): Ghost<Seq<E>>,
    claim_weights: &[E],
    kappa: E,
    t: &[E],
    value: E,
) -> (res: Result<(), VerifierError>)
    requires
        local.len() == LOCAL_BITS,
        eq_z@ == eq_kernel_spec(local.subrange(0, 6)),
        eq_lane@ == eq_kernel_spec(local.subrange(6, 11)),
        eq_z.len() == 64,
        eq_lane.len() == 32,
        claim_weights.len() == BITS,
        t.len() == 3,
    ensures
        res is Ok <==> spec_keccak_local_ok(local, claim_weights@, kappa, t@, value),
{
    proof { reveal(spec_keccak_local_ok); }
    let ghost eq = eq_kernel_spec(local);
    let ghost prods = Seq::new(BITS as nat, |j: int| e_mul_spec(eq[j], claim_weights@[j]));
    let mut at_local = E::ZERO;
    let mut lane: usize = 0;
    while lane < STATE_LANES
        invariant
            0 <= lane <= STATE_LANES,
            local.len() == LOCAL_BITS,
            eq == eq_kernel_spec(local),
            prods == Seq::new(BITS as nat, |j: int| e_mul_spec(eq[j], claim_weights@[j])),
            eq_z@ == eq_kernel_spec(local.subrange(0, 6)),
            eq_lane@ == eq_kernel_spec(local.subrange(6, 11)),
            eq_z.len() == 64,
            eq_lane.len() == 32,
            claim_weights.len() == BITS,
            at_local == e_sum_spec(Seq::new(lane as nat, |l: int|
                e_sum_spec(Seq::new(64, |z: int| prods[64 * l + z]))
            )),
        decreases STATE_LANES - lane,
    {
        let mut lane_dot = E::ZERO;
        let mut z: usize = 0;
        while z < 64
            invariant
                0 <= z <= 64,
                lane < STATE_LANES,
                eq_z.len() == 64,
                claim_weights.len() == BITS,
                lane_dot == e_sum_spec(Seq::new(z as nat, |zz: int|
                    e_mul_spec(eq_z@[zz], claim_weights@[64 * (lane as int) + zz])
                )),
            decreases 64 - z,
        {
            lane_dot = lane_dot.add_e(eq_z[z].mul_e(claim_weights[64 * lane + z]));
            proof {
                let s_next = Seq::new((z + 1) as nat, |zz: int|
                    e_mul_spec(eq_z@[zz], claim_weights@[64 * (lane as int) + zz])
                );
                assert(s_next.drop_last() =~= Seq::new(z as nat, |zz: int|
                    e_mul_spec(eq_z@[zz], claim_weights@[64 * (lane as int) + zz])
                ));
            }
            z = z + 1;
        }
        let scaled_lane = eq_lane[lane].mul_e(lane_dot);
        proof {
            let inner = Seq::new(64, |zz: int| e_mul_spec(eq_z@[zz], claim_weights@[64 * (lane as int) + zz]));
            lemma_e_sum_scale_left(eq_lane@[lane as int], inner);
            let s_scaled = Seq::new(64, |zz: int| e_mul_spec(eq_lane@[lane as int], inner[zz]));
            let s_want = Seq::new(64, |zz: int| prods[64 * (lane as int) + zz]);
            assert forall|zz: int| 0 <= zz < 64 implies s_scaled[zz] == s_want[zz] by {
                lemma_eq_kernel_split_6_5(local, lane as nat, zz as nat);
                lemma_e_mul_assoc(eq_lane@[lane as int], eq_z@[zz], claim_weights@[64 * (lane as int) + zz]);
                lemma_e_mul_comm(eq_lane@[lane as int], eq_z@[zz]);
            };
            assert(s_scaled =~= s_want);
            let outer_next = Seq::new((lane + 1) as nat, |l: int|
                e_sum_spec(Seq::new(64, |zz: int| prods[64 * l + zz]))
            );
            assert(outer_next.drop_last() =~= Seq::new(lane as nat, |l: int|
                e_sum_spec(Seq::new(64, |zz: int| prods[64 * l + zz]))
            ));
        }
        at_local = at_local.add_e(scaled_lane);
        lane = lane + 1;
    }
    proof {
        reveal_with_fuel(pow2, 12);
        lemma_e_sum_1600_to_25x64(prods, STATE_LANES as nat);
        assert(prods.subrange(0, BITS as int) =~= prods);
        lemma_dot_eq_sum(eq.subrange(0, BITS as int), claim_weights@);
        assert(Seq::new(BITS as nat, |j: int| e_mul_spec(eq.subrange(0, BITS as int)[j], claim_weights@[j])) =~= prods);
    }
    let chi_val = kappa.mul_e(t[0]).add_e(kappa.add_e(t[1]).mul_e(t[2]));
    require(
        at_local.mul_e(chi_val).eq_e(value),
        VerifierError::KeccakLayer,
    )
}

fn build_pre_transpose_weights(
    eq_z: &[E],
    eq_lane: &[E],
    Ghost(local): Ghost<Seq<E>>,
    beta: E,
) -> (out: Vec<E>)
    requires
        local.len() == LOCAL_BITS,
        eq_z@ == eq_kernel_spec(local.subrange(0, 6)),
        eq_lane@ == eq_kernel_spec(local.subrange(6, 11)),
        eq_z.len() == 64,
        eq_lane.len() == 32,
    ensures
        out.len() == BITS,
        out@ == spec_keccak_pre_w(local, beta),
{
    proof { reveal(spec_keccak_pre_w); }
    let mut lane_weights: Vec<E> = Vec::new();
    let mut lane: usize = 0;
    while lane < STATE_LANES
        invariant
            0 <= lane <= STATE_LANES,
            eq_lane.len() == 32,
            lane_weights.len() == lane,
            forall|l: int| 0 <= l < lane ==> {
                let l4 = (along_spec((64 * l) as nat, 4) / 64) as int;
                let l3 = (along_spec((64 * l) as nat, 3) / 64) as int;
                #[trigger] lane_weights@[l] == e_add_spec(
                    eq_lane@[l],
                    e_mul_spec(beta, e_add_spec(eq_lane@[l4], e_mul_spec(beta, eq_lane@[l3]))),
                )
            },
        decreases STATE_LANES - lane,
    {
        let s4 = eq_lane[along(64 * lane, 4) / 64];
        let s3 = eq_lane[along(64 * lane, 3) / 64];
        lane_weights.push(eq_lane[lane].add_e(beta.mul_e(s4.add_e(beta.mul_e(s3)))));
        lane = lane + 1;
    }
    let mut weights: Vec<E> = Vec::new();
    let mut j: usize = 0;
    while j < BITS
        invariant
            0 <= j <= BITS,
            local.len() == LOCAL_BITS,
            eq_z@ == eq_kernel_spec(local.subrange(0, 6)),
            eq_lane@ == eq_kernel_spec(local.subrange(6, 11)),
            lane_weights.len() == STATE_LANES,
            forall|l: int| 0 <= l < STATE_LANES ==> {
                let l4 = (along_spec((64 * l) as nat, 4) / 64) as int;
                let l3 = (along_spec((64 * l) as nat, 3) / 64) as int;
                #[trigger] lane_weights@[l] == e_add_spec(
                    eq_lane@[l],
                    e_mul_spec(beta, e_add_spec(eq_lane@[l4], e_mul_spec(beta, eq_lane@[l3]))),
                )
            },
            eq_z.len() == 64,
            weights.len() == j,
            forall|k: int| 0 <= k < j ==> {
                let eq = eq_kernel_spec(local);
                let a4 = spec_keccak_along(k as nat, 4) as int;
                let a3 = spec_keccak_along(k as nat, 3) as int;
                #[trigger] weights@[k] == e_add_spec(
                    eq[k],
                    e_mul_spec(beta, e_add_spec(eq[a4], e_mul_spec(beta, eq[a3]))),
                )
            },
        decreases BITS - j,
    {
        let wj = lane_weights[j / 64].mul_e(eq_z[j % 64]);
        proof {
            let l = (j / 64) as nat;
            let z = (j % 64) as nat;
            let l4 = along_spec(64 * l, 4) / 64;
            let l3 = along_spec(64 * l, 3) / 64;
            assert(l4 < 25 && l3 < 25);
            assert(spec_keccak_along(j as nat, 4) == 64 * l4 + z);
            assert(spec_keccak_along(j as nat, 3) == 64 * l3 + z);
            lemma_eq_kernel_split_6_5(local, l, z);
            lemma_eq_kernel_split_6_5(local, l4, z);
            lemma_eq_kernel_split_6_5(local, l3, z);
            let ez = eq_z@[z as int];
            let el = eq_lane@[l as int];
            let e4 = eq_lane@[l4 as int];
            let e3 = eq_lane@[l3 as int];
            lemma_e_mul_distrib_left(el, e_mul_spec(beta, e_add_spec(e4, e_mul_spec(beta, e3))), ez);
            lemma_e_mul_comm(el, ez);
            lemma_e_mul_assoc(beta, e_add_spec(e4, e_mul_spec(beta, e3)), ez);
            lemma_e_mul_distrib_left(e4, e_mul_spec(beta, e3), ez);
            lemma_e_mul_comm(e4, ez);
            lemma_e_mul_assoc(beta, e3, ez);
            lemma_e_mul_comm(e3, ez);
        }
        weights.push(wj);
        j = j + 1;
    }
    proof {
        assert(weights@ =~= Seq::new(BITS as nat, |k: int| {
            let eq = eq_kernel_spec(local);
            let a4 = spec_keccak_along(k as nat, 4) as int;
            let a3 = spec_keccak_along(k as nat, 3) as int;
            e_add_spec(
                eq[k],
                e_mul_spec(beta, e_add_spec(eq[a4], e_mul_spec(beta, eq[a3]))),
            )
        }));
    }
    weights
}

/// A claim on the states `step` layers below the committed outputs becomes one on the states a layer further down.
fn verify_layer(
    transcript: &mut Transcript,
    shape: KeccakShape,
    segment_bits: usize,
    step: usize,
    claim: &Claim,
) -> (res: Result<Claim, VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        shape.wf(),
        step < shape.depth,
        segment_bits <= 5,
        shape.segments_spec() <= pow2(segment_bits as nat),
        claim.wf(shape, segment_bits),
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().wf(shape, segment_bits)
        ),
        old(transcript).checked ==> (
            match spec_verify_keccak_layer(shape.spec_view(), step as nat, claim.spec_view(), old(transcript).spec_state()) {
                None => res is Err,
                Some((exp_claim, exp_st)) =>
                    res is Ok &&
                    res.unwrap().spec_view() == exp_claim &&
                    final(transcript).spec_state() == exp_st,
            }
        ),
{
    proof { reveal(spec_verify_keccak_layer); }
    // 1] The product polynomial: the claim's weighted sum of the packs' unprojected chi.
    let product = transcript.next_scalars(PRODUCT_BITS)?;
    if transcript.checked() {
        check_keccak_product(shape, segment_bits, step, claim, product.as_slice())?;
    }

    // 2] At a random point a pack is one field element, and the polynomial's value a sumcheck claim.
    transcript.grind_check(grinding_bits((PRODUCT_BITS - 1) as u128))?;
    let s = transcript.sample();
    let mu = instance_weights(s);
    let mut kappa = E::ZERO;
    let mut ki: usize = 0;
    while ki < PACK
        invariant
            0 <= ki <= PACK,
            mu.len() == PACK,
            kappa == e_sum_spec(mu@.subrange(0, ki as int)),
        decreases PACK - ki,
    {
        kappa = kappa.add_e(mu[ki]);
        proof {
            assert(mu@.subrange(0, (ki + 1) as int).drop_last() =~= mu@.subrange(0, ki as int));
        }
        ki = ki + 1;
    }
    proof {
        assert(mu@.subrange(0, PACK as int) =~= mu@);
    }
    let value = poly_eval(product.as_slice(), s);

    // 3] The pack and the segment.
    let mut equalities: Vec<Option<E>> = Vec::new();
    let mut ei: usize = 0;
    while ei < claim.point.len()
        invariant
            0 <= ei <= claim.point.len(),
            equalities.len() == ei,
            forall|k: int| 0 <= k < ei ==> equalities@[k] == Some(claim.point@[k]),
        decreases claim.point.len() - ei,
    {
        equalities.push(Some(claim.point[ei]));
        ei = ei + 1;
    }
    proof {
        assert(equalities@ =~= Seq::new(claim.point@.len(), |i: int| Some(claim.point@[i])));
    }
    let (point, value) = sumcheck(transcript, value, 3, equalities.as_slice())?;

    // 4] The bit position: `sum_j w[j] (kappa T[j] + (kappa + T[j + 1]) T[j + 2])`.
    let local_eqs: [Option<E>; LOCAL_BITS] = [None; LOCAL_BITS];
    proof {
        assert(local_eqs@ =~= Seq::new(LOCAL_BITS as nat, |_i: int| None::<E>));
    }
    let (local, value) = sumcheck(transcript, value, 4, local_eqs.as_slice())?;
    let t = transcript.next_scalars(3)?;

    let mut local_z: Vec<E> = Vec::new();
    let mut zi: usize = 0;
    while zi < 6
        invariant
            0 <= zi <= 6,
            local.len() == LOCAL_BITS,
            local_z.len() == zi,
            local_z@ =~= local@.subrange(0, zi as int),
        decreases 6 - zi,
    {
        local_z.push(local[zi]);
        zi = zi + 1;
    }
    let mut local_lane: Vec<E> = Vec::new();
    let mut li: usize = 6;
    while li < LOCAL_BITS
        invariant
            6 <= li <= LOCAL_BITS,
            local.len() == LOCAL_BITS,
            local_lane.len() == li - 6,
            local_lane@ =~= local@.subrange(6, li as int),
        decreases LOCAL_BITS - li,
    {
        local_lane.push(local[li]);
        li = li + 1;
    }
    let eq_z = eq_kernel(local_z.as_slice());
    let eq_lane = eq_kernel(local_lane.as_slice());
    proof {
        lemma_pow2_u64_shift(6);
        assert((1u64 << 6u64) == 64u64) by (bit_vector);
        lemma_pow2_u64_shift(5);
        assert((1u64 << 5u64) == 32u64) by (bit_vector);
    }

    if transcript.checked() {
        check_keccak_local(
            eq_z.as_slice(),
            eq_lane.as_slice(),
            Ghost(local@),
            claim.weights.as_slice(),
            kappa,
            t.as_slice(),
            value,
        )?;
    }

    // 5] Combine `t[0], t[1], t[2]` with `beta` and pull through `linear_transpose`.
    transcript.grind_check(grinding_bits(2))?;
    let beta = transcript.sample();
    let weights = build_pre_transpose_weights(eq_z.as_slice(), eq_lane.as_slice(), Ghost(local@), beta);
    let next_weights = linear_transpose(weights.as_slice());
    let next_value = t[0].add_e(beta.mul_e(t[1].add_e(beta.mul_e(t[2]))));
    Ok(Claim {
        value: next_value,
        mu,
        point,
        weights: next_weights,
    })
}

fn compute_slot_weights(
    shape: KeccakShape,
    segment_bits: usize,
    claim: &Claim,
    first: usize,
    count: usize,
    sb: usize,
    slot: &[E],
) -> (row: Vec<E>)
    requires
        shape.wf(),
        segment_bits <= 5,
        shape.segments_spec() <= pow2(segment_bits as nat),
        claim.wf(shape, segment_bits),
        first + count <= shape.segments_spec(),
        sb as nat == spec_keccak_slot_bits(shape.spec_view()),
        sb <= 10,
        (STATE_LANES * shape.segments_spec()) <= pow2(sb as nat),
        slot.len() == sb,
    ensures
        row.len() == 64,
        row@ == Seq::new(64, |z: int|
            e_sum_spec(Seq::new(pow2(sb as nat), |s: int|
                e_mul_spec(
                    eq_kernel_spec(slot@)[s],
                    spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s as nat, z as nat),
                )
            ))
        ),
{
    let pb = shape.pack_bits();
    let mut seg_pt: Vec<E> = Vec::new();
    let mut pi: usize = pb;
    while pi < claim.point.len()
        invariant
            pb <= pi <= claim.point.len(),
            claim.point.len() == pb + segment_bits,
            seg_pt.len() == pi - pb,
            seg_pt@ =~= claim.point@.subrange(pb as int, pi as int),
        decreases claim.point.len() - pi,
    {
        seg_pt.push(claim.point[pi]);
        pi = pi + 1;
    }
    let segments = eq_kernel(seg_pt.as_slice());
    let slots = eq_kernel(slot);
    let mut row: Vec<E> = Vec::new();
    let mut r0: usize = 0;
    while r0 < 64
        invariant
            0 <= r0 <= 64,
            row.len() == r0,
            forall|z: int| 0 <= z < r0 ==> row@[z] == e_zero(),
        decreases 64 - r0,
    {
        row.push(E::ZERO);
        r0 = r0 + 1;
    }
    let mut segment: usize = 0;
    while segment < count
        invariant
            0 <= segment <= count,
            first + count <= shape.segments_spec(),
            shape.wf(),
            pb == shape.log_steps - 4,
            seg_pt@ =~= claim.point@.subrange(pb as int, claim.point@.len() as int),
            segments@ == eq_kernel_spec(seg_pt@),
            slots@ == eq_kernel_spec(slot@),
            segments.len() as nat == pow2(segment_bits as nat),
            shape.segments_spec() <= segments.len(),
            slots.len() as nat == pow2(sb as nat),
            STATE_LANES * shape.segments_spec() <= slots.len(),
            claim.weights.len() == BITS,
            row.len() == 64,
            forall|z: int| 0 <= z < 64 ==> row@[z] == e_sum_spec(Seq::new((25 * segment) as nat, |idx: int| {
                let s = (25 * (first as int) + idx) as nat;
                e_mul_spec(
                    slots@[s as int],
                    spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s, z as nat),
                )
            })),
        decreases count - segment,
    {
        let mut lane: usize = 0;
        while lane < STATE_LANES
            invariant
                0 <= lane <= STATE_LANES,
                segment < count,
                first + count <= shape.segments_spec(),
                shape.wf(),
                pb == shape.log_steps - 4,
                seg_pt@ =~= claim.point@.subrange(pb as int, claim.point@.len() as int),
                segments@ == eq_kernel_spec(seg_pt@),
                slots@ == eq_kernel_spec(slot@),
                segments.len() >= shape.segments_spec(),
                slots.len() as nat == pow2(sb as nat),
                slots.len() >= STATE_LANES * shape.segments_spec(),
                claim.weights.len() == BITS,
                row.len() == 64,
                forall|z: int| 0 <= z < 64 ==> row@[z] == e_sum_spec(Seq::new((25 * segment + lane) as nat, |idx: int| {
                    let s = (25 * (first as int) + idx) as nat;
                    e_mul_spec(
                        slots@[s as int],
                        spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s, z as nat),
                    )
                })),
            decreases STATE_LANES - lane,
        {
            proof {
                assert(STATE_LANES * (first + segment) + lane < STATE_LANES * shape.segments_spec()) by (nonlinear_arith)
                    requires first + segment < shape.segments_spec(), lane < STATE_LANES, STATE_LANES == 25;
            }
            let s_idx = STATE_LANES * (first + segment) + lane;
            let scale = segments[segment].mul_e(slots[s_idx]);
            let ghost row_before = row@;
            let mut z: usize = 0;
            while z < 64
                invariant
                    0 <= z <= 64,
                    segment < count,
                    lane < STATE_LANES,
                    first + count <= shape.segments_spec(),
                    shape.wf(),
                    pb == shape.log_steps - 4,
                    seg_pt@ =~= claim.point@.subrange(pb as int, claim.point@.len() as int),
                    segments@ == eq_kernel_spec(seg_pt@),
                    segments.len() >= shape.segments_spec(),
                    slots@ == eq_kernel_spec(slot@),
                    s_idx == 25 * (first + segment) + lane,
                    s_idx < slots.len(),
                    scale == e_mul_spec(segments@[segment as int], slots@[s_idx as int]),
                    claim.weights.len() == BITS,
                    row.len() == 64,
                    row_before.len() == 64,
                    forall|zz: int| z <= zz < 64 ==> row@[zz] == row_before[zz],
                    forall|zz: int| 0 <= zz < 64 ==> row_before[zz] == e_sum_spec(Seq::new((25 * segment + lane) as nat, |idx: int| {
                        let s = (25 * (first as int) + idx) as nat;
                        e_mul_spec(
                            slots@[s as int],
                            spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s, zz as nat),
                        )
                    })),
                    forall|zz: int| 0 <= zz < z ==> row@[zz] == e_sum_spec(Seq::new((25 * segment + lane + 1) as nat, |idx: int| {
                        let s = (25 * (first as int) + idx) as nat;
                        e_mul_spec(
                            slots@[s as int],
                            spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s, zz as nat),
                        )
                    })),
                decreases 64 - z,
            {
                let cur = row[z];
                let w = claim.weights[64 * lane + z];
                let term = scale.mul_e(w);
                row.set(z, cur.add_e(term));
                proof {
                    lemma_e_mul_comm(segments@[segment as int], slots@[s_idx as int]);
                    lemma_e_mul_assoc(slots@[s_idx as int], segments@[segment as int], w);
                    assert(((s_idx - 25 * first) / 25) == segment);
                    assert(((s_idx - 25 * first) % 25) == lane);
                    let s_next = Seq::new((25 * segment + lane + 1) as nat, |idx: int| {
                        let s = (25 * (first as int) + idx) as nat;
                        e_mul_spec(
                            slots@[s as int],
                            spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s, z as nat),
                        )
                    });
                    assert(s_next.drop_last() =~= Seq::new((25 * segment + lane) as nat, |idx: int| {
                        let s = (25 * (first as int) + idx) as nat;
                        e_mul_spec(
                            slots@[s as int],
                            spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s, z as nat),
                        )
                    }));
                    assert(cur == row_before[z as int]);
                    assert(s_next.last() == term);
                    assert(row@[z as int] == e_sum_spec(s_next));
                }
                z = z + 1;
            }
            lane = lane + 1;
        }
        segment = segment + 1;
    }
    proof {
        let total_slots = pow2(sb as nat);
        let lo_end = (25 * first) as int;
        let mid_end = (25 * (first + count)) as int;
        assert(0 <= lo_end <= mid_end <= total_slots as int) by (nonlinear_arith)
            requires
                lo_end == 25 * (first as int),
                mid_end == 25 * ((first + count) as int),
                first + count <= shape.segments_spec(),
                25 * shape.segments_spec() <= total_slots;
        assert forall|z: int| 0 <= z < 64 implies
            row@[z] == e_sum_spec(Seq::new(total_slots, |s: int|
                e_mul_spec(
                    eq_kernel_spec(slot@)[s],
                    spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s as nat, z as nat),
                )
            ))
        by {
            let full = Seq::new(total_slots, |s: int|
                e_mul_spec(
                    slots@[s],
                    spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s as nat, z as nat),
                )
            );
            let p_lo = full.subrange(0, lo_end);
            let p_mid = full.subrange(lo_end, mid_end);
            let p_hi = full.subrange(mid_end, total_slots as int);
            assert(full =~= (p_lo + p_mid) + p_hi);
            assert(p_mid =~= Seq::new((25 * count) as nat, |idx: int| {
                let s = (25 * (first as int) + idx) as nat;
                e_mul_spec(
                    slots@[s as int],
                    spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s, z as nat),
                )
            }));
            assert forall|i: int| 0 <= i < p_lo.len() implies p_lo[i] == e_zero() by {
                lemma_e_mul_comm(slots@[i], e_zero());
                lemma_e_mul_zero(slots@[i]);
            };
            assert forall|i: int| 0 <= i < p_hi.len() implies p_hi[i] == e_zero() by {
                lemma_e_mul_comm(slots@[mid_end + i], e_zero());
                lemma_e_mul_zero(slots@[mid_end + i]);
            };
            lemma_e_sum_zero_seq(p_lo);
            lemma_e_sum_zero_seq(p_hi);
            lemma_e_sum_concat(p_lo, p_mid);
            lemma_e_sum_concat(p_lo + p_mid, p_hi);
            lemma_e_add_comm(e_zero(), e_sum_spec(p_mid));
            lemma_e_add_zero(e_sum_spec(p_mid));
            lemma_e_add_zero(e_sum_spec(p_lo + p_mid));
        };
        assert(row@ =~= Seq::new(64, |z: int|
            e_sum_spec(Seq::new(pow2(sb as nat), |s: int|
                e_mul_spec(
                    eq_kernel_spec(slot@)[s],
                    spec_keccak_slot_weight_cell(shape.spec_view(), claim.spec_view(), first as nat, count as nat, s as nat, z as nat),
                )
            ))
        ));
    }
    row
}

/// A sumcheck over the slot: the point it ends on, the weight the claim puts on each slice there, and what is left to match.
fn open(
    transcript: &mut Transcript,
    shape: KeccakShape,
    segment_bits: usize,
    claim: &Claim,
    first: usize,
    count: usize,
    value: E,
) -> (res: Result<(Vec<E>, Vec<E>, E), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        shape.wf(),
        segment_bits <= 5,
        shape.segments_spec() <= pow2(segment_bits as nat),
        claim.wf(shape, segment_bits),
        first + count <= shape.segments_spec(),
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().0.len() as nat == log2_ceil_keccak_slots(shape) &&
            res.unwrap().0.len() <= 10 &&
            (STATE_LANES * shape.segments_spec()) <= pow2(res.unwrap().0.len() as nat) &&
            res.unwrap().1.len() == 64
        ),
        old(transcript).checked ==> (
            match spec_keccak_open(shape.spec_view(), claim.spec_view(), first as nat, count as nat, value, old(transcript).spec_state()) {
                None => res is Err,
                Some((exp_slot, exp_w, exp_val, exp_st)) =>
                    res is Ok &&
                    res.unwrap().0@ == exp_slot &&
                    res.unwrap().1@ == exp_w &&
                    res.unwrap().2 == exp_val &&
                    final(transcript).spec_state() == exp_st,
            }
        ),
{
    proof { reveal(spec_keccak_open); }
    let sb = shape.slot_bits();
    let mut slot_eqs: Vec<Option<E>> = Vec::new();
    let mut si: usize = 0;
    while si < sb
        invariant
            0 <= si <= sb,
            slot_eqs.len() == si,
            forall|k: int| 0 <= k < si ==> slot_eqs@[k] is None,
        decreases sb - si,
    {
        slot_eqs.push(None);
        si = si + 1;
    }
    proof {
        assert(slot_eqs@ =~= Seq::new(sb as nat, |_i: int| None::<E>));
    }
    let (slot, value) = sumcheck(transcript, value, 3, slot_eqs.as_slice())?;
    let row = compute_slot_weights(shape, segment_bits, claim, first, count, sb, slot.as_slice());
    Ok((slot, row, value))
}

/// What the reduction leaves: the committed segment outputs as words at one point of q_keccak,
/// if any segment's output is committed, and the column's 64 slices at another.
pub struct KeccakOpenings {
    pub outputs: Option<(Vec<E>, E)>,
    pub inputs: (Vec<E>, Vec<E>),
}

impl KeccakOpenings {
    pub open spec fn spec_view(&self) -> SpecKeccakOpenings {
        SpecKeccakOpenings {
            output_claim: match self.outputs {
                None => None,
                Some((pt, w)) => Some((pt@, w)),
            },
            input_point: self.inputs.0@,
            input_slices: self.inputs.1@,
        }
    }
}

/// The Keccak GKR reduction: a random claim on every segment's output at `instance`,
/// `depth` layers down to the committed inputs.
pub fn verify_keccak(
    transcript: &mut Transcript,
    shape: KeccakShape,
    instance: &[E],
    output: &[E],
) -> (res: Result<KeccakOpenings, VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        shape.depth > 0,
        shape.depth <= ROUNDS,
        ROUNDS % shape.depth == 0,
        shape.log_steps <= 30,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            shape.wf() &&
            instance.len() == shape.log_steps &&
            output.len() == STATE_LANES &&
            res.unwrap().inputs.1.len() == K_BITS &&
            res.unwrap().inputs.0.len() == shape.log_steps + log2_ceil_keccak_slots(shape) &&
            (res.unwrap().outputs is Some ==> res.unwrap().outputs.unwrap().0.len() == shape.log_steps + log2_ceil_keccak_slots(shape))
        ),
        (old(transcript).checked && instance.len() == shape.log_steps && output.len() == STATE_LANES && shape.log_steps >= PACK_BITS) ==> (
            match spec_verify_keccak(shape.spec_view(), instance@, output@, old(transcript).spec_state()) {
                None => res is Err,
                Some((exp_openings, exp_st)) =>
                    res is Ok &&
                    res.unwrap().spec_view() == exp_openings &&
                    final(transcript).spec_state() == exp_st,
            }
        ),
{
    proof { reveal(spec_verify_keccak); }
    require(
        instance.len() == shape.log_steps && output.len() == STATE_LANES && shape.log_steps >= PACK_BITS,
        VerifierError::AnnouncedTableSizes,
    )?;
    let segs = shape.segments();
    let segment_bits = log2_ceil(segs as u64);
    proof {
        lemma_spec_log2_ceil_unique(segs as nat, segment_bits as nat);
        // `segs <= 24 <= 32 == pow2(5)` so `segment_bits <= 5`:
        lemma_pow2_u64_shift(5);
        assert((1u64 << 5u64) == 32u64) by (bit_vector);
        if segment_bits > 5 {
            lemma_pow2_mono(5, (segment_bits - 1) as nat);
            assert(false);
        }
    }
    // One message, the segment then the lane: the first claim is multilinear in them.
    transcript.grind_check(grinding_bits((segment_bits + LANE_BITS) as u128))?;
    let segment = transcript.samples(segment_bits);
    let mut point: Vec<E> = Vec::new();
    let mut ii: usize = PACK_BITS;
    while ii < instance.len()
        invariant
            PACK_BITS <= ii <= instance.len(),
            instance.len() == shape.log_steps,
            point.len() == ii - PACK_BITS,
            point@ =~= instance@.subrange(PACK_BITS as int, ii as int),
        decreases instance.len() - ii,
    {
        point.push(instance[ii]);
        ii = ii + 1;
    }
    let mut si: usize = 0;
    while si < segment.len()
        invariant
            0 <= si <= segment.len(),
            segment.len() == segment_bits,
            point.len() == shape.log_steps - PACK_BITS + si,
            point@ =~= instance@.subrange(PACK_BITS as int, instance@.len() as int) + segment@.subrange(0, si as int),
        decreases segment.len() - si,
    {
        point.push(segment[si]);
        si = si + 1;
    }
    proof {
        assert(segment@.subrange(0, segment@.len() as int) =~= segment@);
    }
    // The first claim combines the output lanes as words: bit z of a word weighs x^z.
    let lane_samples = transcript.samples(LANE_BITS);
    let lanes = eq_kernel(lane_samples.as_slice());
    proof {
        lemma_pow2_u64_shift(LANE_BITS as nat);
        assert((1u64 << 5u64) == 32u64) by (bit_vector);
    }
    let mut weights: Vec<E> = Vec::new();
    let mut j: usize = 0;
    while j < BITS
        invariant
            0 <= j <= BITS,
            lanes.len() == 32,
            weights.len() == j,
            forall|k: int| 0 <= k < j ==>
                weights@[k] == e_mul_spec(lanes@[k / 64], E { c0: pow2((k % 64) as nat) as u64, c1: 0u64 }),
        decreases BITS - j,
    {
        proof {
            lemma_pow2_u64_shift((j % 64) as nat);
        }
        weights.push(lanes[j / 64].mul_k(K(1u64 << ((j % 64) as u64))));
        j = j + 1;
    }
    proof {
        assert(weights@ =~= Seq::new(BITS as nat, |k: int|
            e_mul_spec(lanes@[k / 64], E { c0: pow2((k % 64) as nat) as u64, c1: 0u64 })
        ));
    }
    let seg_eq = eq_kernel(segment.as_slice());
    let mut lanes_25: Vec<E> = Vec::new();
    let mut l25: usize = 0;
    while l25 < STATE_LANES
        invariant
            0 <= l25 <= STATE_LANES,
            lanes.len() == 32,
            lanes_25.len() == l25,
            lanes_25@ =~= lanes@.subrange(0, l25 as int),
        decreases STATE_LANES - l25,
    {
        lanes_25.push(lanes[l25]);
        l25 = l25 + 1;
    }
    let last = seg_eq[segs - 1].mul_e(dot(lanes_25.as_slice(), output));
    let committed = if segs > 1 {
        transcript.next_scalar()?
    } else {
        E::ZERO
    };
    let mut inst_low: Vec<E> = Vec::new();
    let mut il: usize = 0;
    while il < PACK_BITS
        invariant
            0 <= il <= PACK_BITS,
            instance.len() == shape.log_steps >= PACK_BITS,
            inst_low.len() == il,
            inst_low@ =~= instance@.subrange(0, il as int),
        decreases PACK_BITS - il,
    {
        inst_low.push(instance[il]);
        il = il + 1;
    }
    let first_mu = eq_kernel(inst_low.as_slice());
    proof {
        lemma_pow2_u64_shift(PACK_BITS as nat);
        assert((1u64 << 4u64) == 16u64) by (bit_vector);
    }
    let first = Claim {
        value: committed.add_e(last),
        mu: first_mu,
        point,
        weights,
    };
    let ghost st_layers = transcript.spec_state();
    let res0 = verify_layer(transcript, shape, segment_bits, 0, &first);
    let mut claim = match res0 {
        Ok(c) => c,
        Err(e) => {
            proof {
                if old(transcript).checked {
                    assert(spec_verify_keccak_layer(shape.spec_view(), 0, first.spec_view(), st_layers) is None);
                    assert(spec_keccak_layers(shape.spec_view(), 0, first.spec_view(), st_layers) is None);
                }
            }
            return Err(e);
        }
    };
    let mut step: usize = 1;
    while step < shape.depth
        invariant
            1 <= step <= shape.depth,
            shape.wf(),
            segment_bits <= 5,
            shape.segments_spec() <= pow2(segment_bits as nat),
            transcript.wf(),
            transcript.checked == old(transcript).checked,
            transcript.proof == old(transcript).proof,
            transcript.sponge.ground is None,
            claim.wf(shape, segment_bits),
            old(transcript).checked ==>
                spec_keccak_layers(shape.spec_view(), 0, first.spec_view(), st_layers)
                    == spec_keccak_layers(shape.spec_view(), step as nat, claim.spec_view(), transcript.spec_state()),
            old(transcript).checked ==>
                (spec_keccak_layers(shape.spec_view(), 0, first.spec_view(), st_layers) is None ==>
                    spec_verify_keccak(shape.spec_view(), instance@, output@, old(transcript).spec_state()) is None),
        decreases shape.depth - step,
    {
        let ghost st_before = transcript.spec_state();
        proof {
            if old(transcript).checked {
                assert(spec_keccak_layers(shape.spec_view(), 0, first.spec_view(), st_layers)
                    == spec_keccak_layers(shape.spec_view(), step as nat, claim.spec_view(), st_before));
            }
        }
        let res_step = verify_layer(transcript, shape, segment_bits, step, &claim);
        match res_step {
            Ok(next_claim) => {
                claim = next_claim;
            }
            Err(e) => {
                proof {
                    if old(transcript).checked {
                        assert(spec_verify_keccak_layer(shape.spec_view(), step as nat, claim.spec_view(), st_before) is None);
                        assert(spec_keccak_layers(shape.spec_view(), step as nat, claim.spec_view(), st_before) is None);
                        assert(spec_keccak_layers(shape.spec_view(), 0, first.spec_view(), st_layers) is None);
                    }
                }
                return Err(e);
            }
        }
        step = step + 1;
    }

    // The committed outputs, whose instance weights are an eq already.
    let mut outputs: Option<(Vec<E>, E)> = None;
    if segs > 1 {
        let (slot, out_weights, value) = open(transcript, shape, segment_bits, &first, 1, segs - 1, committed)?;
        let word = transcript.next_scalar()?;
        if transcript.checked() {
            require(out_weights[0].mul_e(word).eq_e(value), VerifierError::KeccakOutputOpening)?;
        }
        let mut out_pt: Vec<E> = Vec::new();
        let mut oi: usize = 0;
        while oi < instance.len()
            invariant
                0 <= oi <= instance.len(),
                out_pt.len() == oi,
                out_pt@ =~= instance@.subrange(0, oi as int),
            decreases instance.len() - oi,
        {
            out_pt.push(instance[oi]);
            oi = oi + 1;
        }
        let mut os: usize = 0;
        while os < slot.len()
            invariant
                0 <= os <= slot.len(),
                out_pt.len() == instance.len() + os,
                out_pt@ =~= instance@ + slot@.subrange(0, os as int),
            decreases slot.len() - os,
        {
            out_pt.push(slot[os]);
            os = os + 1;
        }
        proof {
            assert(slot@.subrange(0, slot@.len() as int) =~= slot@);
        }
        outputs = Some((out_pt, word));
    }

    // The inputs: the instances of a pack first, then the slot.
    let pack_eqs: [Option<E>; PACK_BITS] = [None; PACK_BITS];
    proof {
        assert(pack_eqs@ =~= Seq::new(4, |_i: int| None::<E>));
    }
    let (low, value) = sumcheck(transcript, claim.value, 3, pack_eqs.as_slice())?;
    let (slot, in_weights, value) = open(transcript, shape, segment_bits, &claim, 0, segs, value)?;
    let slices = transcript.next_scalars(K_BITS)?;
    if transcript.checked() {
        let mu_eval = multilinear_eval(claim.mu.as_slice(), low.as_slice())?;
        require(
            mu_eval.mul_e(dot(in_weights.as_slice(), slices.as_slice())).eq_e(value),
            VerifierError::KeccakInputOpening,
        )?;
    }
    let pb = shape.pack_bits();
    let mut in_pt: Vec<E> = Vec::new();
    let mut li: usize = 0;
    while li < low.len()
        invariant
            0 <= li <= low.len(),
            low.len() == PACK_BITS,
            in_pt.len() == li,
            in_pt@ =~= low@.subrange(0, li as int),
        decreases low.len() - li,
    {
        in_pt.push(low[li]);
        li = li + 1;
    }
    let mut pi: usize = 0;
    while pi < pb
        invariant
            0 <= pi <= pb,
            pb == shape.log_steps - PACK_BITS,
            pb <= claim.point.len(),
            in_pt.len() == PACK_BITS + pi,
            in_pt@ =~= low@ + claim.point@.subrange(0, pi as int),
        decreases pb - pi,
    {
        in_pt.push(claim.point[pi]);
        pi = pi + 1;
    }
    let mut si: usize = 0;
    while si < slot.len()
        invariant
            0 <= si <= slot.len(),
            in_pt.len() == shape.log_steps + si,
            in_pt@ =~= (low@ + claim.point@.subrange(0, pb as int)) + slot@.subrange(0, si as int),
        decreases slot.len() - si,
    {
        in_pt.push(slot[si]);
        si = si + 1;
    }
    proof {
        assert(slot@.subrange(0, slot@.len() as int) =~= slot@);
        assert((low@ + claim.point@.subrange(0, pb as int)) + slot@ =~= low@ + claim.point@.subrange(0, pb as int) + slot@);
    }
    Ok(KeccakOpenings {
        outputs,
        inputs: (in_pt, slices),
    })
}

pub open spec fn log2_ceil_keccak_slots(shape: KeccakShape) -> nat {
    let total = (STATE_LANES as nat) * shape.segments_spec();
    if total <= 32 { 5 }
    else if total <= 64 { 6 }
    else if total <= 128 { 7 }
    else if total <= 256 { 8 }
    else if total <= 512 { 9 }
    else { 10 }
}

} // verus!
