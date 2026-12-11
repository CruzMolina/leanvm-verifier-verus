use vstd::prelude::*;
use vstd::arithmetic::div_mod;

verus! {

// ============================================================================
// Mathematical specification of GF(2)[x], K = GF(2^64), and E = GF(2^128)
// ============================================================================

/// Bit `i` of a 64-bit word (LSB-first).
pub open spec fn bit64(a: u64, i: nat) -> bool {
    i < 64 && ((a >> (i as u64)) & 1u64) == 1u64
}

/// Bit `i` of a 128-bit word (LSB-first).
pub open spec fn bit128(p: u128, i: nat) -> bool {
    i < 128 && ((p >> (i as u128)) & 1u128) == 1u128
}

/// Partial schoolbook carry-less product over the low `k` bits of `a`.
pub open spec fn clmul_prefix(a: u64, b: u64, k: nat) -> u128
    decreases k,
{
    if k == 0 {
        0u128
    } else {
        let i = (k - 1) as nat;
        let prev = clmul_prefix(a, b, i);
        if bit64(a, i) {
            prev ^ ((b as u128) << (i as u128))
        } else {
            prev
        }
    }
}

/// Exact 128-bit carry-less product `a(x) * b(x)` in `GF(2)[x]`.
#[verifier::opaque]
pub open spec fn clmul_spec(a: u64, b: u64) -> u128 {
    clmul_prefix(a, b, 64)
}

/// Exact bit-by-bit long division of `p` by `P(x) = x^64 + x^4 + x^3 + x + 1`,
/// reducing bits from `hi - 1` down to `64`.
pub open spec fn ref_reduce_steps(p: u128, hi: nat) -> u128
    decreases hi,
{
    if hi <= 64 {
        p
    } else {
        let bit = (hi - 1) as nat;
        let next = if bit128(p, bit) {
            p ^ (((1u128 << 64u128) | 0x1Bu128) << ((bit - 64) as u128))
        } else {
            p
        };
        ref_reduce_steps(next, bit)
    }
}

/// Reference reduction of a 128-bit polynomial modulo `x^64 + x^4 + x^3 + x + 1`.
pub open spec fn ref_reduce_spec(p: u128) -> u64 {
    ref_reduce_steps(p, 128) as u64
}

/// Exact multiplication in `K = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)`.
/// Proven equivalent to `ref_reduce_spec(clmul_spec(a, b))` in `lemma_k_mul_matches_ref`.
pub open spec fn k_mul_spec(a: u64, b: u64) -> u64 {
    reduce_spec(clmul_spec(a, b))
}

pub proof fn lemma_k_mul_matches_ref(a: u64, b: u64)
    ensures
        k_mul_spec(a, b) == ref_reduce_spec(clmul_spec(a, b)),
{
    lemma_reduce_matches_ref(clmul_spec(a, b));
}

/// Exact addition in `K` (characteristic 2).
pub open spec fn k_add_spec(a: u64, b: u64) -> u64 {
    a ^ b
}

/// Exact exponentiation in `K`.
#[verifier::opaque]
pub open spec fn k_pow_spec(a: u64, e: nat) -> u64
    decreases e,
{
    if e == 0 {
        1u64
    } else {
        k_mul_spec(k_pow_spec(a, (e - 1) as nat), a)
    }
}

/// Bit-level parity of `{(i, j) | i < hi, i + j == k, bit64(a, i), bit64(b, j)}`.
pub open spec fn clmul_bit_prefix(a: u64, b: u64, k: nat, hi: nat) -> bool
    decreases hi,
{
    if hi == 0 {
        false
    } else {
        let i = (hi - 1) as nat;
        let term = i <= k && bit64(a, i) && bit64(b, (k - i) as nat);
        clmul_bit_prefix(a, b, k, i) != term
    }
}

/// Exact bit `k` of `a(x) * b(x)` in `GF(2)[x]`.
pub open spec fn clmul_bit(a: u64, b: u64, k: nat) -> bool {
    clmul_bit_prefix(a, b, k, 64)
}

// ============================================================================
// Core bit-vector and polynomial lemmas
// ============================================================================

proof fn lemma_u128_ext(x: u128, y: u128)
    requires
        forall|i: nat| i < 128 ==> bit128(x, i) == bit128(y, i),
    ensures
        x == y,
{
    assert forall|i: u128| i < 128 implies ((x >> i) & 1u128) == ((y >> i) & 1u128) by {
        let idx = i as nat;
        assert(bit128(x, idx) == bit128(y, idx));
        assert((((x >> i) & 1u128) == 1u128) == (((y >> i) & 1u128) == 1u128));
        assert(((x >> i) & 1u128) == 0u128 || ((x >> i) & 1u128) == 1u128) by (bit_vector);
        assert(((y >> i) & 1u128) == 0u128 || ((y >> i) & 1u128) == 1u128) by (bit_vector);
    };
    assert(x == y) by (bit_vector)
        requires
            forall|i: u128| i < 128 ==> ((x >> i) & 1u128) == ((y >> i) & 1u128);
}

proof fn lemma_u64_ext(x: u64, y: u64)
    requires
        forall|i: nat| i < 64 ==> bit64(x, i) == bit64(y, i),
    ensures
        x == y,
{
    assert forall|i: u64| i < 64 implies ((x >> i) & 1u64) == ((y >> i) & 1u64) by {
        let idx = i as nat;
        assert(bit64(x, idx) == bit64(y, idx));
        assert(((x >> i) & 1u64) == 0u64 || ((x >> i) & 1u64) == 1u64) by (bit_vector);
        assert(((y >> i) & 1u64) == 0u64 || ((y >> i) & 1u64) == 1u64) by (bit_vector);
    };
    assert(x == y) by (bit_vector)
        requires
            forall|i: u64| i < 64 ==> ((x >> i) & 1u64) == ((y >> i) & 1u64);
}

proof fn lemma_bit128_xor(x: u128, y: u128, k: nat)
    requires
        k < 128,
    ensures
        bit128(x ^ y, k) == (bit128(x, k) != bit128(y, k)),
{
    let ku = k as u128;
    assert((((x ^ y) >> ku) & 1u128 == 1u128) ==
        ((((x >> ku) & 1u128) == 1u128) != (((y >> ku) & 1u128) == 1u128))) by (bit_vector)
        requires ku < 128u128;
}

proof fn lemma_bit64_xor(x: u64, y: u64, k: nat)
    requires
        k < 64,
    ensures
        bit64(x ^ y, k) == (bit64(x, k) != bit64(y, k)),
{
    let ku = k as u64;
    assert((((x ^ y) >> ku) & 1u64 == 1u64) ==
        ((((x >> ku) & 1u64) == 1u64) != (((y >> ku) & 1u64) == 1u64))) by (bit_vector)
        requires ku < 64u64;
}

proof fn lemma_bit128_shift_u64(b: u64, i: nat, k: nat)
    requires
        i < 64,
        k < 128,
    ensures
        bit128((b as u128) << (i as u128), k) == (i <= k && bit64(b, (k - i) as nat)),
{
    let iu = i as u128;
    let ku = k as u128;
    if i <= k && k - i < 64 {
        let du = (k - i) as u64;
        assert(((((b as u128) << iu) >> ku) & 1u128 == 1u128) == (((b >> du) & 1u64) == 1u64))
            by (bit_vector)
            requires iu < 64u128, ku < 128u128, iu <= ku, du == (ku - iu) as u64, du < 64u64;
    } else {
        assert(((((b as u128) << iu) >> ku) & 1u128) == 0u128) by (bit_vector)
            requires iu < 64u128, ku < 128u128, (ku < iu || ku - iu >= 64u128);
    }
}

proof fn lemma_clmul_prefix_bit(a: u64, b: u64, k: nat, hi: nat)
    requires
        k < 128,
        hi <= 64,
    ensures
        bit128(clmul_prefix(a, b, hi), k) == clmul_bit_prefix(a, b, k, hi),
    decreases hi,
{
    if hi == 0 {
        let ku = k as u128;
        assert(((0u128 >> ku) & 1u128) == 0u128) by (bit_vector)
            requires ku < 128u128;
    } else {
        let i = (hi - 1) as nat;
        lemma_clmul_prefix_bit(a, b, k, i);
        if bit64(a, i) {
            lemma_bit128_xor(clmul_prefix(a, b, i), (b as u128) << (i as u128), k);
            lemma_bit128_shift_u64(b, i, k);
        }
    }
}

proof fn lemma_clmul_spec_bit(a: u64, b: u64, k: nat)
    requires
        k < 128,
    ensures
        bit128(clmul_spec(a, b), k) == clmul_bit(a, b, k),
{
    reveal(clmul_spec);
    lemma_clmul_prefix_bit(a, b, k, 64);
}

// ============================================================================
// Verification of `reduce` against exact 64-step long division
// ============================================================================

/// Fast two-fold reduction modulo `x^64 + x^4 + x^3 + x + 1`.
pub open spec fn reduce_spec(p: u128) -> u64 {
    let lo = p as u64;
    let hi = (p >> 64u128) as u64;
    let spill = (hi >> 63u64) ^ (hi >> 61u64) ^ (hi >> 60u64);
    let v = hi ^ spill;
    lo ^ v ^ (v << 1u64) ^ (v << 3u64) ^ (v << 4u64)
}

pub fn reduce(p: u128) -> (out: u64)
    ensures
        out == ref_reduce_spec(p),
        out == reduce_spec(p),
{
    let lo = p as u64;
    let hi = (p >> 64) as u64;
    let spill = (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
    let v = hi ^ spill;
    let out = lo ^ v ^ (v << 1) ^ (v << 3) ^ (v << 4);
    proof {
        lemma_reduce_matches_ref(p);
    }
    out
}

/// Linearity of `reduce_spec` over XOR.
pub proof fn lemma_reduce_xor(p: u128, q: u128)
    ensures
        reduce_spec(p ^ q) == (reduce_spec(p) ^ reduce_spec(q)),
{
    assert(reduce_spec(p ^ q) == (reduce_spec(p) ^ reduce_spec(q))) by (bit_vector);
}

/// One step of long division preserves `reduce_spec`!
proof fn lemma_reduce_step_invariant(p: u128, bit: nat)
    requires
        64 <= bit < 128,
    ensures
        reduce_spec(p ^ (((1u128 << 64u128) | 0x1Bu128) << ((bit - 64) as u128))) == reduce_spec(p),
{
    let s = (bit - 64) as u128;
    let poly: u128 = ((1u128 << 64u128) | 0x1Bu128) << s;
    lemma_reduce_xor(p, poly);
    assert(reduce_spec(poly) == 0u64) by (bit_vector)
        requires
            s < 64u128,
            poly == (((1u128 << 64u128) | 0x1Bu128) << s);
    assert((reduce_spec(p) ^ 0u64) == reduce_spec(p)) by (bit_vector);
}

proof fn lemma_ref_reduce_steps_high_zero(p: u128, hi: nat)
    requires
        64 <= hi <= 128,
        forall|b: nat| hi <= b < 128 ==> !bit128(p, b),
    ensures
        reduce_spec(ref_reduce_steps(p, hi)) == reduce_spec(p),
        forall|b: nat| 64 <= b < 128 ==> !bit128(ref_reduce_steps(p, hi), b),
    decreases hi,
{
    if hi == 64 {
    } else {
        let bit = (hi - 1) as nat;
        let next = if bit128(p, bit) {
            p ^ (((1u128 << 64u128) | 0x1Bu128) << ((bit - 64) as u128))
        } else {
            p
        };
        if bit128(p, bit) {
            lemma_reduce_step_invariant(p, bit);
            assert forall|b: nat| bit <= b < 128 implies !bit128(next, b) by {
                let s = (bit - 64) as u128;
                let bu = b as u128;
                let poly: u128 = ((1u128 << 64u128) | 0x1Bu128) << s;
                if b == bit {
                    assert(((poly >> bu) & 1u128) == 1u128) by (bit_vector)
                        requires s < 64u128, bu == s + 64u128,
                            poly == (((1u128 << 64u128) | 0x1Bu128) << s);
                    lemma_bit128_xor(p, poly, b);
                } else {
                    assert(((poly >> bu) & 1u128) == 0u128) by (bit_vector)
                        requires s < 64u128, s + 64u128 < bu, bu < 128u128,
                            poly == (((1u128 << 64u128) | 0x1Bu128) << s);
                    lemma_bit128_xor(p, poly, b);
                }
            };
        }
        lemma_ref_reduce_steps_high_zero(next, bit);
    }
}

/// Exact equivalence between fast `reduce` and 64-step polynomial long division for ALL `p: u128`.
pub proof fn lemma_reduce_matches_ref(p: u128)
    ensures
        reduce_spec(p) == ref_reduce_spec(p),
{
    lemma_ref_reduce_steps_high_zero(p, 128);
    let r = ref_reduce_steps(p, 128);
    assert(r >> 64u128 == 0u128) by {
        assert forall|i: nat| i < 128 implies bit128(r >> 64u128, i) == bit128(0u128, i) by {
            let iu = i as u128;
            if i < 64 {
                assert(!bit128(r, i + 64));
                let ju = (i + 64) as u128;
                assert((((r >> 64u128) >> iu) & 1u128) == ((r >> ju) & 1u128)) by (bit_vector)
                    requires iu < 64u128, ju == iu + 64u128;
                assert(((0u128 >> iu) & 1u128) == 0u128) by (bit_vector)
                    requires iu < 128u128;
            } else {
                assert((((r >> 64u128) >> iu) & 1u128) == 0u128) by (bit_vector)
                    requires 64u128 <= iu, iu < 128u128;
                assert(((0u128 >> iu) & 1u128) == 0u128) by (bit_vector)
                    requires iu < 128u128;
            }
        };
        lemma_u128_ext(r >> 64u128, 0u128);
    };
    assert(reduce_spec(r) == (r as u64)) by (bit_vector)
        requires (r >> 64u128) == 0u128;
}

// ============================================================================
// Verification of `times_x` and `spread`
// ============================================================================

pub fn times_x(value: u64) -> (out: u64)
    ensures
        out == k_mul_spec(value, 2u64),
{
    let out = (value << 1) ^ (0u64.wrapping_sub(value >> 63) & 0x1B);
    proof {
        lemma_times_x_eq_mul_2(value);
    }
    out
}

pub proof fn lemma_times_x_eq_mul_2(a: u64)
    ensures
        ((a << 1u64) ^ (0u64.wrapping_sub(a >> 63u64) & 0x1Bu64)) == k_mul_spec(a, 2u64),
{
    // First prove clmul_spec(a, 2) == (a as u128) << 1.
    assert forall|k: nat| k < 128 implies bit128(clmul_spec(a, 2u64), k) == bit128((a as u128) << 1u128, k) by {
        lemma_clmul_spec_bit(a, 2u64, k);
        lemma_clmul_2_bit(a, k, 64);
        lemma_bit128_shift_u64(a, 1, k);
    };
    lemma_u128_ext(clmul_spec(a, 2u64), (a as u128) << 1u128);
    lemma_reduce_matches_ref((a as u128) << 1u128);
    assert(((a << 1u64) ^ (0u64.wrapping_sub(a >> 63u64) & 0x1Bu64)) == reduce_spec((a as u128) << 1u128))
        by (bit_vector);
}

proof fn lemma_clmul_2_bit(a: u64, k: nat, hi: nat)
    requires
        k < 128,
        hi <= 64,
    ensures
        clmul_bit_prefix(a, 2u64, k, hi) == (k >= 1 && k - 1 < hi && bit64(a, (k - 1) as nat)),
    decreases hi,
{
    if hi == 0 {
    } else {
        let i = (hi - 1) as nat;
        lemma_clmul_2_bit(a, k, i);
        if i <= k {
            let d = (k - i) as nat;
            if d == 1 {
                assert(bit64(2u64, 1)) by (bit_vector);
            } else if d < 64 {
                let du = d as u64;
                assert(((2u64 >> du) & 1u64) == 0u64) by (bit_vector)
                    requires du < 64u64, du != 1u64;
            }
        }
    }
}

pub open spec fn spread_spec(a: u64) -> u128 {
    let x = a as u128;
    let x = (x | (x << 32u128)) & 0x0000_0000_FFFF_FFFF_0000_0000_FFFF_FFFFu128;
    let x = (x | (x << 16u128)) & 0x0000_FFFF_0000_FFFF_0000_FFFF_0000_FFFFu128;
    let x = (x | (x << 8u128)) & 0x00FF_00FF_00FF_00FF_00FF_00FF_00FF_00FFu128;
    let x = (x | (x << 4u128)) & 0x0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0Fu128;
    let x = (x | (x << 2u128)) & 0x3333_3333_3333_3333_3333_3333_3333_3333u128;
    (x | (x << 1u128)) & 0x5555_5555_5555_5555_5555_5555_5555_5555u128
}

pub fn spread(a: u64) -> (out: u128)
    ensures
        out == clmul_spec(a, a),
        out == spread_spec(a),
{
    let mut x = a as u128;
    x = (x | (x << 32)) & 0x0000_0000_FFFF_FFFF_0000_0000_FFFF_FFFF;
    x = (x | (x << 16)) & 0x0000_FFFF_0000_FFFF_0000_FFFF_0000_FFFF;
    x = (x | (x << 8)) & 0x00FF_00FF_00FF_00FF_00FF_00FF_00FF_00FF;
    x = (x | (x << 4)) & 0x0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F;
    x = (x | (x << 2)) & 0x3333_3333_3333_3333_3333_3333_3333_3333;
    let out = (x | (x << 1)) & 0x5555_5555_5555_5555_5555_5555_5555_5555;
    proof {
        lemma_spread_eq_clmul_self(a);
    }
    out
}

/// In characteristic 2, off-diagonal pairs `(i, k-i)` and `(k-i, i)` cancel in `a(x) * a(x)`.
proof fn lemma_clmul_self_bit_range(a: u64, k: nat, lo: nat, hi: nat)
    requires
        k < 128,
        lo <= hi <= 64,
        lo + hi == k + 1,
    ensures
        (clmul_bit_prefix(a, a, k, hi) != clmul_bit_prefix(a, a, k, lo)) ==
            (k % 2 == 0 && lo <= k / 2 && k / 2 < hi && bit64(a, k / 2)),
    decreases hi - lo,
{
    if lo == hi {
    } else if hi == lo + 1 {
        assert(k == 2 * lo);
    } else {
        let i_lo = lo;
        let i_hi = (hi - 1) as nat;
        lemma_clmul_self_bit_range(a, k, lo + 1, i_hi);
        assert(clmul_bit_prefix(a, a, k, hi) == (clmul_bit_prefix(a, a, k, i_hi) !=
            (i_hi <= k && bit64(a, i_hi) && bit64(a, (k - i_hi) as nat))));
        assert(clmul_bit_prefix(a, a, k, lo + 1) == (clmul_bit_prefix(a, a, k, lo) !=
            (i_lo <= k && bit64(a, i_lo) && bit64(a, (k - i_lo) as nat))));
    }
}

proof fn lemma_clmul_bit_prefix_outside(a: u64, b: u64, k: nat, lo: nat, hi: nat)
    requires
        lo <= hi <= 64,
        lo == hi || (k >= 64 && hi <= k - 63) || lo > k,
    ensures
        clmul_bit_prefix(a, b, k, hi) == clmul_bit_prefix(a, b, k, lo),
    decreases hi - lo,
{
    if lo < hi {
        lemma_clmul_bit_prefix_outside(a, b, k, lo, (hi - 1) as nat);
    }
}

proof fn lemma_clmul_self_bit(a: u64, k: nat)
    requires
        k < 128,
    ensures
        clmul_bit(a, a, k) == (k % 2 == 0 && bit64(a, k / 2)),
{
    let lo: nat = if k < 64 { 0 } else { (k - 63) as nat };
    let hi: nat = if k < 64 { k + 1 } else { 64 };
    lemma_clmul_bit_prefix_outside(a, a, k, 0, lo);
    lemma_clmul_bit_prefix_outside(a, a, k, hi, 64);
    lemma_clmul_self_bit_range(a, k, lo, hi);
}

proof fn lemma_spread_bit(a: u64, k: nat)
    requires
        k < 128,
    ensures
        bit128(spread_spec(a), k) == (k % 2 == 0 && bit64(a, k / 2)),
{
    let ku = k as u128;
    if k % 2 == 0 {
        let hu = (k / 2) as u64;
        assert((((spread_spec(a) >> ku) & 1u128) == 1u128) == (((a >> hu) & 1u64) == 1u64))
            by (bit_vector)
            requires ku < 128u128, ku % 2u128 == 0u128, hu == (ku / 2u128) as u64;
    } else {
        assert(((spread_spec(a) >> ku) & 1u128) == 0u128) by (bit_vector)
            requires ku < 128u128, ku % 2u128 == 1u128;
    }
}

pub proof fn lemma_spread_eq_clmul_self(a: u64)
    ensures
        spread_spec(a) == clmul_spec(a, a),
{
    assert forall|k: nat| k < 128 implies bit128(spread_spec(a), k) == bit128(clmul_spec(a, a), k) by {
        lemma_spread_bit(a, k);
        lemma_clmul_spec_bit(a, a, k);
        lemma_clmul_self_bit(a, k);
    };
    lemma_u128_ext(spread_spec(a), clmul_spec(a, a));
}

// ============================================================================
// Verification of `clmul_low` and `clmul` (nibble-carry proof)
// ============================================================================

pub const M0_U64: u64 = 0x1111_1111_1111_1111u64;

pub open spec fn is_spaced4(u: u64) -> bool {
    (u & !M0_U64) == 0u64
}

pub open spec fn pow16(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 16 * pow16((n - 1) as nat) }
}

pub open spec fn nibble_bit(u: u64, n: nat) -> nat {
    if bit64(u, 4 * n) { 1 } else { 0 }
}

pub open spec fn spaced4_val(u: u64, hi: nat) -> nat
    decreases hi,
{
    if hi == 0 {
        0
    } else {
        let i = (hi - 1) as nat;
        spaced4_val(u, i) + nibble_bit(u, i) * pow16(i)
    }
}

pub open spec fn nibble_conv_prefix(u: u64, v: u64, k: nat, hi: nat) -> nat
    decreases hi,
{
    if hi == 0 {
        0
    } else {
        let i = (hi - 1) as nat;
        let term: nat = if i <= k && k - i < 16 {
            nibble_bit(u, i) * nibble_bit(v, (k - i) as nat)
        } else {
            0
        };
        nibble_conv_prefix(u, v, k, i) + term
    }
}

pub open spec fn nibble_conv(u: u64, v: u64, k: nat) -> nat {
    nibble_conv_prefix(u, v, k, 16)
}

pub open spec fn conv_poly_sum(u: u64, v: u64, hi: nat) -> nat
    decreases hi,
{
    if hi == 0 {
        0
    } else {
        let k = (hi - 1) as nat;
        conv_poly_sum(u, v, k) + nibble_conv(u, v, k) * pow16(k)
    }
}

proof fn lemma_pow16_pos(n: nat)
    ensures
        pow16(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_pow16_pos((n - 1) as nat);
    }
}

proof fn lemma_pow16_add(a: nat, b: nat)
    ensures
        pow16(a + b) == pow16(a) * pow16(b),
    decreases a,
{
    if a == 0 {
        assert(0nat + b == b);
        assert(1nat * pow16(b) == pow16(b)) by (nonlinear_arith);
    } else {
        let a1 = (a - 1) as nat;
        lemma_pow16_add(a1, b);
        assert(a1 + b == ((a + b) - 1) as nat);
        assert(pow16(a + b) == 16 * pow16(a1 + b));
        assert(pow16(a) == 16 * pow16(a1));
        assert(16 * (pow16(a1) * pow16(b)) == (16 * pow16(a1)) * pow16(b))
            by (nonlinear_arith);
    }
}

proof fn lemma_pow16_shift(n: nat)
    requires
        n < 16,
    ensures
        pow16(n) == ((1u64 << ((4 * n) as u64)) as nat),
    decreases n,
{
    if n == 0 {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
    } else {
        let m = (n - 1) as nat;
        lemma_pow16_shift(m);
        let mu = (4 * m) as u64;
        let nu = (4 * n) as u64;
        assert(mu <= 56u64 && nu == add(mu, 4u64));
        assert((1u64 << nu) == mul(16u64, 1u64 << mu) && (1u64 << mu) <= (1u64 << 56u64))
            by (bit_vector)
            requires mu <= 56u64, nu == add(mu, 4u64);
        assert((1u64 << 56u64) == 0x0100_0000_0000_0000u64) by (bit_vector);
        assert(((1u64 << nu) as nat) == 16 * ((1u64 << mu) as nat)) by (nonlinear_arith)
            requires
                (1u64 << nu) == mul(16u64, 1u64 << mu),
                ((1u64 << mu) as nat) <= 0x0100_0000_0000_0000nat;
    }
}

proof fn lemma_pow16_16()
    ensures
        pow16(16) == 0x1_0000_0000_0000_0000nat,
{
    lemma_pow16_shift(15);
    assert((1u64 << 60u64) == 0x1000_0000_0000_0000u64) by (bit_vector);
    assert(pow16(16) == 16 * pow16(15));
}

proof fn lemma_spaced4_val_eq_u64(u: u64, hi: nat)
    requires
        is_spaced4(u),
        hi <= 16,
    ensures
        spaced4_val(u, hi) == if hi == 16 { u as nat } else { (u & sub(1u64 << ((4 * hi) as u64), 1u64)) as nat },
    decreases hi,
{
    if hi == 0 {
        assert((u & sub(1u64 << 0u64, 1u64)) == 0u64) by (bit_vector);
    } else {
        let i = (hi - 1) as nat;
        lemma_spaced4_val_eq_u64(u, i);
        lemma_pow16_shift(i);
        let iu = (4 * i) as u64;
        if hi == 16 {
            let mask_i: u64 = sub(1u64 << 60u64, 1u64);
            let bit_val: u64 = if ((u >> 60u64) & 1u64) == 1u64 { 1u64 << 60u64 } else { 0u64 };
            assert(u == add(u & mask_i, bit_val) && (u & mask_i) <= (1u64 << 60u64) - 1 && bit_val <= (1u64 << 60u64))
                by (bit_vector)
                requires (u & !M0_U64) == 0u64, mask_i == sub(1u64 << 60u64, 1u64),
                    bit_val == (if ((u >> 60u64) & 1u64) == 1u64 { 1u64 << 60u64 } else { 0u64 });
            assert((u & mask_i) as nat + bit_val as nat == u as nat) by (bit_vector)
                requires (u & !M0_U64) == 0u64, mask_i == sub(1u64 << 60u64, 1u64),
                    bit_val == (if ((u >> 60u64) & 1u64) == 1u64 { 1u64 << 60u64 } else { 0u64 });
            assert(nibble_bit(u, 15) * pow16(15) == bit_val as nat) by (nonlinear_arith)
                requires pow16(15) == (1u64 << 60u64) as nat,
                    nibble_bit(u, 15) == (if ((u >> 60u64) & 1u64) == 1u64 { 1nat } else { 0nat }),
                    bit_val == (if ((u >> 60u64) & 1u64) == 1u64 { 1u64 << 60u64 } else { 0u64 });
        } else {
            let hiu = (4 * hi) as u64;
            let mask_i: u64 = sub(1u64 << iu, 1u64);
            let mask_hi: u64 = sub(1u64 << hiu, 1u64);
            let bit_val: u64 = if ((u >> iu) & 1u64) == 1u64 { 1u64 << iu } else { 0u64 };
            assert(iu < 60u64 && iu % 4u64 == 0u64 && hiu == add(iu, 4u64));
            assert((u & mask_hi) == add(u & mask_i, bit_val) &&
                (u & mask_i) <= mask_i && bit_val <= (1u64 << iu))
                by (bit_vector)
                requires (u & !M0_U64) == 0u64, iu < 60u64, iu % 4u64 == 0u64, hiu == add(iu, 4u64),
                    mask_i == sub(1u64 << iu, 1u64), mask_hi == sub(1u64 << hiu, 1u64),
                    bit_val == (if ((u >> iu) & 1u64) == 1u64 { 1u64 << iu } else { 0u64 });
            assert(((u & mask_i) as nat) + (bit_val as nat) == ((u & mask_hi) as nat)) by {
                assert((mask_i as nat) + ((1u64 << iu) as nat) < 0x1_0000_0000_0000_0000nat) by {
                    assert((1u64 << iu) <= (1u64 << 56u64) && mask_i < (1u64 << 56u64)) by (bit_vector)
                        requires iu <= 56u64, mask_i == sub(1u64 << iu, 1u64);
                    assert((1u64 << 56u64) == 0x0100_0000_0000_0000u64) by (bit_vector);
                };
            };
            assert(nibble_bit(u, i) * pow16(i) == bit_val as nat) by (nonlinear_arith)
                requires pow16(i) == (1u64 << iu) as nat,
                    nibble_bit(u, i) == (if ((u >> iu) & 1u64) == 1u64 { 1nat } else { 0nat }),
                    bit_val == (if ((u >> iu) & 1u64) == 1u64 { 1u64 << iu } else { 0u64 });
        }
    }
}

proof fn lemma_nibble_conv_prefix_bound(u: u64, v: u64, k: nat, hi: nat)
    ensures
        nibble_conv_prefix(u, v, k, hi) <= hi,
        nibble_conv_prefix(u, v, k, hi) <= k + 1,
    decreases hi,
{
    if hi > 0 {
        let i = (hi - 1) as nat;
        lemma_nibble_conv_prefix_bound(u, v, k, i);
        if i <= k && k - i < 16 {
            assert(nibble_bit(u, i) <= 1 && nibble_bit(v, (k - i) as nat) <= 1);
            assert(nibble_bit(u, i) * nibble_bit(v, (k - i) as nat) <= 1) by (nonlinear_arith)
                requires nibble_bit(u, i) <= 1, nibble_bit(v, (k - i) as nat) <= 1;
            if i == k {
                lemma_nibble_conv_prefix_bound(u, v, k, k);
            }
        }
    }
}

/// Sum of terms `nibble_bit(u, i) * spaced4_val(v, 16) * pow16(i)` over `i < m`
/// matches `sum_{k < 31} nibble_conv_prefix(u, v, k, m) * pow16(k)`.
pub open spec fn conv_poly_sum_partial(u: u64, v: u64, m: nat, hi: nat) -> nat
    decreases hi,
{
    if hi == 0 {
        0
    } else {
        let k = (hi - 1) as nat;
        conv_poly_sum_partial(u, v, m, k) + nibble_conv_prefix(u, v, k, m) * pow16(k)
    }
}

proof fn lemma_single_term_conv(u: u64, v: u64, i: nat, hi: nat)
    requires
        i < 16,
        hi <= 31,
    ensures
        conv_poly_sum_partial(u, v, i + 1, hi) ==
            conv_poly_sum_partial(u, v, i, hi) +
            nibble_bit(u, i) * (if hi <= i { 0 } else if hi >= i + 16 { spaced4_val(v, 16) } else { spaced4_val(v, (hi - i) as nat) }) * pow16(i),
    decreases hi,
{
    if hi == 0 {
        assert(nibble_bit(u, i) * 0nat * pow16(i) == 0nat) by (nonlinear_arith);
    } else {
        let k = (hi - 1) as nat;
        lemma_single_term_conv(u, v, i, k);
        let term: nat = if i <= k && k - i < 16 {
            nibble_bit(u, i) * nibble_bit(v, (k - i) as nat)
        } else {
            0
        };
        assert(nibble_conv_prefix(u, v, k, i + 1) == nibble_conv_prefix(u, v, k, i) + term);
        assert((nibble_conv_prefix(u, v, k, i) + term) * pow16(k) ==
            nibble_conv_prefix(u, v, k, i) * pow16(k) + term * pow16(k)) by (nonlinear_arith);
        if i <= k && k - i < 16 {
            let j = (k - i) as nat;
            lemma_pow16_add(i, j);
            assert(i + j == k);
            assert(term * pow16(k) == nibble_bit(u, i) * (nibble_bit(v, j) * pow16(j)) * pow16(i))
                by (nonlinear_arith)
                requires term == nibble_bit(u, i) * nibble_bit(v, j),
                    pow16(k) == pow16(i) * pow16(j);
            assert(spaced4_val(v, j + 1) == spaced4_val(v, j) + nibble_bit(v, j) * pow16(j));
            if k == i {
                assert(j == 0 && spaced4_val(v, 0) == 0);
                assert(nibble_bit(u, i) * 0nat * pow16(i) == 0nat) by (nonlinear_arith);
            }
            assert(nibble_bit(u, i) * spaced4_val(v, j + 1) * pow16(i) ==
                nibble_bit(u, i) * spaced4_val(v, j) * pow16(i) +
                nibble_bit(u, i) * (nibble_bit(v, j) * pow16(j)) * pow16(i))
                by (nonlinear_arith)
                requires spaced4_val(v, j + 1) == spaced4_val(v, j) + nibble_bit(v, j) * pow16(j);
        } else {
            assert(0nat * pow16(k) == 0nat) by (nonlinear_arith);
            assert(term * pow16(k) == 0);
        }
    }
}

proof fn lemma_spaced4_mul_poly(u: u64, v: u64, m: nat)
    requires
        m <= 16,
    ensures
        spaced4_val(u, m) * spaced4_val(v, 16) == conv_poly_sum_partial(u, v, m, 31),
    decreases m,
{
    if m == 0 {
        lemma_conv_poly_sum_partial_zero(u, v, 31);
        assert(0nat * spaced4_val(v, 16) == 0nat) by (nonlinear_arith);
    } else {
        let i = (m - 1) as nat;
        lemma_spaced4_mul_poly(u, v, i);
        lemma_single_term_conv(u, v, i, 31);
        assert(31 >= i + 16);
        assert((spaced4_val(u, i) + nibble_bit(u, i) * pow16(i)) * spaced4_val(v, 16) ==
            spaced4_val(u, i) * spaced4_val(v, 16) + nibble_bit(u, i) * spaced4_val(v, 16) * pow16(i))
            by (nonlinear_arith);
    }
}

proof fn lemma_conv_poly_sum_partial_zero(u: u64, v: u64, hi: nat)
    ensures
        conv_poly_sum_partial(u, v, 0, hi) == 0,
    decreases hi,
{
    if hi > 0 {
        let k = (hi - 1) as nat;
        lemma_conv_poly_sum_partial_zero(u, v, k);
        assert(0nat * pow16(k) == 0nat) by (nonlinear_arith);
    }
}

proof fn lemma_conv_poly_sum_eq_partial(u: u64, v: u64, hi: nat)
    ensures
        conv_poly_sum(u, v, hi) == conv_poly_sum_partial(u, v, 16, hi),
    decreases hi,
{
    if hi > 0 {
        lemma_conv_poly_sum_eq_partial(u, v, (hi - 1) as nat);
    }
}

/// Low nibbles `0..k` (for `k <= 15`) have strictly `< pow16(k)` total sum (zero carry into nibble `k`).
proof fn lemma_conv_poly_low_bound(u: u64, v: u64, k: nat)
    requires
        k <= 15,
    ensures
        conv_poly_sum(u, v, k) < pow16(k),
    decreases k,
{
    if k == 0 {
    } else {
        let j = (k - 1) as nat;
        lemma_conv_poly_low_bound(u, v, j);
        lemma_nibble_conv_prefix_bound(u, v, j, 16);
        assert(nibble_conv(u, v, j) <= 15);
        assert(pow16(k) == 16 * pow16(j));
        assert(conv_poly_sum(u, v, j) + nibble_conv(u, v, j) * pow16(j) < 16 * pow16(j))
            by (nonlinear_arith)
            requires conv_poly_sum(u, v, j) < pow16(j), nibble_conv(u, v, j) <= 15;
    }
}

/// High nibbles `k+1..31` are a multiple of `pow16(k + 1)`.
proof fn lemma_conv_poly_split(u: u64, v: u64, k: nat, hi: nat) -> (q: nat)
    requires
        k < hi,
    ensures
        conv_poly_sum(u, v, hi) ==
            conv_poly_sum(u, v, k) + nibble_conv(u, v, k) * pow16(k) + q * pow16(k + 1),
    decreases hi,
{
    if hi == k + 1 {
        assert(conv_poly_sum(u, v, k + 1) ==
            conv_poly_sum(u, v, k) + nibble_conv(u, v, k) * pow16(k) + 0 * pow16(k + 1));
        0
    } else {
        let j = (hi - 1) as nat;
        let q0 = lemma_conv_poly_split(u, v, k, j);
        let diff = (j - (k + 1)) as nat;
        lemma_pow16_add(k + 1, diff);
        assert((k + 1) + diff == j);
        let q1: nat = q0 + nibble_conv(u, v, j) * pow16(diff);
        assert(conv_poly_sum(u, v, hi) ==
            conv_poly_sum(u, v, k) + nibble_conv(u, v, k) * pow16(k) + q1 * pow16(k + 1))
            by (nonlinear_arith)
            requires
                conv_poly_sum(u, v, hi) == conv_poly_sum(u, v, j) + nibble_conv(u, v, j) * pow16(j),
                conv_poly_sum(u, v, j) == conv_poly_sum(u, v, k) + nibble_conv(u, v, k) * pow16(k) + q0 * pow16(k + 1),
                pow16(j) == pow16(k + 1) * pow16(diff),
                q1 == q0 + nibble_conv(u, v, j) * pow16(diff);
        q1
    }
}

proof fn lemma_u64_shr_4k(w: u64, k: nat)
    requires
        k < 16,
    ensures
        ((w >> ((4 * k) as u64)) as nat) == (w as nat) / pow16(k),
    decreases k,
{
    if k == 0 {
        assert((w >> 0u64) == w) by (bit_vector);
        assert(pow16(0) == 1);
    } else {
        let m = (k - 1) as nat;
        let w4: u64 = w >> 4u64;
        lemma_u64_shr_4k(w4, m);
        let mu = (4 * m) as u64;
        let ku = (4 * k) as u64;
        assert(((w >> 4u64) >> mu) == (w >> ku)) by (bit_vector)
            requires mu < 60u64, ku == add(mu, 4u64);
        assert((w4 as nat) == (w as nat) / 16nat) by {
            assert((w >> 4u64) == w / 16u64) by (bit_vector);
        };
        lemma_pow16_pos(m);
        let pm = pow16(m);
        div_mod::lemma_div_denominator(w as int, 16, pm as int);
        assert(pow16(k) == 16 * pm);
    }
}

/// Exact bit `4 * k` of `u.wrapping_mul(v)` for 4-spaced operands `u, v`.
proof fn lemma_spaced4_mul_bit(u: u64, v: u64, k: nat)
    requires
        is_spaced4(u),
        is_spaced4(v),
        k < 16,
    ensures
        bit64(u.wrapping_mul(v), 4 * k) == (nibble_conv(u, v, k) % 2 == 1),
{
    lemma_spaced4_val_eq_u64(u, 16);
    lemma_spaced4_val_eq_u64(v, 16);
    lemma_spaced4_mul_poly(u, v, 16);
    lemma_conv_poly_sum_eq_partial(u, v, 31);
    let prod_nat: nat = (u as nat) * (v as nat);
    assert(prod_nat == conv_poly_sum(u, v, 31));
    lemma_conv_poly_low_bound(u, v, k);
    let q = lemma_conv_poly_split(u, v, k, 31);
    let low = conv_poly_sum(u, v, k);
    let c = nibble_conv(u, v, k);
    let p_k = pow16(k);
    lemma_pow16_pos(k);
    lemma_pow16_16();
    let p_rem = pow16((16 - k) as nat);
    let p_rem_prev = pow16((15 - k) as nat);
    lemma_pow16_pos((15 - k) as nat);
    assert(p_rem == 16 * p_rem_prev);
    lemma_pow16_add(k, (16 - k) as nat);
    assert(pow16(16) == p_k * p_rem);
    let w: u64 = u.wrapping_mul(v);
    assert((w as nat) == prod_nat % pow16(16));
    assert(pow16(k + 1) == 16 * p_k);
    let d: nat = c + 16 * q;
    assert(prod_nat == low + d * p_k) by (nonlinear_arith)
        requires prod_nat == low + c * p_k + q * (16 * p_k), d == c + 16 * q;
    // Decompose `d = q_top * p_rem + r_mid` with `r_mid < p_rem`.
    let q_top: nat = d / p_rem;
    let r_mid: nat = d % p_rem;
    assert(d == q_top * p_rem + r_mid && r_mid < p_rem) by (nonlinear_arith)
        requires p_rem >= 16, q_top == d / p_rem, r_mid == d % p_rem;
    assert(prod_nat == q_top * (p_k * p_rem) + (low + r_mid * p_k)) by (nonlinear_arith)
        requires prod_nat == low + d * p_k, d == q_top * p_rem + r_mid;
    assert(low + r_mid * p_k < p_k * p_rem) by (nonlinear_arith)
        requires low < p_k, r_mid < p_rem, p_k >= 1;
    let rem_val: nat = low + r_mid * p_k;
    let mod_val: nat = p_k * p_rem;
    div_mod::lemma_mod_multiples_vanish(q_top as int, rem_val as int, mod_val as int);
    div_mod::lemma_small_mod(rem_val, mod_val);
    assert((w as nat) == rem_val);
    let w_div_k: nat = (w as nat) / p_k;
    assert(w_div_k == r_mid) by (nonlinear_arith)
        requires w_div_k == (w as nat) / p_k, (w as nat) == low + r_mid * p_k, low < p_k, p_k >= 1;
    // Since `d = c + 16*q` and `d = q_top * (16 * p_rem_prev) + r_mid`, `r_mid` and `c` have the same parity!
    assert(r_mid + 2 * (8 * q_top * p_rem_prev) == c + 2 * (8 * q)) by (nonlinear_arith)
        requires d == c + 16 * q, d == q_top * (16 * p_rem_prev) + r_mid;
    assert(r_mid % 2 == c % 2) by {
        let a2: nat = 8 * q_top * p_rem_prev;
        let b2: nat = 8 * q;
        assert(r_mid + 2 * a2 == c + 2 * b2);
    };
    lemma_u64_shr_4k(w, k);
    let s = (4 * k) as u64;
    let shifted: u64 = w >> s;
    assert(((shifted & 1u64) == 1u64) == ((shifted as nat) % 2 == 1)) by (bit_vector);
}

// ============================================================================
// Connect `clmul_low` and `clmul` to `clmul_spec`
// ============================================================================

pub open spec fn clmul_low_spec(a: u64, b: u64) -> u64 {
    let m0: u64 = 0x1111_1111_1111_1111u64;
    let m1: u64 = m0 << 1u64;
    let m2: u64 = m0 << 2u64;
    let m3: u64 = m0 << 3u64;
    let (x0, x1, x2, x3) = (a & m0, a & m1, a & m2, a & m3);
    let (y0, y1, y2, y3) = (b & m0, b & m1, b & m2, b & m3);
    let z0 = x0.wrapping_mul(y0) ^ x1.wrapping_mul(y3) ^ x2.wrapping_mul(y2) ^ x3.wrapping_mul(y1);
    let z1 = x0.wrapping_mul(y1) ^ x1.wrapping_mul(y0) ^ x2.wrapping_mul(y3) ^ x3.wrapping_mul(y2);
    let z2 = x0.wrapping_mul(y2) ^ x1.wrapping_mul(y1) ^ x2.wrapping_mul(y0) ^ x3.wrapping_mul(y3);
    let z3 = x0.wrapping_mul(y3) ^ x1.wrapping_mul(y2) ^ x2.wrapping_mul(y1) ^ x3.wrapping_mul(y0);
    (z0 & m0) | (z1 & m1) | (z2 & m2) | (z3 & m3)
}

/// Helper: for `p, q < 4`, bit `4*k + c` of `(a & (M0 << p)).wrapping_mul(b & (M0 << q))`
/// when `(p + q) % 4 == c`.
proof fn lemma_class_prod_bit(a: u64, b: u64, p: nat, q: nat, k: nat)
    requires
        p < 4,
        q < 4,
        k < 16,
    ensures
        bit64(
            (a & (M0_U64 << (p as u64))).wrapping_mul(b & (M0_U64 << (q as u64))),
            4 * k + ((p + q) % 4),
        ) == (
            if p + q < 4 {
                nibble_conv((a >> (p as u64)) & M0_U64, (b >> (q as u64)) & M0_U64, k) % 2 == 1
            } else if k == 0 {
                false
            } else {
                nibble_conv((a >> (p as u64)) & M0_U64, (b >> (q as u64)) & M0_U64, (k - 1) as nat) % 2 == 1
            }
        ),
{
    let pu = p as u64;
    let qu = q as u64;
    let u: u64 = (a >> pu) & M0_U64;
    let v: u64 = (b >> qu) & M0_U64;
    assert(is_spaced4(u)) by (bit_vector) requires u == ((a >> pu) & M0_U64);
    assert(is_spaced4(v)) by (bit_vector) requires v == ((b >> qu) & M0_U64);
    let xp: u64 = a & (M0_U64 << pu);
    let yq: u64 = b & (M0_U64 << qu);
    assert(xp == (u << pu)) by (bit_vector) requires pu < 4u64, u == ((a >> pu) & M0_U64), xp == (a & (M0_U64 << pu));
    assert(yq == (v << qu)) by (bit_vector) requires qu < 4u64, v == ((b >> qu) & M0_U64), yq == (b & (M0_U64 << qu));
    let s = (p + q) as u64;
    let uv = u.wrapping_mul(v);
    assert(xp.wrapping_mul(yq) == (uv << s)) by {
        // `(u * 2^p) * (v * 2^q) == (u * v) * 2^(p+q)` mod 2^64.
        let p2: nat = (1u64 << pu) as nat;
        let q2: nat = (1u64 << qu) as nat;
        let s2: nat = (1u64 << s) as nat;
        assert((u << pu) as nat == (u as nat) * p2) by {
            assert((u << pu) == u.wrapping_mul(1u64 << pu)) by (bit_vector) requires pu < 4u64;
            assert(u <= M0_U64 && (1u64 << pu) <= 8u64) by (bit_vector)
                requires pu < 4u64, u == ((a >> pu) & M0_U64);
            assert((u as nat) * p2 <= (M0_U64 as nat) * 8nat) by (nonlinear_arith)
                requires (u as nat) <= (M0_U64 as nat), p2 <= 8nat;
            assert((M0_U64 as nat) * 8nat < 0x1_0000_0000_0000_0000nat);
        };
        assert((v << qu) as nat == (v as nat) * q2) by {
            assert((v << qu) == v.wrapping_mul(1u64 << qu)) by (bit_vector) requires qu < 4u64;
            assert(v <= M0_U64 && (1u64 << qu) <= 8u64) by (bit_vector)
                requires qu < 4u64, v == ((b >> qu) & M0_U64);
            assert((v as nat) * q2 <= (M0_U64 as nat) * 8nat) by (nonlinear_arith)
                requires (v as nat) <= (M0_U64 as nat), q2 <= 8nat;
            assert((M0_U64 as nat) * 8nat < 0x1_0000_0000_0000_0000nat);
        };
        assert(s2 == p2 * q2) by {
            assert((1u64 << s) == mul(1u64 << pu, 1u64 << qu) && (1u64 << pu) <= 8u64 && (1u64 << qu) <= 8u64)
                by (bit_vector)
                requires pu < 4u64, qu < 4u64, s == add(pu, qu);
            assert(((1u64 << s) as nat) == p2 * q2) by (nonlinear_arith)
                requires
                    (1u64 << s) == mul(1u64 << pu, 1u64 << qu),
                    p2 == (1u64 << pu) as nat,
                    q2 == (1u64 << qu) as nat,
                    p2 <= 8nat,
                    q2 <= 8nat;
        };
        assert((uv << s) == uv.wrapping_mul(1u64 << s)) by (bit_vector) requires s < 8u64;
        let m: nat = 0x1_0000_0000_0000_0000nat;
        assert((xp as nat) * (yq as nat) == ((u as nat) * (v as nat)) * s2) by (nonlinear_arith)
            requires
                (xp as nat) == (u as nat) * p2,
                (yq as nat) == (v as nat) * q2,
                s2 == p2 * q2;
        div_mod::lemma_mul_mod_noop_left(((u as nat) * (v as nat)) as int, s2 as int, m as int);
        assert(((xp as nat) * (yq as nat)) % m == (((uv as nat) * s2) % m));
    };
    let pos = (4 * k + ((p + q) % 4)) as u64;
    if p + q < 4 {
        lemma_spaced4_mul_bit(u, v, k);
        let k4 = (4 * k) as u64;
        assert((((uv << s) >> pos) & 1u64) == ((uv >> k4) & 1u64)) by (bit_vector)
            requires s < 4u64, k4 < 64u64, pos == k4 + s, pos < 64u64;
    } else if k == 0 {
        assert((((uv << s) >> pos) & 1u64) == 0u64) by (bit_vector)
            requires 4u64 <= s, s < 7u64, pos == s - 4u64;
    } else {
        lemma_spaced4_mul_bit(u, v, (k - 1) as nat);
        let k4 = (4 * (k - 1)) as u64;
        assert((((uv << s) >> pos) & 1u64) == ((uv >> k4) & 1u64)) by (bit_vector)
            requires 4u64 <= s, s < 7u64, k4 < 60u64, pos == k4 + s, pos < 64u64;
    }
}

proof fn lemma_bit_spaced_shift(x: u64, p: nat, j: nat)
    requires
        p < 4,
        j < 16,
    ensures
        bit64((x >> (p as u64)) & M0_U64, 4 * j) == bit64(x, 4 * j + p),
{
    let pu = p as u64;
    let j4 = (4 * j) as u64;
    let jp = (4 * j + p) as u64;
    assert((((((x >> pu) & M0_U64) >> j4) & 1u64) == 1u64) == (((x >> jp) & 1u64) == 1u64))
        by (bit_vector)
        requires pu < 4u64, j4 < 64u64, j4 % 4u64 == 0u64, jp == add(j4, pu), jp < 64u64;
}

proof fn lemma_nibble_conv_step(a: u64, b: u64, p: nat, q: nat, k: nat, i: nat)
    requires
        p < 4,
        q < 4,
        k < 16,
        i < 16,
    ensures
        (nibble_conv_prefix((a >> (p as u64)) & M0_U64, (b >> (q as u64)) & M0_U64, k, i + 1) % 2 == 1) ==
        ((nibble_conv_prefix((a >> (p as u64)) & M0_U64, (b >> (q as u64)) & M0_U64, k, i) % 2 == 1) !=
            (i <= k && bit64(a, 4 * i + p) && bit64(b, 4 * ((k - i) as nat) + q))),
{
    let u = (a >> (p as u64)) & M0_U64;
    let v = (b >> (q as u64)) & M0_U64;
    lemma_bit_spaced_shift(a, p, i);
    if i <= k {
        lemma_bit_spaced_shift(b, q, (k - i) as nat);
    }
    let prev = nibble_conv_prefix(u, v, k, i);
    let term: nat = if i <= k && k - i < 16 {
        nibble_bit(u, i) * nibble_bit(v, (k - i) as nat)
    } else {
        0
    };
    assert(nibble_conv_prefix(u, v, k, i + 1) == prev + term);
    assert(term == (if i <= k && bit64(a, 4 * i + p) && bit64(b, 4 * ((k - i) as nat) + q) { 1nat } else { 0nat }));
}

/// Partition `clmul_bit_prefix(a, b, pos, 4*m)` into the 4 residue classes `p in 0..4`.
proof fn lemma_clmul_bit_mod4_partition(a: u64, b: u64, k: nat, c: nat, m: nat)
    requires
        k < 16,
        c < 4,
        m <= 16,
    ensures
        clmul_bit_prefix(a, b, 4 * k + c, 4 * m) == (
            (nibble_conv_prefix((a >> 0u64) & M0_U64, (b >> (c as u64)) & M0_U64, k, m) % 2 == 1) !=
            (if 1 <= c {
                nibble_conv_prefix((a >> 1u64) & M0_U64, (b >> ((c - 1) as u64)) & M0_U64, k, m) % 2 == 1
            } else if k == 0 {
                false
            } else {
                nibble_conv_prefix((a >> 1u64) & M0_U64, (b >> ((c + 3) as u64)) & M0_U64, (k - 1) as nat, m) % 2 == 1
            }) !=
            (if 2 <= c {
                nibble_conv_prefix((a >> 2u64) & M0_U64, (b >> ((c - 2) as u64)) & M0_U64, k, m) % 2 == 1
            } else if k == 0 {
                false
            } else {
                nibble_conv_prefix((a >> 2u64) & M0_U64, (b >> ((c + 2) as u64)) & M0_U64, (k - 1) as nat, m) % 2 == 1
            }) !=
            (if 3 <= c {
                nibble_conv_prefix((a >> 3u64) & M0_U64, (b >> ((c - 3) as u64)) & M0_U64, k, m) % 2 == 1
            } else if k == 0 {
                false
            } else {
                nibble_conv_prefix((a >> 3u64) & M0_U64, (b >> ((c + 1) as u64)) & M0_U64, (k - 1) as nat, m) % 2 == 1
            })
        ),
    decreases m,
{
    if m == 0 {
    } else {
        let i = (m - 1) as nat;
        lemma_clmul_bit_mod4_partition(a, b, k, c, i);
        let pos = 4 * k + c;
        lemma_nibble_conv_step(a, b, 0, c, k, i);
        if 1 <= c {
            lemma_nibble_conv_step(a, b, 1, (c - 1) as nat, k, i);
        } else if k > 0 {
            lemma_nibble_conv_step(a, b, 1, c + 3, (k - 1) as nat, i);
        }
        if 2 <= c {
            lemma_nibble_conv_step(a, b, 2, (c - 2) as nat, k, i);
        } else if k > 0 {
            lemma_nibble_conv_step(a, b, 2, c + 2, (k - 1) as nat, i);
        }
        if 3 <= c {
            lemma_nibble_conv_step(a, b, 3, (c - 3) as nat, k, i);
        } else if k > 0 {
            lemma_nibble_conv_step(a, b, 3, c + 1, (k - 1) as nat, i);
        }
        assert(4 * m == 4 * i + 4);
        assert(clmul_bit_prefix(a, b, pos, 4 * i + 1) == (clmul_bit_prefix(a, b, pos, 4 * i) !=
            (4 * i <= pos && bit64(a, 4 * i) && bit64(b, (pos - 4 * i) as nat))));
        assert(clmul_bit_prefix(a, b, pos, 4 * i + 2) == (clmul_bit_prefix(a, b, pos, 4 * i + 1) !=
            (4 * i + 1 <= pos && bit64(a, 4 * i + 1) && bit64(b, (pos - (4 * i + 1)) as nat))));
        assert(clmul_bit_prefix(a, b, pos, 4 * i + 3) == (clmul_bit_prefix(a, b, pos, 4 * i + 2) !=
            (4 * i + 2 <= pos && bit64(a, 4 * i + 2) && bit64(b, (pos - (4 * i + 2)) as nat))));
        assert(clmul_bit_prefix(a, b, pos, 4 * i + 4) == (clmul_bit_prefix(a, b, pos, 4 * i + 3) !=
            (4 * i + 3 <= pos && bit64(a, 4 * i + 3) && bit64(b, (pos - (4 * i + 3)) as nat))));
    }
}

pub proof fn lemma_clmul_low_eq_spec(a: u64, b: u64)
    ensures
        clmul_low_spec(a, b) == (clmul_spec(a, b) as u64),
{
    let m0: u64 = M0_U64;
    let m1: u64 = m0 << 1u64;
    let m2: u64 = m0 << 2u64;
    let m3: u64 = m0 << 3u64;
    let (x0, x1, x2, x3) = (a & m0, a & m1, a & m2, a & m3);
    let (y0, y1, y2, y3) = (b & m0, b & m1, b & m2, b & m3);
    let z0 = x0.wrapping_mul(y0) ^ x1.wrapping_mul(y3) ^ x2.wrapping_mul(y2) ^ x3.wrapping_mul(y1);
    let z1 = x0.wrapping_mul(y1) ^ x1.wrapping_mul(y0) ^ x2.wrapping_mul(y3) ^ x3.wrapping_mul(y2);
    let z2 = x0.wrapping_mul(y2) ^ x1.wrapping_mul(y1) ^ x2.wrapping_mul(y0) ^ x3.wrapping_mul(y3);
    let z3 = x0.wrapping_mul(y3) ^ x1.wrapping_mul(y2) ^ x2.wrapping_mul(y1) ^ x3.wrapping_mul(y0);
    let res = (z0 & m0) | (z1 & m1) | (z2 & m2) | (z3 & m3);
    assert(res == clmul_low_spec(a, b));
    assert(M0_U64 == (M0_U64 << 0u64)) by (bit_vector);
    let cl_lo: u64 = #[verifier::truncate] (clmul_spec(a, b) as u64);
    assert forall|pos: nat| pos < 64 implies bit64(res, pos) == bit64(cl_lo, pos) by {
        let k: nat = pos / 4;
        let c: nat = pos % 4;
        assert(pos == 4 * k + c && k < 16 && c < 4);
        let posu = pos as u64;
        // Connect bit `pos` of `clmul_spec(a, b) as u64` with `clmul_bit(a, b, pos)`.
        lemma_clmul_spec_bit(a, b, pos);
        let p = clmul_spec(a, b);
        assert((((p as u64 >> posu) & 1u64) == 1u64) == (((p >> (posu as u128)) & 1u128) == 1u128))
            by (bit_vector)
            requires posu < 64u64;
        lemma_clmul_bit_mod4_partition(a, b, k, c, 16);
        if c == 0 {
            assert((((res >> posu) & 1u64) == 1u64) == (((z0 >> posu) & 1u64) == 1u64)) by (bit_vector)
                requires posu < 64u64, posu % 4u64 == 0u64,
                    res == ((z0 & m0) | (z1 & m1) | (z2 & m2) | (z3 & m3)),
                    m0 == M0_U64, m1 == (m0 << 1u64), m2 == (m0 << 2u64), m3 == (m0 << 3u64);
            lemma_bit64_xor(x0.wrapping_mul(y0) ^ x1.wrapping_mul(y3) ^ x2.wrapping_mul(y2), x3.wrapping_mul(y1), pos);
            lemma_bit64_xor(x0.wrapping_mul(y0) ^ x1.wrapping_mul(y3), x2.wrapping_mul(y2), pos);
            lemma_bit64_xor(x0.wrapping_mul(y0), x1.wrapping_mul(y3), pos);
            lemma_class_prod_bit(a, b, 0, 0, k);
            lemma_class_prod_bit(a, b, 1, 3, k);
            lemma_class_prod_bit(a, b, 2, 2, k);
            lemma_class_prod_bit(a, b, 3, 1, k);
        } else if c == 1 {
            assert((((res >> posu) & 1u64) == 1u64) == (((z1 >> posu) & 1u64) == 1u64)) by (bit_vector)
                requires posu < 64u64, posu % 4u64 == 1u64,
                    res == ((z0 & m0) | (z1 & m1) | (z2 & m2) | (z3 & m3)),
                    m0 == M0_U64, m1 == (m0 << 1u64), m2 == (m0 << 2u64), m3 == (m0 << 3u64);
            lemma_bit64_xor(x0.wrapping_mul(y1) ^ x1.wrapping_mul(y0) ^ x2.wrapping_mul(y3), x3.wrapping_mul(y2), pos);
            lemma_bit64_xor(x0.wrapping_mul(y1) ^ x1.wrapping_mul(y0), x2.wrapping_mul(y3), pos);
            lemma_bit64_xor(x0.wrapping_mul(y1), x1.wrapping_mul(y0), pos);
            lemma_class_prod_bit(a, b, 0, 1, k);
            lemma_class_prod_bit(a, b, 1, 0, k);
            lemma_class_prod_bit(a, b, 2, 3, k);
            lemma_class_prod_bit(a, b, 3, 2, k);
        } else if c == 2 {
            assert((((res >> posu) & 1u64) == 1u64) == (((z2 >> posu) & 1u64) == 1u64)) by (bit_vector)
                requires posu < 64u64, posu % 4u64 == 2u64,
                    res == ((z0 & m0) | (z1 & m1) | (z2 & m2) | (z3 & m3)),
                    m0 == M0_U64, m1 == (m0 << 1u64), m2 == (m0 << 2u64), m3 == (m0 << 3u64);
            lemma_bit64_xor(x0.wrapping_mul(y2) ^ x1.wrapping_mul(y1) ^ x2.wrapping_mul(y0), x3.wrapping_mul(y3), pos);
            lemma_bit64_xor(x0.wrapping_mul(y2) ^ x1.wrapping_mul(y1), x2.wrapping_mul(y0), pos);
            lemma_bit64_xor(x0.wrapping_mul(y2), x1.wrapping_mul(y1), pos);
            lemma_class_prod_bit(a, b, 0, 2, k);
            lemma_class_prod_bit(a, b, 1, 1, k);
            lemma_class_prod_bit(a, b, 2, 0, k);
            lemma_class_prod_bit(a, b, 3, 3, k);
        } else {
            assert((((res >> posu) & 1u64) == 1u64) == (((z3 >> posu) & 1u64) == 1u64)) by (bit_vector)
                requires posu < 64u64, posu % 4u64 == 3u64,
                    res == ((z0 & m0) | (z1 & m1) | (z2 & m2) | (z3 & m3)),
                    m0 == M0_U64, m1 == (m0 << 1u64), m2 == (m0 << 2u64), m3 == (m0 << 3u64);
            lemma_bit64_xor(x0.wrapping_mul(y3) ^ x1.wrapping_mul(y2) ^ x2.wrapping_mul(y1), x3.wrapping_mul(y0), pos);
            lemma_bit64_xor(x0.wrapping_mul(y3) ^ x1.wrapping_mul(y2), x2.wrapping_mul(y1), pos);
            lemma_bit64_xor(x0.wrapping_mul(y3), x1.wrapping_mul(y2), pos);
            lemma_class_prod_bit(a, b, 0, 3, k);
            lemma_class_prod_bit(a, b, 1, 2, k);
            lemma_class_prod_bit(a, b, 2, 1, k);
            lemma_class_prod_bit(a, b, 3, 0, k);
        }
    };
    lemma_u64_ext(res, cl_lo);
}

pub fn clmul_low(a: u64, b: u64) -> (out: u64)
    ensures
        out == (clmul_spec(a, b) as u64),
        out == clmul_low_spec(a, b),
{
    let m0: u64 = 0x1111_1111_1111_1111;
    let m1: u64 = m0 << 1;
    let m2: u64 = m0 << 2;
    let m3: u64 = m0 << 3;
    let (x0, x1, x2, x3) = (a & m0, a & m1, a & m2, a & m3);
    let (y0, y1, y2, y3) = (b & m0, b & m1, b & m2, b & m3);
    let z0 = x0.wrapping_mul(y0) ^ x1.wrapping_mul(y3) ^ x2.wrapping_mul(y2) ^ x3.wrapping_mul(y1);
    let z1 = x0.wrapping_mul(y1) ^ x1.wrapping_mul(y0) ^ x2.wrapping_mul(y3) ^ x3.wrapping_mul(y2);
    let z2 = x0.wrapping_mul(y2) ^ x1.wrapping_mul(y1) ^ x2.wrapping_mul(y0) ^ x3.wrapping_mul(y3);
    let z3 = x0.wrapping_mul(y3) ^ x1.wrapping_mul(y2) ^ x2.wrapping_mul(y1) ^ x3.wrapping_mul(y0);
    let out = (z0 & m0) | (z1 & m1) | (z2 & m2) | (z3 & m3);
    proof {
        lemma_clmul_low_eq_spec(a, b);
    }
    out
}

/// Bit reversal of a 64-bit word (exact bit-swap implementation matching `u64::reverse_bits`).
pub open spec fn rev64_spec(x: u64) -> u64 {
    let x = ((x & 0x5555_5555_5555_5555u64) << 1u64) | ((x >> 1u64) & 0x5555_5555_5555_5555u64);
    let x = ((x & 0x3333_3333_3333_3333u64) << 2u64) | ((x >> 2u64) & 0x3333_3333_3333_3333u64);
    let x = ((x & 0x0F0F_0F0F_0F0F_0F0Fu64) << 4u64) | ((x >> 4u64) & 0x0F0F_0F0F_0F0F_0F0Fu64);
    let x = ((x & 0x00FF_00FF_00FF_00FFu64) << 8u64) | ((x >> 8u64) & 0x00FF_00FF_00FF_00FFu64);
    let x = ((x & 0x0000_FFFF_0000_FFFFu64) << 16u64) | ((x >> 16u64) & 0x0000_FFFF_0000_FFFFu64);
    (x << 32u64) | (x >> 32u64)
}

proof fn lemma_rev64_bit(x: u64, i: nat)
    requires
        i < 64,
    ensures
        bit64(rev64_spec(x), i) == bit64(x, (63 - i) as nat),
{
    let iu = i as u64;
    let ju = (63 - i) as u64;
    assert((((rev64_spec(x) >> iu) & 1u64) == 1u64) == (((x >> ju) & 1u64) == 1u64))
        by (bit_vector)
        requires iu < 64u64, ju == 63u64 - iu;
}

pub fn rev64(x: u64) -> (out: u64)
    ensures
        out == rev64_spec(x),
{
    let x = ((x & 0x5555_5555_5555_5555) << 1) | ((x >> 1) & 0x5555_5555_5555_5555);
    let x = ((x & 0x3333_3333_3333_3333) << 2) | ((x >> 2) & 0x3333_3333_3333_3333);
    let x = ((x & 0x0F0F_0F0F_0F0F_0F0F) << 4) | ((x >> 4) & 0x0F0F_0F0F_0F0F_0F0F);
    let x = ((x & 0x00FF_00FF_00FF_00FF) << 8) | ((x >> 8) & 0x00FF_00FF_00FF_00FF);
    let x = ((x & 0x0000_FFFF_0000_FFFF) << 16) | ((x >> 16) & 0x0000_FFFF_0000_FFFF);
    (x << 32) | (x >> 32)
}

/// Reversing indices `i -> 63 - i` maps `clmul_bit_prefix(rev(a), rev(b), k, m)` to the
/// high suffix `[64 - m, 64)` of `clmul_bit_prefix(a, b, 126 - k, _)`.
proof fn lemma_clmul_bit_rev_range(a: u64, b: u64, k: nat, m: nat)
    requires
        k < 63,
        m <= 64,
    ensures
        clmul_bit_prefix(rev64_spec(a), rev64_spec(b), k, m) ==
            (clmul_bit_prefix(a, b, (126 - k) as nat, 64) !=
             clmul_bit_prefix(a, b, (126 - k) as nat, (64 - m) as nat)),
    decreases m,
{
    if m == 0 {
    } else {
        let i = (m - 1) as nat;
        lemma_clmul_bit_rev_range(a, b, k, i);
        let u = (63 - i) as nat;
        let target = (126 - k) as nat;
        lemma_rev64_bit(a, i);
        if i <= k {
            let j = (k - i) as nat;
            lemma_rev64_bit(b, j);
            assert(u <= target && target - u == 63 - j);
        } else {
            assert(target - u >= 64);
        }
    }
}

pub fn clmul(a: u64, b: u64) -> (out: u128)
    ensures
        out == clmul_spec(a, b),
{
    let low = clmul_low(a, b);
    let high = rev64(clmul_low(rev64(a), rev64(b))) >> 1;
    let out = ((high as u128) << 64) | (low as u128);
    proof {
        let ra = rev64_spec(a);
        let rb = rev64_spec(b);
        let rprod = clmul_low_spec(ra, rb);
        assert(rprod == (clmul_spec(ra, rb) as u64));
        assert forall|pos: nat| pos < 128 implies bit128(out, pos) == bit128(clmul_spec(a, b), pos) by {
            lemma_clmul_spec_bit(a, b, pos);
            if pos < 64 {
                let pu = pos as u64;
                assert((((out >> (pu as u128)) & 1u128) == 1u128) == (((low >> pu) & 1u64) == 1u64))
                    by (bit_vector)
                    requires pu < 64u64, out == (((high as u128) << 64u128) | (low as u128));
                let p = clmul_spec(a, b);
                assert((((low >> pu) & 1u64) == 1u64) == (((p >> (pu as u128)) & 1u128) == 1u128))
                    by (bit_vector)
                    requires pu < 64u64, low == (p as u64);
            } else if pos == 127 {
                assert(((out >> 127u128) & 1u128) == 0u128) by (bit_vector)
                    requires high == (rev64_spec(rprod) >> 1u64),
                        out == (((high as u128) << 64u128) | (low as u128));
                lemma_clmul_bit_prefix_outside(a, b, 127, 0, 64);
            } else {
                let m = (pos - 64) as nat;
                let k = (62 - m) as nat;
                let mu = m as u64;
                let pu = pos as u128;
                assert((((out >> pu) & 1u128) == 1u128) == (((high >> mu) & 1u64) == 1u64))
                    by (bit_vector)
                    requires mu < 63u64, pu == (mu as u128) + 64u128,
                        out == (((high as u128) << 64u128) | (low as u128));
                let m1 = (m + 1) as u64;
                assert((((high >> mu) & 1u64) == 1u64) == (((rev64_spec(rprod) >> m1) & 1u64) == 1u64))
                    by (bit_vector)
                    requires mu < 63u64, m1 == mu + 1u64, high == (rev64_spec(rprod) >> 1u64);
                lemma_rev64_bit(rprod, m + 1);
                assert(63 - (m + 1) == k);
                let ku = k as u64;
                let rp = clmul_spec(ra, rb);
                assert((((rprod >> ku) & 1u64) == 1u64) == (((rp >> (ku as u128)) & 1u128) == 1u128))
                    by (bit_vector)
                    requires ku < 64u64, rprod == (rp as u64);
                lemma_clmul_spec_bit(ra, rb, k);
                lemma_clmul_bit_rev_range(a, b, k, 64);
                assert(126 - k == pos);
            }
        };
        lemma_u128_ext(out, clmul_spec(a, b));
    }
    out
}

pub fn base_mul(left: u64, right: u64) -> (out: u64)
    ensures
        out == k_mul_spec(left, right),
        out == ref_reduce_spec(clmul_spec(left, right)),
{
    reduce(clmul(left, right))
}

// ============================================================================
// Ring axioms for K = GF(2^64)
// ============================================================================

proof fn lemma_clmul_bit_xor_left(a: u64, b: u64, c: u64, k: nat, hi: nat)
    requires
        k < 128,
        hi <= 64,
    ensures
        clmul_bit_prefix(a ^ b, c, k, hi) ==
            (clmul_bit_prefix(a, c, k, hi) != clmul_bit_prefix(b, c, k, hi)),
    decreases hi,
{
    if hi > 0 {
        let i = (hi - 1) as nat;
        lemma_clmul_bit_xor_left(a, b, c, k, i);
        lemma_bit64_xor(a, b, i);
    }
}

pub proof fn lemma_clmul_xor_left(a: u64, b: u64, c: u64)
    ensures
        clmul_spec(a ^ b, c) == (clmul_spec(a, c) ^ clmul_spec(b, c)),
{
    assert forall|k: nat| k < 128 implies
        bit128(clmul_spec(a ^ b, c), k) == bit128(clmul_spec(a, c) ^ clmul_spec(b, c), k) by {
        lemma_clmul_spec_bit(a ^ b, c, k);
        lemma_clmul_spec_bit(a, c, k);
        lemma_clmul_spec_bit(b, c, k);
        lemma_clmul_bit_xor_left(a, b, c, k, 64);
        lemma_bit128_xor(clmul_spec(a, c), clmul_spec(b, c), k);
    };
    lemma_u128_ext(clmul_spec(a ^ b, c), clmul_spec(a, c) ^ clmul_spec(b, c));
}

proof fn lemma_clmul_bit_comm_range(a: u64, b: u64, k: nat, lo: nat, hi: nat)
    requires
        k < 128,
        lo <= hi <= 64,
        lo + hi == k + 1,
    ensures
        (clmul_bit_prefix(a, b, k, hi) != clmul_bit_prefix(a, b, k, lo)) ==
        (clmul_bit_prefix(b, a, k, hi) != clmul_bit_prefix(b, a, k, lo)),
    decreases hi - lo,
{
    if lo == hi {
    } else if hi == lo + 1 {
        assert(k == 2 * lo);
    } else {
        let i_lo = lo;
        let i_hi = (hi - 1) as nat;
        lemma_clmul_bit_comm_range(a, b, k, lo + 1, i_hi);
        assert(clmul_bit_prefix(a, b, k, hi) == (clmul_bit_prefix(a, b, k, i_hi) !=
            (i_hi <= k && bit64(a, i_hi) && bit64(b, i_lo))));
        assert(clmul_bit_prefix(a, b, k, lo + 1) == (clmul_bit_prefix(a, b, k, lo) !=
            (i_lo <= k && bit64(a, i_lo) && bit64(b, i_hi))));
        assert(clmul_bit_prefix(b, a, k, hi) == (clmul_bit_prefix(b, a, k, i_hi) !=
            (i_hi <= k && bit64(b, i_hi) && bit64(a, i_lo))));
        assert(clmul_bit_prefix(b, a, k, lo + 1) == (clmul_bit_prefix(b, a, k, lo) !=
            (i_lo <= k && bit64(b, i_lo) && bit64(a, i_hi))));
    }
}

pub proof fn lemma_clmul_comm(a: u64, b: u64)
    ensures
        clmul_spec(a, b) == clmul_spec(b, a),
{
    assert forall|k: nat| k < 128 implies bit128(clmul_spec(a, b), k) == bit128(clmul_spec(b, a), k) by {
        lemma_clmul_spec_bit(a, b, k);
        lemma_clmul_spec_bit(b, a, k);
        let lo: nat = if k < 64 { 0 } else { (k - 63) as nat };
        let hi: nat = if k < 64 { k + 1 } else { 64 };
        lemma_clmul_bit_prefix_outside(a, b, k, 0, lo);
        lemma_clmul_bit_prefix_outside(a, b, k, hi, 64);
        lemma_clmul_bit_prefix_outside(b, a, k, 0, lo);
        lemma_clmul_bit_prefix_outside(b, a, k, hi, 64);
        lemma_clmul_bit_comm_range(a, b, k, lo, hi);
    };
    lemma_u128_ext(clmul_spec(a, b), clmul_spec(b, a));
}

pub proof fn lemma_clmul_xor_right(a: u64, b: u64, c: u64)
    ensures
        clmul_spec(a, b ^ c) == (clmul_spec(a, b) ^ clmul_spec(a, c)),
{
    lemma_clmul_comm(a, b ^ c);
    lemma_clmul_xor_left(b, c, a);
    lemma_clmul_comm(b, a);
    lemma_clmul_comm(c, a);
}

pub proof fn lemma_clmul_zero_left(b: u64)
    ensures
        clmul_spec(0u64, b) == 0u128,
{
    assert forall|k: nat| k < 128 implies bit128(clmul_spec(0u64, b), k) == bit128(0u128, k) by {
        lemma_clmul_spec_bit(0u64, b, k);
        lemma_clmul_zero_bit(b, k, 64);
        let ku = k as u128;
        assert(((0u128 >> ku) & 1u128) == 0u128) by (bit_vector) requires ku < 128u128;
    };
    lemma_u128_ext(clmul_spec(0u64, b), 0u128);
}

proof fn lemma_clmul_zero_bit(b: u64, k: nat, hi: nat)
    requires
        hi <= 64,
    ensures
        clmul_bit_prefix(0u64, b, k, hi) == false,
    decreases hi,
{
    if hi > 0 {
        let i = (hi - 1) as nat;
        lemma_clmul_zero_bit(b, k, i);
        let iu = i as u64;
        assert(((0u64 >> iu) & 1u64) == 0u64) by (bit_vector) requires iu < 64u64;
    }
}

pub proof fn lemma_clmul_one_left(b: u64)
    ensures
        clmul_spec(1u64, b) == (b as u128),
{
    assert forall|k: nat| k < 128 implies bit128(clmul_spec(1u64, b), k) == bit128(b as u128, k) by {
        lemma_clmul_spec_bit(1u64, b, k);
        lemma_clmul_one_bit(b, k, 64);
        lemma_bit128_shift_u64(b, 0, k);
        assert(((b as u128) << 0u128) == (b as u128)) by (bit_vector);
    };
    lemma_u128_ext(clmul_spec(1u64, b), b as u128);
}

proof fn lemma_clmul_one_bit(b: u64, k: nat, hi: nat)
    requires
        1 <= hi <= 64,
    ensures
        clmul_bit_prefix(1u64, b, k, hi) == bit64(b, k),
    decreases hi,
{
    if hi == 1 {
        assert(clmul_bit_prefix(1u64, b, k, 0) == false);
        assert(((1u64 >> 0u64) & 1u64) == 1u64) by (bit_vector);
        assert(bit64(1u64, 0));
    } else {
        let i = (hi - 1) as nat;
        lemma_clmul_one_bit(b, k, i);
        let iu = i as u64;
        assert(((1u64 >> iu) & 1u64) == 0u64) by (bit_vector) requires 1u64 <= iu, iu < 64u64;
        assert(!bit64(1u64, i));
    }
}

pub proof fn lemma_k_mul_comm(a: u64, b: u64)
    ensures
        k_mul_spec(a, b) == k_mul_spec(b, a),
{
    lemma_clmul_comm(a, b);
}

pub proof fn lemma_k_mul_distrib_left(a: u64, b: u64, c: u64)
    ensures
        k_mul_spec(a ^ b, c) == (k_mul_spec(a, c) ^ k_mul_spec(b, c)),
{
    lemma_clmul_xor_left(a, b, c);
    lemma_reduce_matches_ref(clmul_spec(a ^ b, c));
    lemma_reduce_matches_ref(clmul_spec(a, c));
    lemma_reduce_matches_ref(clmul_spec(b, c));
    lemma_reduce_xor(clmul_spec(a, c), clmul_spec(b, c));
}

pub proof fn lemma_k_mul_distrib_right(a: u64, b: u64, c: u64)
    ensures
        k_mul_spec(a, b ^ c) == (k_mul_spec(a, b) ^ k_mul_spec(a, c)),
{
    lemma_k_mul_comm(a, b ^ c);
    lemma_k_mul_distrib_left(b, c, a);
    lemma_k_mul_comm(b, a);
    lemma_k_mul_comm(c, a);
}

pub proof fn lemma_k_mul_zero_left(b: u64)
    ensures
        k_mul_spec(0u64, b) == 0u64,
{
    lemma_clmul_zero_left(b);
    lemma_reduce_matches_ref(0u128);
    assert(reduce_spec(0u128) == 0u64) by (bit_vector);
}

pub proof fn lemma_k_mul_zero_right(a: u64)
    ensures
        k_mul_spec(a, 0u64) == 0u64,
{
    lemma_k_mul_comm(a, 0u64);
    lemma_k_mul_zero_left(a);
}

pub proof fn lemma_k_mul_one_left(b: u64)
    ensures
        k_mul_spec(1u64, b) == b,
{
    lemma_clmul_one_left(b);
    lemma_reduce_matches_ref(b as u128);
    assert(reduce_spec(b as u128) == b) by (bit_vector);
}

pub proof fn lemma_k_mul_one_right(a: u64)
    ensures
        k_mul_spec(a, 1u64) == a,
{
    lemma_k_mul_comm(a, 1u64);
    lemma_k_mul_one_left(a);
}

/// Shifting `a` left by 1 multiplies `clmul_spec(a, b)` by `x` (wrapping bit 63 to `b << 64`).
proof fn lemma_clmul_shl1(a: u64, b: u64)
    ensures
        clmul_spec(a << 1u64, b) ==
            ((clmul_spec(a, b) << 1u128) ^ (if bit64(a, 63) { (b as u128) << 64u128 } else { 0u128 })),
{
    let rhs: u128 = (clmul_spec(a, b) << 1u128) ^ (if bit64(a, 63) { (b as u128) << 64u128 } else { 0u128 });
    assert forall|k: nat| k < 128 implies bit128(clmul_spec(a << 1u64, b), k) == bit128(rhs, k) by {
        lemma_clmul_spec_bit(a << 1u64, b, k);
        let p = clmul_spec(a, b);
        if k == 0 {
            lemma_clmul_shl1_bit0(a, b, 64);
            assert(((rhs >> 0u128) & 1u128) == 0u128) by (bit_vector)
                requires rhs == ((p << 1u128) ^ (if ((a >> 63u64) & 1u64) == 1u64 { (b as u128) << 64u128 } else { 0u128 }));
        } else {
            lemma_clmul_shl1_bit(a, b, k, 64);
            lemma_clmul_spec_bit(a, b, (k - 1) as nat);
            let ku = k as u128;
            let k1 = (k - 1) as u128;
            assert((((p << 1u128) >> ku) & 1u128) == ((p >> k1) & 1u128)) by (bit_vector)
                requires 1u128 <= ku, ku < 128u128, k1 == sub(ku, 1u128);
            if bit64(a, 63) {
                lemma_bit128_xor(p << 1u128, (b as u128) << 64u128, k);
                if k >= 64 {
                    let du = (k - 64) as u64;
                    assert(((((b as u128) << 64u128) >> ku) & 1u128 == 1u128) == (((b >> du) & 1u64) == 1u64))
                        by (bit_vector)
                        requires 64u128 <= ku, ku < 128u128, du == sub(ku, 64u128) as u64;
                } else {
                    assert(((((b as u128) << 64u128) >> ku) & 1u128) == 0u128) by (bit_vector)
                        requires ku < 64u128;
                }
            } else {
                assert(((p << 1u128) ^ 0u128) == (p << 1u128)) by (bit_vector);
            }
        }
    };
    lemma_u128_ext(clmul_spec(a << 1u64, b), rhs);
}

proof fn lemma_clmul_shl1_bit0(a: u64, b: u64, hi: nat)
    requires
        hi <= 64,
    ensures
        clmul_bit_prefix(a << 1u64, b, 0, hi) == false,
    decreases hi,
{
    if hi > 0 {
        let i = (hi - 1) as nat;
        lemma_clmul_shl1_bit0(a, b, i);
        if i == 0 {
            assert((((a << 1u64) >> 0u64) & 1u64) == 0u64) by (bit_vector);
        }
    }
}

proof fn lemma_clmul_shl1_bit(a: u64, b: u64, k: nat, hi: nat)
    requires
        1 <= k < 128,
        1 <= hi <= 64,
    ensures
        clmul_bit_prefix(a << 1u64, b, k, hi) == clmul_bit_prefix(a, b, (k - 1) as nat, (hi - 1) as nat),
    decreases hi,
{
    if hi == 1 {
        assert(clmul_bit_prefix(a << 1u64, b, k, 0) == false);
        assert(clmul_bit_prefix(a, b, (k - 1) as nat, 0) == false);
        assert((((a << 1u64) >> 0u64) & 1u64) == 0u64) by (bit_vector);
        assert(!bit64(a << 1u64, 0));
    } else {
        let i = (hi - 1) as nat;
        lemma_clmul_shl1_bit(a, b, k, i);
        let iu = i as u64;
        let i1 = (i - 1) as u64;
        assert(((((a << 1u64) >> iu) & 1u64) == 1u64) == (((a >> i1) & 1u64) == 1u64)) by (bit_vector)
            requires 1u64 <= iu, iu < 64u64, i1 == sub(iu, 1u64);
        assert(bit64(a << 1u64, i) == bit64(a, (i - 1) as nat));
    }
}

/// Key lemma: `reduce(b << 64) == k_mul_spec(0x1B, b)`.
proof fn lemma_reduce_shl64(b: u64)
    ensures
        reduce_spec((b as u128) << 64u128) == k_mul_spec(0x1Bu64, b),
{
    // `clmul_spec(0x1B, b)` = `(b<<0) ^ (b<<1) ^ (b<<3) ^ (b<<4)`.
    let poly_b: u128 = (b as u128) ^ ((b as u128) << 1u128) ^ ((b as u128) << 3u128) ^ ((b as u128) << 4u128);
    assert forall|k: nat| k < 128 implies bit128(clmul_spec(0x1Bu64, b), k) == bit128(poly_b, k) by {
        lemma_clmul_spec_bit(0x1Bu64, b, k);
        lemma_clmul_0x1b_bit(b, k, 64);
        lemma_bit128_xor((b as u128) ^ ((b as u128) << 1u128) ^ ((b as u128) << 3u128), (b as u128) << 4u128, k);
        lemma_bit128_xor((b as u128) ^ ((b as u128) << 1u128), (b as u128) << 3u128, k);
        lemma_bit128_xor(b as u128, (b as u128) << 1u128, k);
        lemma_bit128_shift_u64(b, 0, k);
        lemma_bit128_shift_u64(b, 1, k);
        lemma_bit128_shift_u64(b, 3, k);
        lemma_bit128_shift_u64(b, 4, k);
        assert(((b as u128) << 0u128) == (b as u128)) by (bit_vector);
    };
    lemma_u128_ext(clmul_spec(0x1Bu64, b), poly_b);
    lemma_reduce_matches_ref(poly_b);
    assert(reduce_spec((b as u128) << 64u128) == reduce_spec(poly_b)) by (bit_vector)
        requires poly_b == ((b as u128) ^ ((b as u128) << 1u128) ^ ((b as u128) << 3u128) ^ ((b as u128) << 4u128));
}

proof fn lemma_clmul_0x1b_bit(b: u64, k: nat, hi: nat)
    requires
        5 <= hi <= 64,
    ensures
        clmul_bit_prefix(0x1Bu64, b, k, hi) == (
            bit64(b, k) !=
            (1 <= k && bit64(b, (k - 1) as nat)) !=
            (3 <= k && bit64(b, (k - 3) as nat)) !=
            (4 <= k && bit64(b, (k - 4) as nat))
        ),
    decreases hi,
{
    if hi == 5 {
        assert(((0x1Bu64 >> 0u64) & 1u64) == 1u64 && ((0x1Bu64 >> 1u64) & 1u64) == 1u64 &&
            ((0x1Bu64 >> 2u64) & 1u64) == 0u64 && ((0x1Bu64 >> 3u64) & 1u64) == 1u64 &&
            ((0x1Bu64 >> 4u64) & 1u64) == 1u64) by (bit_vector);
        assert(bit64(0x1Bu64, 0) && bit64(0x1Bu64, 1) && !bit64(0x1Bu64, 2) && bit64(0x1Bu64, 3) && bit64(0x1Bu64, 4));
        assert(clmul_bit_prefix(0x1Bu64, b, k, 0) == false);
        assert(clmul_bit_prefix(0x1Bu64, b, k, 1) == bit64(b, k));
        assert(clmul_bit_prefix(0x1Bu64, b, k, 2) == (bit64(b, k) != (1 <= k && bit64(b, (k - 1) as nat))));
        assert(clmul_bit_prefix(0x1Bu64, b, k, 3) == clmul_bit_prefix(0x1Bu64, b, k, 2));
        assert(clmul_bit_prefix(0x1Bu64, b, k, 4) == (clmul_bit_prefix(0x1Bu64, b, k, 3) != (3 <= k && bit64(b, (k - 3) as nat))));
    } else {
        let i = (hi - 1) as nat;
        lemma_clmul_0x1b_bit(b, k, i);
        let iu = i as u64;
        assert(((0x1Bu64 >> iu) & 1u64) == 0u64) by (bit_vector) requires 5u64 <= iu, iu < 64u64;
        assert(!bit64(0x1Bu64, i));
    }
}

/// Associativity with `x = K(2)`: `k_mul(k_mul(a, 2), b) == k_mul(k_mul(a, b), 2)`.
pub proof fn lemma_k_mul_assoc_x(a: u64, b: u64)
    ensures
        k_mul_spec(k_mul_spec(a, 2u64), b) == k_mul_spec(k_mul_spec(a, b), 2u64),
{
    lemma_times_x_eq_mul_2(a);
    let ka2: u64 = k_mul_spec(a, 2u64);
    let ax: u64 = (a << 1u64) ^ (if bit64(a, 63) { 0x1Bu64 } else { 0u64 });
    assert(ka2 == ax) by (bit_vector)
        requires ka2 == ((a << 1u64) ^ (0u64.wrapping_sub(a >> 63u64) & 0x1Bu64)),
            ax == ((a << 1u64) ^ (if ((a >> 63u64) & 1u64) == 1u64 { 0x1Bu64 } else { 0u64 }));
    lemma_k_mul_distrib_left(a << 1u64, if bit64(a, 63) { 0x1Bu64 } else { 0u64 }, b);
    lemma_clmul_shl1(a, b);
    let p = clmul_spec(a, b);
    lemma_reduce_matches_ref(clmul_spec(a << 1u64, b));
    lemma_reduce_matches_ref(p);
    lemma_reduce_matches_ref(p << 1u128);
    let wrap: u128 = if bit64(a, 63) { (b as u128) << 64u128 } else { 0u128 };
    lemma_reduce_xor(p << 1u128, wrap);
    if bit64(a, 63) {
        lemma_reduce_shl64(b);
    } else {
        lemma_k_mul_zero_left(b);
        assert(reduce_spec(0u128) == 0u64) by (bit_vector);
    }
    // `reduce_spec(wrap) == k_mul_spec(if bit64(a,63) { 0x1B } else { 0 }, b)`, so they cancel under XOR!
    let r1 = reduce_spec(p << 1u128);
    let r2 = reduce_spec(wrap);
    assert(((r1 ^ r2) ^ r2) == r1) by (bit_vector);
    assert(k_mul_spec(ax, b) == r1);
    // And bit 127 of `p = clmul_spec(a, b)` is 0, so `reduce_spec(p << 1) == times_x(reduce_spec(p))`!
    lemma_clmul_spec_bit(a, b, 127);
    lemma_clmul_bit_prefix_outside(a, b, 127, 0, 64);
    assert(((p >> 127u128) & 1u128) == 0u128 || ((p >> 127u128) & 1u128) == 1u128) by (bit_vector);
    assert(((p >> 127u128) & 1u128) == 0u128);
    lemma_times_x_eq_mul_2(reduce_spec(p));
    assert(reduce_spec(p << 1u128) == ((reduce_spec(p) << 1u64) ^ (0u64.wrapping_sub(reduce_spec(p) >> 63u64) & 0x1Bu64)))
        by (bit_vector)
        requires ((p >> 127u128) & 1u128) == 0u128;
}

proof fn lemma_k_mul_assoc_bounded(a: u64, b: u64, c: u64, bits: nat)
    requires
        bits <= 64,
        bits == 64 || (a >> (bits as u64)) == 0u64,
    ensures
        k_mul_spec(k_mul_spec(a, b), c) == k_mul_spec(a, k_mul_spec(b, c)),
    decreases bits,
{
    if bits == 0 {
        assert(a == 0u64) by (bit_vector) requires (a >> 0u64) == 0u64;
        lemma_k_mul_zero_left(b);
        lemma_k_mul_zero_left(c);
        lemma_k_mul_zero_left(k_mul_spec(b, c));
    } else {
        let a_hi: u64 = a >> 1u64;
        let a0: u64 = a & 1u64;
        let b1 = (bits - 1) as nat;
        if bits == 64 {
            assert((a_hi >> 63u64) == 0u64) by (bit_vector) requires a_hi == (a >> 1u64);
        } else {
            let bu = bits as u64;
            let b1u = b1 as u64;
            assert((a_hi >> b1u) == 0u64) by (bit_vector)
                requires 1u64 <= bu, bu < 64u64, b1u == sub(bu, 1u64), a_hi == (a >> 1u64), (a >> bu) == 0u64;
        }
        // `a == k_mul_spec(a_hi, 2) ^ a0` (since bit 63 of `a_hi` is 0!).
        lemma_times_x_eq_mul_2(a_hi);
        let ka2: u64 = k_mul_spec(a_hi, 2u64);
        assert((a_hi >> 63u64) == 0u64) by (bit_vector) requires a_hi == (a >> 1u64);
        assert(a == (ka2 ^ a0)) by (bit_vector)
            requires a_hi == (a >> 1u64), a0 == (a & 1u64),
                ka2 == ((a_hi << 1u64) ^ (0u64.wrapping_sub(a_hi >> 63u64) & 0x1Bu64));
        lemma_k_mul_assoc_bounded(a_hi, b, c, b1);
        // Step `k_mul(a_hi, 2)`:
        lemma_k_mul_assoc_x(a_hi, b);
        lemma_k_mul_assoc_x(k_mul_spec(a_hi, b), c);
        lemma_k_mul_comm(k_mul_spec(a_hi, b), 2u64);
        lemma_k_mul_comm(a_hi, 2u64);
        lemma_k_mul_assoc_x(a_hi, k_mul_spec(b, c));
        // Step `a0` (0 or 1):
        assert(a0 == 0u64 || a0 == 1u64) by (bit_vector) requires a0 == (a & 1u64);
        if a0 == 0u64 {
            lemma_k_mul_zero_left(b);
            lemma_k_mul_zero_left(c);
            lemma_k_mul_zero_left(k_mul_spec(b, c));
        } else {
            lemma_k_mul_one_left(b);
            lemma_k_mul_one_left(k_mul_spec(b, c));
        }
        lemma_k_mul_distrib_left(k_mul_spec(a_hi, 2u64), a0, b);
        lemma_k_mul_distrib_left(k_mul_spec(k_mul_spec(a_hi, 2u64), b), k_mul_spec(a0, b), c);
        lemma_k_mul_distrib_left(k_mul_spec(a_hi, 2u64), a0, k_mul_spec(b, c));
    }
}

/// Full associativity of multiplication in `K = GF(2^64)`.
pub proof fn lemma_k_mul_assoc(a: u64, b: u64, c: u64)
    ensures
        k_mul_spec(k_mul_spec(a, b), c) == k_mul_spec(a, k_mul_spec(b, c)),
{
    lemma_k_mul_assoc_bounded(a, b, c, 64);
}

pub proof fn lemma_k_pow_add(a: u64, m: nat, n: nat)
    ensures
        k_pow_spec(a, m + n) == k_mul_spec(k_pow_spec(a, m), k_pow_spec(a, n)),
    decreases n,
{
    reveal(k_pow_spec);
    if n == 0 {
        lemma_k_mul_one_right(k_pow_spec(a, m));
    } else {
        let n1 = (n - 1) as nat;
        lemma_k_pow_add(a, m, n1);
        lemma_k_mul_assoc(k_pow_spec(a, m), k_pow_spec(a, n1), a);
    }
}

pub proof fn lemma_k_pow_mul(a: u64, m: nat, n: nat)
    ensures
        k_pow_spec(k_pow_spec(a, m), n) == k_pow_spec(a, m * n),
    decreases n,
{
    reveal(k_pow_spec);
    if n == 0 {
        assert(m * 0nat == 0nat) by (nonlinear_arith);
    } else {
        let n1 = (n - 1) as nat;
        lemma_k_pow_mul(a, m, n1);
        lemma_k_pow_add(a, m * n1, m);
        assert(m * n == m * n1 + m) by (nonlinear_arith) requires n == n1 + 1;
    }
}

pub open spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

proof fn lemma_pow2_add(a: nat, b: nat)
    ensures
        pow2(a + b) == pow2(a) * pow2(b),
    decreases a,
{
    if a == 0 {
        assert(0nat + b == b);
        assert(1nat * pow2(b) == pow2(b)) by (nonlinear_arith);
    } else {
        let a1 = (a - 1) as nat;
        lemma_pow2_add(a1, b);
        assert(a1 + b == ((a + b) - 1) as nat);
        assert(2nat * (pow2(a1) * pow2(b)) == (2nat * pow2(a1)) * pow2(b)) by (nonlinear_arith);
    }
}

proof fn lemma_k_pow_zero(e: nat)
    requires
        e >= 1,
    ensures
        k_pow_spec(0u64, e) == 0u64,
{
    reveal(k_pow_spec);
    lemma_k_mul_zero_right(k_pow_spec(0u64, (e - 1) as nat));
}

proof fn lemma_k_pow_one(a: u64)
    ensures
        k_pow_spec(a, 1) == a,
{
    reveal(k_pow_spec);
    assert(k_pow_spec(a, 0) == 1u64);
    lemma_k_mul_one_left(a);
}

// ============================================================================
// Verified `K` struct (GF(2^64))
// ============================================================================

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct K(pub u64);

impl K {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    pub fn add_k(self, rhs: Self) -> (out: Self)
        ensures
            out.0 == k_add_spec(self.0, rhs.0),
    {
        Self(self.0 ^ rhs.0)
    }

    pub fn mul_k(self, rhs: Self) -> (out: Self)
        ensures
            out.0 == k_mul_spec(self.0, rhs.0),
    {
        Self(base_mul(self.0, rhs.0))
    }

    pub fn square(self) -> (out: Self)
        ensures
            out.0 == k_mul_spec(self.0, self.0),
    {
        Self(reduce(spread(self.0)))
    }

    pub fn sq_n(self, n: u32) -> (out: Self)
        requires
            n <= 64,
        ensures
            out.0 == k_pow_spec(self.0, pow2(n as nat)),
    {
        let mut v = self;
        let mut i: u32 = 0;
        proof {
            lemma_k_pow_one(self.0);
        }
        while i < n
            invariant
                0 <= i <= n <= 64,
                v.0 == k_pow_spec(self.0, pow2(i as nat)),
            decreases n - i,
        {
            let ghost prev_exp = pow2(i as nat);
            v = v.square();
            proof {
                lemma_k_pow_add(self.0, prev_exp, prev_exp);
                assert(pow2((i + 1) as nat) == prev_exp + prev_exp);
            }
            i = i + 1;
        }
        v
    }

    /// `self^(2^64 - 2)` by Itoh-Tsujii; zero maps to zero.
    pub fn inv(self) -> (out: Self)
        ensures
            out.0 == k_pow_spec(self.0, 0xFFFF_FFFF_FFFF_FFFEnat),
            self.0 == 0 ==> out.0 == 0,
    {
        let t1 = self;
        proof {
            lemma_k_pow_one(self.0);
            assert(pow2(0) == 1);
            assert(pow2(1) == 2);
            assert(pow2(2) == 4);
            assert(pow2(3) == 8);
            lemma_pow2_add(3, 3);
            assert(pow2(6) == 64);
            lemma_pow2_add(6, 6);
            assert(pow2(12) == 4096);
            lemma_pow2_add(12, 12);
            assert(pow2(24) == 16777216);
        }
        let t2 = t1.sq_n(1).mul_k(t1);
        proof {
            lemma_k_pow_mul(self.0, 1, 2);
            lemma_k_pow_add(self.0, 2, 1);
            assert(t2.0 == k_pow_spec(self.0, 3));
        }
        let t3 = t2.sq_n(1).mul_k(t1);
        proof {
            lemma_k_pow_mul(self.0, 3, 2);
            lemma_k_pow_add(self.0, 6, 1);
            assert(t3.0 == k_pow_spec(self.0, 7));
        }
        let t6 = t3.sq_n(3).mul_k(t3);
        proof {
            lemma_k_pow_mul(self.0, 7, 8);
            lemma_k_pow_add(self.0, 56, 7);
            assert(t6.0 == k_pow_spec(self.0, 63));
        }
        let t12 = t6.sq_n(6).mul_k(t6);
        proof {
            lemma_k_pow_mul(self.0, 63, 64);
            lemma_k_pow_add(self.0, 4032, 63);
            assert(t12.0 == k_pow_spec(self.0, 4095));
        }
        let t24 = t12.sq_n(12).mul_k(t12);
        proof {
            lemma_k_pow_mul(self.0, 4095, 4096);
            lemma_k_pow_add(self.0, 4095 * 4096, 4095);
            assert(t24.0 == k_pow_spec(self.0, 16777215));
        }
        let t48 = t24.sq_n(24).mul_k(t24);
        proof {
            lemma_k_pow_mul(self.0, 16777215, 16777216);
            lemma_k_pow_add(self.0, 16777215 * 16777216, 16777215);
            assert(t48.0 == k_pow_spec(self.0, 0xFFFF_FFFF_FFFFnat));
        }
        let t60 = t48.sq_n(12).mul_k(t12);
        proof {
            lemma_k_pow_mul(self.0, 0xFFFF_FFFF_FFFFnat, 4096);
            lemma_k_pow_add(self.0, 0xFFFF_FFFF_FFFFnat * 4096, 4095);
            assert(t60.0 == k_pow_spec(self.0, 0xFFF_FFFF_FFFF_FFFFnat));
        }
        let t63 = t60.sq_n(3).mul_k(t3);
        proof {
            lemma_k_pow_mul(self.0, 0xFFF_FFFF_FFFF_FFFFnat, 8);
            lemma_k_pow_add(self.0, 0xFFF_FFFF_FFFF_FFFFnat * 8, 7);
            assert(t63.0 == k_pow_spec(self.0, 0x7FFF_FFFF_FFFF_FFFFnat));
        }
        let out = t63.sq_n(1);
        proof {
            lemma_k_pow_mul(self.0, 0x7FFF_FFFF_FFFF_FFFFnat, 2);
            assert(out.0 == k_pow_spec(self.0, 0xFFFF_FFFF_FFFF_FFFEnat));
            if self.0 == 0u64 {
                let e_inv: nat = 0xFFFF_FFFF_FFFF_FFFEnat;
                lemma_k_pow_zero(e_inv);
            }
        }
        out
    }
}

// ============================================================================
// Verified `E = K[y] / (y^2 + x*y + 1)` (GF(2^128))
// ============================================================================

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct E {
    pub c0: u64,
    pub c1: u64,
}

pub open spec fn e_zero() -> E {
    E { c0: 0u64, c1: 0u64 }
}

pub open spec fn e_one() -> E {
    E { c0: 1u64, c1: 0u64 }
}

pub open spec fn e_add_spec(a: E, b: E) -> E {
    E { c0: a.c0 ^ b.c0, c1: a.c1 ^ b.c1 }
}

#[verifier::opaque]
pub open spec fn e_mul_spec(a: E, b: E) -> E {
    let p0 = k_mul_spec(a.c0, b.c0);
    let p1 = k_mul_spec(a.c1, b.c1);
    E {
        c0: p0 ^ p1,
        c1: k_mul_spec(a.c0, b.c1) ^ k_mul_spec(a.c1, b.c0) ^ k_mul_spec(p1, 2u64),
    }
}

pub proof fn lemma_e_one_plus_zero_plus(r: E)
    ensures
        e_add_spec(e_add_spec(e_one(), e_zero()), r) == e_add_spec(e_one(), r),
{
    let r0 = r.c0; let r1 = r.c1;
    assert(((1u64 ^ 0u64) ^ r0) == (1u64 ^ r0) && ((0u64 ^ 0u64) ^ r1) == (0u64 ^ r1)) by (bit_vector);
}

pub proof fn lemma_e_one_plus_one_plus(r: E)
    ensures
        e_add_spec(e_add_spec(e_one(), e_one()), r) == r,
{
    let r0 = r.c0; let r1 = r.c1;
    assert(((1u64 ^ 1u64) ^ r0) == r0 && ((0u64 ^ 0u64) ^ r1) == r1) by (bit_vector);
}

pub proof fn lemma_e_one_plus_r_plus_r(r: E)
    ensures
        e_add_spec(e_add_spec(e_one(), r), r) == e_one(),
{
    let r0 = r.c0; let r1 = r.c1;
    assert(((1u64 ^ r0) ^ r0) == 1u64 && ((0u64 ^ r1) ^ r1) == 0u64) by (bit_vector);
}

pub open spec fn e_pow_spec(a: E, e: nat) -> E
    decreases e,
{
    if e == 0 {
        e_one()
    } else {
        e_mul_spec(e_pow_spec(a, (e - 1) as nat), a)
    }
}

pub proof fn lemma_e_add_comm(a: E, b: E)
    ensures
        e_add_spec(a, b) == e_add_spec(b, a),
{
    let a0 = a.c0; let a1 = a.c1;
    let b0 = b.c0; let b1 = b.c1;
    assert((a0 ^ b0) == (b0 ^ a0)) by (bit_vector);
    assert((a1 ^ b1) == (b1 ^ a1)) by (bit_vector);
}

pub proof fn lemma_e_add_assoc(a: E, b: E, c: E)
    ensures
        e_add_spec(e_add_spec(a, b), c) == e_add_spec(a, e_add_spec(b, c)),
{
    let a0 = a.c0; let a1 = a.c1;
    let b0 = b.c0; let b1 = b.c1;
    let c0 = c.c0; let c1 = c.c1;
    assert(((a0 ^ b0) ^ c0) == (a0 ^ (b0 ^ c0))) by (bit_vector);
    assert(((a1 ^ b1) ^ c1) == (a1 ^ (b1 ^ c1))) by (bit_vector);
}

pub proof fn lemma_e_add_zero(a: E)
    ensures
        e_add_spec(a, e_zero()) == a,
        e_add_spec(e_zero(), a) == a,
{
    let a0 = a.c0; let a1 = a.c1;
    assert((a0 ^ 0u64) == a0 && (0u64 ^ a0) == a0) by (bit_vector);
    assert((a1 ^ 0u64) == a1 && (0u64 ^ a1) == a1) by (bit_vector);
}

pub proof fn lemma_e_add_self(a: E)
    ensures
        e_add_spec(a, a) == e_zero(),
{
    let a0 = a.c0; let a1 = a.c1;
    assert((a0 ^ a0) == 0u64 && (a1 ^ a1) == 0u64) by (bit_vector);
}

pub proof fn lemma_e_mul_comm(a: E, b: E)
    ensures
        e_mul_spec(a, b) == e_mul_spec(b, a),
{
    reveal(e_mul_spec);
    lemma_k_mul_comm(a.c0, b.c0);
    lemma_k_mul_comm(a.c1, b.c1);
    lemma_k_mul_comm(a.c0, b.c1);
    lemma_k_mul_comm(a.c1, b.c0);
    let m1 = k_mul_spec(a.c0, b.c1);
    let m2 = k_mul_spec(a.c1, b.c0);
    let p1x = k_mul_spec(k_mul_spec(a.c1, b.c1), 2u64);
    assert((m1 ^ m2 ^ p1x) == (m2 ^ m1 ^ p1x)) by (bit_vector);
}

pub proof fn lemma_e_mul_zero(a: E)
    ensures
        e_mul_spec(a, e_zero()) == e_zero(),
        e_mul_spec(e_zero(), a) == e_zero(),
{
    reveal(e_mul_spec);
    lemma_k_mul_zero_right(a.c0);
    lemma_k_mul_zero_right(a.c1);
    lemma_k_mul_zero_left(2u64);
    assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
    lemma_e_mul_comm(a, e_zero());
}

pub proof fn lemma_e_mul_one(a: E)
    ensures
        e_mul_spec(a, e_one()) == a,
        e_mul_spec(e_one(), a) == a,
{
    reveal(e_mul_spec);
    lemma_k_mul_one_right(a.c0);
    lemma_k_mul_one_right(a.c1);
    lemma_k_mul_zero_right(a.c0);
    lemma_k_mul_zero_right(a.c1);
    lemma_k_mul_zero_left(2u64);
    let a0 = a.c0; let a1 = a.c1;
    assert((a0 ^ 0u64) == a0 && (0u64 ^ a1 ^ 0u64) == a1) by (bit_vector);
    lemma_e_mul_comm(a, e_one());
}

pub proof fn lemma_e_mul_distrib_left(a: E, b: E, c: E)
    ensures
        e_mul_spec(e_add_spec(a, b), c) == e_add_spec(e_mul_spec(a, c), e_mul_spec(b, c)),
{
    reveal(e_mul_spec);
    lemma_k_mul_distrib_left(a.c0, b.c0, c.c0);
    lemma_k_mul_distrib_left(a.c1, b.c1, c.c1);
    lemma_k_mul_distrib_left(a.c0, b.c0, c.c1);
    lemma_k_mul_distrib_left(a.c1, b.c1, c.c0);
    lemma_k_mul_distrib_left(k_mul_spec(a.c1, c.c1), k_mul_spec(b.c1, c.c1), 2u64);
    let x0 = k_mul_spec(a.c0, c.c0);
    let x1 = k_mul_spec(b.c0, c.c0);
    let y0 = k_mul_spec(a.c1, c.c1);
    let y1 = k_mul_spec(b.c1, c.c1);
    assert(((x0 ^ x1) ^ (y0 ^ y1)) == ((x0 ^ y0) ^ (x1 ^ y1))) by (bit_vector);
    let u0 = k_mul_spec(a.c0, c.c1);
    let u1 = k_mul_spec(b.c0, c.c1);
    let v0 = k_mul_spec(a.c1, c.c0);
    let v1 = k_mul_spec(b.c1, c.c0);
    let w0 = k_mul_spec(y0, 2u64);
    let w1 = k_mul_spec(y1, 2u64);
    assert((((u0 ^ u1) ^ (v0 ^ v1)) ^ (w0 ^ w1)) == ((u0 ^ v0 ^ w0) ^ (u1 ^ v1 ^ w1))) by (bit_vector);
}

pub proof fn lemma_e_mul_distrib_right(a: E, b: E, c: E)
    ensures
        e_mul_spec(a, e_add_spec(b, c)) == e_add_spec(e_mul_spec(a, b), e_mul_spec(a, c)),
{
    lemma_e_mul_comm(a, e_add_spec(b, c));
    lemma_e_mul_distrib_left(b, c, a);
    lemma_e_mul_comm(b, a);
    lemma_e_mul_comm(c, a);
}

pub proof fn lemma_e_mul_assoc(a: E, b: E, c: E)
    ensures
        e_mul_spec(e_mul_spec(a, b), c) == e_mul_spec(a, e_mul_spec(b, c)),
{
    reveal(e_mul_spec);
    // Expand both sides using `lemma_k_mul_distrib_*` and `lemma_k_mul_assoc`.
    let a0 = a.c0; let a1 = a.c1;
    let b0 = b.c0; let b1 = b.c1;
    let c0 = c.c0; let c1 = c.c1;
    let ab = e_mul_spec(a, b);
    let bc = e_mul_spec(b, c);
    let lhs = e_mul_spec(ab, c);
    let rhs = e_mul_spec(a, bc);
    // Distribute `ab.c0 = a0*b0 ^ a1*b1`, `ab.c1 = a0*b1 ^ a1*b0 ^ a1*b1*2`.
    lemma_k_mul_distrib_left(k_mul_spec(a0, b0), k_mul_spec(a1, b1), c0);
    lemma_k_mul_distrib_left(k_mul_spec(a0, b0), k_mul_spec(a1, b1), c1);
    lemma_k_mul_distrib_left(k_mul_spec(a0, b1) ^ k_mul_spec(a1, b0), k_mul_spec(k_mul_spec(a1, b1), 2u64), c1);
    lemma_k_mul_distrib_left(k_mul_spec(a0, b1), k_mul_spec(a1, b0), c1);
    lemma_k_mul_distrib_left(k_mul_spec(a0, b1) ^ k_mul_spec(a1, b0), k_mul_spec(k_mul_spec(a1, b1), 2u64), c0);
    lemma_k_mul_distrib_left(k_mul_spec(a0, b1), k_mul_spec(a1, b0), c0);
    lemma_k_mul_distrib_left(
        k_mul_spec(k_mul_spec(a0, b1), c1) ^ k_mul_spec(k_mul_spec(a1, b0), c1),
        k_mul_spec(k_mul_spec(k_mul_spec(a1, b1), 2u64), c1),
        2u64,
    );
    lemma_k_mul_distrib_left(k_mul_spec(k_mul_spec(a0, b1), c1), k_mul_spec(k_mul_spec(a1, b0), c1), 2u64);
    // Distribute `bc.c0 = b0*c0 ^ b1*c1`, `bc.c1 = b0*c1 ^ b1*c0 ^ b1*c1*2`.
    lemma_k_mul_distrib_right(a0, k_mul_spec(b0, c0), k_mul_spec(b1, c1));
    lemma_k_mul_distrib_right(a1, k_mul_spec(b0, c0), k_mul_spec(b1, c1));
    lemma_k_mul_distrib_right(a1, k_mul_spec(b0, c1) ^ k_mul_spec(b1, c0), k_mul_spec(k_mul_spec(b1, c1), 2u64));
    lemma_k_mul_distrib_right(a1, k_mul_spec(b0, c1), k_mul_spec(b1, c0));
    lemma_k_mul_distrib_right(a0, k_mul_spec(b0, c1) ^ k_mul_spec(b1, c0), k_mul_spec(k_mul_spec(b1, c1), 2u64));
    lemma_k_mul_distrib_right(a0, k_mul_spec(b0, c1), k_mul_spec(b1, c0));
    lemma_k_mul_distrib_left(
        k_mul_spec(a1, k_mul_spec(b0, c1)) ^ k_mul_spec(a1, k_mul_spec(b1, c0)),
        k_mul_spec(a1, k_mul_spec(k_mul_spec(b1, c1), 2u64)),
        2u64,
    );
    lemma_k_mul_distrib_left(k_mul_spec(a1, k_mul_spec(b0, c1)), k_mul_spec(a1, k_mul_spec(b1, c0)), 2u64);
    // Re-associate the 8 triple products.
    lemma_k_mul_assoc(a0, b0, c0);
    lemma_k_mul_assoc(a0, b0, c1);
    lemma_k_mul_assoc(a0, b1, c0);
    lemma_k_mul_assoc(a0, b1, c1);
    lemma_k_mul_assoc(a1, b0, c0);
    lemma_k_mul_assoc(a1, b0, c1);
    lemma_k_mul_assoc(a1, b1, c0);
    lemma_k_mul_assoc(a1, b1, c1);
    // Re-associate products with `2u64`.
    lemma_k_mul_assoc(k_mul_spec(a1, b1), 2u64, c0);
    lemma_k_mul_comm(2u64, c0);
    lemma_k_mul_assoc(k_mul_spec(a1, b1), c0, 2u64);
    lemma_k_mul_assoc(k_mul_spec(a1, b1), 2u64, c1);
    lemma_k_mul_comm(2u64, c1);
    lemma_k_mul_assoc(k_mul_spec(a1, b1), c1, 2u64);
    lemma_k_mul_assoc(a0, k_mul_spec(b1, c1), 2u64);
    lemma_k_mul_assoc(a1, k_mul_spec(b1, c1), 2u64);
    // Match `lhs.c0 == rhs.c0` and `lhs.c1 == rhs.c1` via XOR commutativity/associativity!
    let t000 = k_mul_spec(a0, k_mul_spec(b0, c0));
    let t001 = k_mul_spec(a0, k_mul_spec(b0, c1));
    let t010 = k_mul_spec(a0, k_mul_spec(b1, c0));
    let t011 = k_mul_spec(a0, k_mul_spec(b1, c1));
    let t100 = k_mul_spec(a1, k_mul_spec(b0, c0));
    let t101 = k_mul_spec(a1, k_mul_spec(b0, c1));
    let t110 = k_mul_spec(a1, k_mul_spec(b1, c0));
    let t111 = k_mul_spec(a1, k_mul_spec(b1, c1));
    let t111x = k_mul_spec(t111, 2u64);
    let t111x2 = k_mul_spec(t111x, 2u64);
    let t011x = k_mul_spec(t011, 2u64);
    let t101x = k_mul_spec(t101, 2u64);
    let t110x = k_mul_spec(t110, 2u64);
    assert(lhs.c0 == ((t000 ^ t110) ^ ((t011 ^ t101) ^ t111x)));
    assert(rhs.c0 == ((t000 ^ t011) ^ ((t101 ^ t110) ^ t111x)));
    assert(((t000 ^ t110) ^ ((t011 ^ t101) ^ t111x)) == ((t000 ^ t011) ^ ((t101 ^ t110) ^ t111x)))
        by (bit_vector);
    assert(lhs.c1 == (((t001 ^ t111) ^ ((t010 ^ t100) ^ t110x)) ^ ((t011x ^ t101x) ^ t111x2)));
    assert(rhs.c1 == ((((t001 ^ t010) ^ t011x) ^ (t100 ^ t111)) ^ ((t101x ^ t110x) ^ t111x2)));
    assert((((t001 ^ t111) ^ ((t010 ^ t100) ^ t110x)) ^ ((t011x ^ t101x) ^ t111x2)) ==
        ((((t001 ^ t010) ^ t011x) ^ (t100 ^ t111)) ^ ((t101x ^ t110x) ^ t111x2)))
        by (bit_vector);
}

pub proof fn lemma_e_pow_add(a: E, m: nat, n: nat)
    ensures
        e_pow_spec(a, m + n) == e_mul_spec(e_pow_spec(a, m), e_pow_spec(a, n)),
    decreases n,
{
    if n == 0 {
        lemma_e_mul_one(e_pow_spec(a, m));
    } else {
        let n1 = (n - 1) as nat;
        lemma_e_pow_add(a, m, n1);
        lemma_e_mul_assoc(e_pow_spec(a, m), e_pow_spec(a, n1), a);
    }
}

pub proof fn lemma_e_square_add(a: E, b: E)
    ensures
        e_mul_spec(e_add_spec(a, b), e_add_spec(a, b)) ==
            e_add_spec(e_mul_spec(a, a), e_mul_spec(b, b)),
{
    lemma_e_mul_distrib_left(a, b, e_add_spec(a, b));
    lemma_e_mul_distrib_right(a, a, b);
    lemma_e_mul_distrib_right(b, a, b);
    lemma_e_mul_comm(b, a);
    let aa = e_mul_spec(a, a);
    let ab = e_mul_spec(a, b);
    let bb = e_mul_spec(b, b);
    let aa0 = aa.c0; let aa1 = aa.c1;
    let ab0 = ab.c0; let ab1 = ab.c1;
    let bb0 = bb.c0; let bb1 = bb.c1;
    assert(((aa0 ^ ab0) ^ (ab0 ^ bb0)) == (aa0 ^ bb0)) by (bit_vector);
    assert(((aa1 ^ ab1) ^ (ab1 ^ bb1)) == (aa1 ^ bb1)) by (bit_vector);
}

impl E {
    pub const ZERO: Self = Self { c0: 0, c1: 0 };
    pub const ONE: Self = Self { c0: 1, c1: 0 };
    pub const GEN: Self = Self { c0: 2, c1: 0 };

    pub const fn new(c0: u64, c1: u64) -> (out: Self)
        ensures
            out.c0 == c0 && out.c1 == c1,
    {
        Self { c0, c1 }
    }

    pub const fn from_k(value: K) -> (out: Self)
        ensures
            out == (E { c0: value.0, c1: 0u64 }),
    {
        Self { c0: value.0, c1: 0 }
    }

    pub fn add_e(self, rhs: Self) -> (out: Self)
        ensures
            out == e_add_spec(self, rhs),
    {
        Self { c0: self.c0 ^ rhs.c0, c1: self.c1 ^ rhs.c1 }
    }

    /// Karatsuba multiplication in `E = K[y]/(y^2 + x*y + 1)`, verified equal to `e_mul_spec`.
    pub fn mul_e(self, rhs: Self) -> (out: Self)
        ensures
            out == e_mul_spec(self, rhs),
    {
        let p0 = clmul(self.c0, rhs.c0);
        let p1 = clmul(self.c1, rhs.c1);
        let middle = clmul(self.c0 ^ self.c1, rhs.c0 ^ rhs.c1) ^ p0 ^ p1;
        let out = Self {
            c0: reduce(p0 ^ p1),
            c1: reduce(middle ^ (p1 << 1)),
        };
        proof {
            reveal(e_mul_spec);
            lemma_reduce_matches_ref(p0);
            lemma_reduce_matches_ref(p1);
            lemma_reduce_xor(p0, p1);
            // Prove `middle == clmul_spec(a0, b1) ^ clmul_spec(a1, b0)`.
            let q01 = clmul_spec(self.c0, rhs.c1);
            let q10 = clmul_spec(self.c1, rhs.c0);
            lemma_clmul_xor_left(self.c0, self.c1, rhs.c0 ^ rhs.c1);
            lemma_clmul_xor_right(self.c0, rhs.c0, rhs.c1);
            lemma_clmul_xor_right(self.c1, rhs.c0, rhs.c1);
            assert((((p0 ^ q01) ^ (q10 ^ p1)) ^ p0 ^ p1) == (q01 ^ q10)) by (bit_vector);
            assert(middle == (q01 ^ q10));
            lemma_reduce_xor(middle, p1 << 1u128);
            lemma_reduce_xor(q01, q10);
            lemma_reduce_matches_ref(q01);
            lemma_reduce_matches_ref(q10);
            // Bit 127 of `p1 = clmul_spec(a1, b1)` is 0, so `reduce_spec(p1 << 1) == k_mul(reduce(p1), 2)`.
            lemma_clmul_spec_bit(self.c1, rhs.c1, 127);
            lemma_clmul_bit_prefix_outside(self.c1, rhs.c1, 127, 0, 64);
            assert(((p1 >> 127u128) & 1u128) == 0u128 || ((p1 >> 127u128) & 1u128) == 1u128) by (bit_vector);
            assert(((p1 >> 127u128) & 1u128) == 0u128);
            lemma_times_x_eq_mul_2(reduce_spec(p1));
            assert(reduce_spec(p1 << 1u128) == ((reduce_spec(p1) << 1u64) ^ (0u64.wrapping_sub(reduce_spec(p1) >> 63u64) & 0x1Bu64)))
                by (bit_vector)
                requires ((p1 >> 127u128) & 1u128) == 0u128;
        }
        out
    }

    pub fn eq_e(self, other: Self) -> (out: bool)
        ensures
            out == (self == other),
    {
        self.c0 == other.c0 && self.c1 == other.c1
    }

    pub fn mul_k(self, rhs: K) -> (out: Self)
        ensures
            out == e_mul_spec(self, E { c0: rhs.0, c1: 0u64 }),
    {
        let out = Self {
            c0: base_mul(self.c0, rhs.0),
            c1: base_mul(self.c1, rhs.0),
        };
        proof {
            reveal(e_mul_spec);
            lemma_k_mul_zero_right(self.c0);
            lemma_k_mul_zero_right(self.c1);
            lemma_k_mul_zero_left(2u64);
            let o0 = out.c0; let o1 = out.c1;
            assert((o0 ^ 0u64) == o0 && (0u64 ^ o1 ^ 0u64) == o1) by (bit_vector);
        }
        out
    }

    pub fn square(self) -> (out: Self)
        ensures
            out == e_mul_spec(self, self),
    {
        let s0 = spread(self.c0);
        let s1 = spread(self.c1);
        let out = Self {
            c0: reduce(s0 ^ s1),
            c1: reduce(s1 << 1),
        };
        proof {
            reveal(e_mul_spec);
            lemma_reduce_matches_ref(s0);
            lemma_reduce_matches_ref(s1);
            lemma_reduce_xor(s0, s1);
            lemma_k_mul_comm(self.c0, self.c1);
            let cross = k_mul_spec(self.c0, self.c1);
            assert((cross ^ cross) == 0u64) by (bit_vector);
            lemma_clmul_spec_bit(self.c1, self.c1, 127);
            lemma_clmul_bit_prefix_outside(self.c1, self.c1, 127, 0, 64);
            assert(((s1 >> 127u128) & 1u128) == 0u128 || ((s1 >> 127u128) & 1u128) == 1u128) by (bit_vector);
            assert(((s1 >> 127u128) & 1u128) == 0u128);
            lemma_times_x_eq_mul_2(reduce_spec(s1));
            assert(reduce_spec(s1 << 1u128) == ((reduce_spec(s1) << 1u64) ^ (0u64.wrapping_sub(reduce_spec(s1) >> 63u64) & 0x1Bu64)))
                by (bit_vector)
                requires ((s1 >> 127u128) & 1u128) == 0u128;
            let o1 = out.c1;
            assert((0u64 ^ o1) == o1) by (bit_vector);
        }
        out
    }

    /// Frobenius conjugate `a^(2^64)`: `y -> y + x`, so `a * a.frobenius()` lies in `K` (`c1 == 0`).
    pub fn frobenius(self) -> (out: Self)
        ensures
            out.c0 == (self.c0 ^ k_mul_spec(self.c1, 2u64)),
            out.c1 == self.c1,
            e_mul_spec(self, out).c1 == 0u64,
    {
        let out = Self {
            c0: self.c0 ^ times_x(self.c1),
            c1: self.c1,
        };
        proof {
            reveal(e_mul_spec);
            lemma_k_mul_distrib_right(self.c1, self.c0, k_mul_spec(self.c1, 2u64));
            lemma_k_mul_comm(self.c0, self.c1);
            lemma_k_mul_assoc(self.c1, self.c1, 2u64);
            let p01 = k_mul_spec(self.c0, self.c1);
            let p11x = k_mul_spec(k_mul_spec(self.c1, self.c1), 2u64);
            assert((p01 ^ (p01 ^ p11x) ^ p11x) == 0u64) by (bit_vector);
        }
        out
    }

    pub fn pow(self, exponent: u64) -> (out: Self)
        ensures
            out == e_pow_spec(self, exponent as nat),
    {
        let mut base = self;
        let mut out = Self::ONE;
        let mut n = exponent;
        let ghost mut acc_exp: nat = 0;
        let ghost mut step_exp: nat = 1;
        proof {
            lemma_e_mul_one(self);
            assert(e_pow_spec(self, 0) == e_one());
            assert(e_pow_spec(self, 1) == self);
        }
        while n != 0
            invariant
                base == e_pow_spec(self, step_exp),
                out == e_pow_spec(self, acc_exp),
                acc_exp + (n as nat) * step_exp == exponent as nat,
            decreases n,
        {
            let ghost prev_acc = acc_exp;
            if (n & 1) == 1 {
                out = out.mul_e(base);
                proof {
                    lemma_e_pow_add(self, acc_exp, step_exp);
                    acc_exp = acc_exp + step_exp;
                }
            }
            let ghost prev_n = n;
            let ghost prev_step = step_exp;
            base = base.square();
            n = n >> 1;
            proof {
                lemma_e_pow_add(self, prev_step, prev_step);
                step_exp = prev_step + prev_step;
                assert((prev_n & 1u64) == 0u64 || (prev_n & 1u64) == 1u64) by (bit_vector);
                assert(prev_n == add(mul(prev_n >> 1u64, 2u64), prev_n & 1u64) &&
                    (prev_n >> 1u64) <= 0x7FFF_FFFF_FFFF_FFFFu64) by (bit_vector);
                let ghost lsb: nat = (prev_n & 1u64) as nat;
                assert((prev_n as nat) == 2nat * (n as nat) + lsb);
                assert(acc_exp == prev_acc + lsb * prev_step);
                assert(acc_exp + (n as nat) * step_exp == exponent as nat) by (nonlinear_arith)
                    requires
                        (prev_n as nat) == 2nat * (n as nat) + lsb,
                        step_exp == 2nat * prev_step,
                        prev_acc + (prev_n as nat) * prev_step == exponent as nat,
                        acc_exp == prev_acc + lsb * prev_step;
            }
        }
        out
    }

    /// `self^(2^128 - 2)` through the norm to `K`; zero maps to zero.
    pub fn inv(self) -> (out: Self)
        ensures
            self == e_zero() ==> out == e_zero(),
            out == e_mul_spec(
                E { c0: self.c0 ^ k_mul_spec(self.c1, 2u64), c1: self.c1 },
                E { c0: k_pow_spec(e_mul_spec(self, E { c0: self.c0 ^ k_mul_spec(self.c1, 2u64), c1: self.c1 }).c0, 0xFFFF_FFFF_FFFF_FFFEnat), c1: 0u64 },
            ),
    {
        let m = self.frobenius();
        let norm = self.mul_e(m);
        let out = m.mul_k(K(norm.c0).inv());
        proof {
            if self == e_zero() {
                lemma_k_mul_zero_left(2u64);
                assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
                assert(m == e_zero());
                lemma_e_mul_zero(e_zero());
                assert(norm.c0 == 0u64);
                lemma_e_mul_zero(e_zero());
            }
        }
        out
    }
}

// ============================================================================
// Verified 6-bit windowed linear multiplier `Scaled`
// ============================================================================

pub const WINDOW: usize = 6;
pub const WINDOWS_PER_LIMB: usize = 11; // 64usize.div_ceil(6)

pub open spec fn window_e(limb_idx: nat, window: nat, n: nat) -> E {
    let shift = (6 * window) as u64;
    let shifted: u64 = if 6 * window < 64 { (n as u64) << shift } else { 0u64 };
    if limb_idx == 0 {
        E { c0: shifted, c1: 0u64 }
    } else {
        E { c0: 0u64, c1: shifted }
    }
}

/// Exact `k_mul_spec(2^k)` basis element in `K` (defined recursively by multiplying by `x = 2`).
pub open spec fn k_pow_x(k: nat) -> u64
    decreases k,
{
    if k == 0 { 1u64 } else { k_mul_spec(k_pow_x((k - 1) as nat), 2u64) }
}

proof fn lemma_k_pow_x_shift(k: nat)
    requires
        k < 64,
    ensures
        k_pow_x(k) == (1u64 << (k as u64)),
    decreases k,
{
    if k == 0 {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
    } else {
        let k1 = (k - 1) as nat;
        lemma_k_pow_x_shift(k1);
        lemma_times_x_eq_mul_2(1u64 << (k1 as u64));
        let k1u = k1 as u64;
        let ku = k as u64;
        assert((((1u64 << k1u) << 1u64) ^ (0u64.wrapping_sub((1u64 << k1u) >> 63u64) & 0x1Bu64)) == (1u64 << ku))
            by (bit_vector)
            requires k1u < 63u64, ku == add(k1u, 1u64);
    }
}

pub open spec fn e_basis(limb_idx: nat, bit_pos: nat) -> E {
    if limb_idx == 0 {
        E { c0: k_pow_x(bit_pos), c1: 0u64 }
    } else {
        E { c0: 0u64, c1: k_pow_x(bit_pos) }
    }
}

proof fn lemma_e_mul_times_x(v: E)
    ensures
        (E { c0: k_mul_spec(v.c0, 2u64), c1: k_mul_spec(v.c1, 2u64) }) ==
            e_mul_spec(v, E { c0: 2u64, c1: 0u64 }),
{
    reveal(e_mul_spec);
    lemma_k_mul_zero_right(v.c0);
    lemma_k_mul_zero_right(v.c1);
    lemma_k_mul_zero_left(2u64);
    let x0 = k_mul_spec(v.c0, 2u64);
    let x1 = k_mul_spec(v.c1, 2u64);
    assert((x0 ^ 0u64) == x0 && (0u64 ^ x1 ^ 0u64) == x1) by (bit_vector);
}

proof fn lemma_e_mul_times_y(v: E)
    ensures
        (E { c0: v.c1, c1: v.c0 ^ k_mul_spec(v.c1, 2u64) }) ==
            e_mul_spec(v, E { c0: 0u64, c1: 1u64 }),
{
    reveal(e_mul_spec);
    lemma_k_mul_zero_right(v.c0);
    lemma_k_mul_zero_right(v.c1);
    lemma_k_mul_one_right(v.c0);
    lemma_k_mul_one_right(v.c1);
    let v0 = v.c0; let v1 = v.c1;
    let x1 = k_mul_spec(v1, 2u64);
    assert((0u64 ^ v1) == v1 && (v0 ^ 0u64 ^ x1) == (v0 ^ x1)) by (bit_vector);
}

proof fn lemma_e_basis_step_x(limb_idx: nat, bit_pos: nat)
    ensures
        e_mul_spec(e_basis(limb_idx, bit_pos), E { c0: 2u64, c1: 0u64 }) ==
            e_basis(limb_idx, bit_pos + 1),
{
    lemma_e_mul_times_x(e_basis(limb_idx, bit_pos));
    lemma_k_mul_zero_left(2u64);
}

pub open spec fn window_e_lin(limb_idx: nat, window: nat, n: u64, bits: nat) -> E
    decreases bits,
{
    if bits == 0 {
        e_zero()
    } else {
        let b = (bits - 1) as nat;
        let prev = window_e_lin(limb_idx, window, n, b);
        if bit64(n, b) {
            e_add_spec(prev, e_basis(limb_idx, 6 * window + b))
        } else {
            prev
        }
    }
}

proof fn lemma_window_e_lin_eq(limb_idx: nat, window: nat, n: u64, bits: nat)
    requires
        bits <= 6,
        n < (1u64 << (bits as u64)),
        6 * window + bits <= 64,
    ensures
        window_e_lin(limb_idx, window, n, bits) == window_e(limb_idx, window, n as nat),
    decreases bits,
{
    if bits == 0 {
        assert(n == 0u64) by (bit_vector) requires n < (1u64 << 0u64);
        let sh = (6 * window) as u64;
        assert((0u64 << sh) == 0u64) by (bit_vector)
            requires sh < 64u64;
    } else {
        let b = (bits - 1) as nat;
        let bu = b as u64;
        let mask: u64 = sub(1u64 << bu, 1u64);
        let lo: u64 = n & mask;
        assert(lo < (1u64 << bu) && (n & mask) == (lo & mask)) by (bit_vector)
            requires bu < 6u64, mask == sub(1u64 << bu, 1u64), lo == (n & mask);
        lemma_window_e_lin_eq(limb_idx, window, lo, b);
        lemma_window_e_lin_low_bits(limb_idx, window, n, lo, b);
        lemma_k_pow_x_shift(6 * window + b);
        let sh = (6 * window) as u64;
        let bpos = (6 * window + b) as u64;
        assert((n << sh) == (if ((n >> bu) & 1u64) == 1u64 { (lo << sh) ^ (1u64 << bpos) } else { lo << sh }))
            by (bit_vector)
            requires bu < 6u64, n < (1u64 << add(bu, 1u64)),
                mask == sub(1u64 << bu, 1u64), lo == (n & mask),
                sh <= 60u64, bpos == add(sh, bu), bpos < 64u64;
        if bit64(n, b) {
            assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
        }
    }
}

proof fn lemma_window_e_lin_low_bits(limb_idx: nat, window: nat, n: u64, lo: u64, bits: nat)
    requires
        bits <= 6,
        (n & sub(1u64 << (bits as u64), 1u64)) == (lo & sub(1u64 << (bits as u64), 1u64)),
    ensures
        window_e_lin(limb_idx, window, n, bits) == window_e_lin(limb_idx, window, lo, bits),
    decreases bits,
{
    if bits > 0 {
        let b = (bits - 1) as nat;
        let bu = b as u64;
        let bitsu = bits as u64;
        assert((n & sub(1u64 << bu, 1u64)) == (lo & sub(1u64 << bu, 1u64)) &&
            ((n >> bu) & 1u64) == ((lo >> bu) & 1u64)) by (bit_vector)
            requires bu < 6u64, bitsu == add(bu, 1u64),
                (n & sub(1u64 << bitsu, 1u64)) == (lo & sub(1u64 << bitsu, 1u64));
        lemma_window_e_lin_low_bits(limb_idx, window, n, lo, b);
    }
}

pub struct Scaled {
    pub tables: Vec<E>,
    pub factor: Ghost<E>,
}

impl Scaled {
    pub open spec fn wf(&self) -> bool {
        self.tables.len() == (2 * WINDOWS_PER_LIMB) * 64 &&
        forall|limb_idx: nat, window: nat, n: u64|
            limb_idx < 2 && window < WINDOWS_PER_LIMB && n < 64u64 ==>
            #[trigger] self.tables[(limb_idx * WINDOWS_PER_LIMB + window) * 64 + n as int] ==
                e_mul_spec(self.factor@, window_e_lin(limb_idx, window, n, 6))
    }

    pub fn new(r: E) -> (out: Self)
        ensures
            out.wf(),
            out.factor@ == r,
    {
        let total_len: usize = (2 * WINDOWS_PER_LIMB) * 64;
        let mut tables: Vec<E> = Vec::new();
        let mut init_i: usize = 0;
        while init_i < total_len
            invariant
                0 <= init_i <= total_len,
                tables.len() == init_i,
                forall|j: int| 0 <= j < init_i ==> tables[j] == e_zero(),
            decreases total_len - init_i,
        {
            tables.push(E::ZERO);
            init_i = init_i + 1;
        }
        let mut monomial = r;
        proof {
            lemma_e_mul_one(r);
        }
        let mut limb_idx: usize = 0;
        while limb_idx < 2
            invariant
                0 <= limb_idx <= 2,
                tables.len() == (2 * WINDOWS_PER_LIMB) * 64,
                limb_idx < 2 ==> monomial == e_mul_spec(r, e_basis(limb_idx as nat, 0)),
                forall|li: nat, w: nat, n: u64|
                    li < limb_idx as nat && w < WINDOWS_PER_LIMB && n < 64u64 ==>
                    #[trigger] tables[(li * WINDOWS_PER_LIMB + w) * 64 + n as int] ==
                        e_mul_spec(r, window_e_lin(li, w, n, 6)),
                forall|j: int|
                    (limb_idx as int) * (WINDOWS_PER_LIMB as int) * 64 <= j < tables.len() ==>
                    tables[j] == e_zero(),
            decreases 2 - limb_idx,
        {
            let mut power = monomial;
            let mut window: usize = 0;
            while window < WINDOWS_PER_LIMB
                invariant
                    0 <= limb_idx < 2,
                    0 <= window <= WINDOWS_PER_LIMB,
                    tables.len() == (2 * WINDOWS_PER_LIMB) * 64,
                    monomial == e_mul_spec(r, e_basis(limb_idx as nat, 0)),
                    power == e_mul_spec(r, e_basis(limb_idx as nat, 6 * (window as nat))),
                    forall|li: nat, w: nat, n: u64|
                        (li < limb_idx as nat || (li == limb_idx as nat && w < window as nat)) &&
                        w < WINDOWS_PER_LIMB && n < 64u64 ==>
                        #[trigger] tables[(li * WINDOWS_PER_LIMB + w) * 64 + n as int] ==
                            e_mul_spec(r, window_e_lin(li, w, n, 6)),
                    forall|j: int|
                        ((limb_idx as int) * (WINDOWS_PER_LIMB as int) + (window as int)) * 64 <= j < tables.len() ==>
                        tables[j] == e_zero(),
                decreases WINDOWS_PER_LIMB - window,
            {
                let base_idx: usize = (limb_idx * WINDOWS_PER_LIMB + window) * 64;
                proof {
                    assert((1u64 << 0u64) == 1u64) by (bit_vector);
                    lemma_e_mul_zero(r);
                }
                let mut bit: usize = 0;
                while bit < WINDOW
                    invariant
                        0 <= limb_idx < 2,
                        0 <= window < WINDOWS_PER_LIMB,
                        0 <= bit <= WINDOW,
                        base_idx == (limb_idx * WINDOWS_PER_LIMB + window) * 64,
                        tables.len() == (2 * WINDOWS_PER_LIMB) * 64,
                        power == e_mul_spec(r, e_basis(limb_idx as nat, 6 * (window as nat) + (bit as nat))),
                        forall|li: nat, w: nat, n: u64|
                            (li < limb_idx as nat || (li == limb_idx as nat && w < window as nat)) &&
                            w < WINDOWS_PER_LIMB && n < 64u64 ==>
                            #[trigger] tables[(li * WINDOWS_PER_LIMB + w) * 64 + n as int] ==
                                e_mul_spec(r, window_e_lin(li, w, n, 6)),
                        forall|n: u64| n < (1u64 << (bit as u64)) && n < 64u64 ==>
                            #[trigger] tables[base_idx as int + n as int] ==
                                e_mul_spec(r, window_e_lin(limb_idx as nat, window as nat, n, bit as nat)),
                        forall|j: int| base_idx as int + 64 <= j < tables.len() ==> tables[j] == e_zero(),
                    decreases WINDOW - bit,
                {
                    let stride_u64: u64 = 1u64 << (bit as u64);
                    proof {
                        let bu = bit as u64;
                        assert((1u64 << bu) <= 32u64) by (bit_vector) requires bu < 6u64;
                    }
                    let stride: usize = stride_u64 as usize;
                    let mut low: usize = 0;
                    while low < stride
                        invariant
                            0 <= limb_idx < 2,
                            0 <= window < WINDOWS_PER_LIMB,
                            0 <= bit < WINDOW,
                            stride_u64 == (1u64 << (bit as u64)),
                            stride as u64 == stride_u64,
                            stride <= 32,
                            0 <= low <= stride,
                            base_idx == (limb_idx * WINDOWS_PER_LIMB + window) * 64,
                            tables.len() == (2 * WINDOWS_PER_LIMB) * 64,
                            power == e_mul_spec(r, e_basis(limb_idx as nat, 6 * (window as nat) + (bit as nat))),
                            forall|li: nat, w: nat, n: u64|
                                (li < limb_idx as nat || (li == limb_idx as nat && w < window as nat)) &&
                                w < WINDOWS_PER_LIMB && n < 64u64 ==>
                                #[trigger] tables[(li * WINDOWS_PER_LIMB + w) * 64 + n as int] ==
                                    e_mul_spec(r, window_e_lin(li, w, n, 6)),
                            forall|n: u64| n < (stride as u64) ==>
                                #[trigger] tables[base_idx as int + n as int] ==
                                    e_mul_spec(r, window_e_lin(limb_idx as nat, window as nat, n, bit as nat)),
                            forall|n: u64| (stride as u64) <= n && n < ((stride + low) as u64) ==>
                                #[trigger] tables[base_idx as int + n as int] ==
                                    e_mul_spec(r, window_e_lin(limb_idx as nat, window as nat, n, (bit + 1) as nat)),
                            forall|j: int| base_idx as int + 64 <= j < tables.len() ==> tables[j] == e_zero(),
                        decreases stride - low,
                    {
                        let idx_lo = base_idx + low;
                        let idx_hi = base_idx + (stride + low);
                        let val = tables[idx_lo].add_e(power);
                        tables.set(idx_hi, val);
                        proof {
                            let bu = bit as u64;
                            let n_hi_u = (stride + low) as u64;
                            let n_lo_u = low as u64;
                            assert(n_hi_u == add(stride_u64, n_lo_u)) by {
                                assert(stride_u64 <= 32u64 && n_lo_u < 32u64);
                            };
                            assert((n_hi_u & sub(1u64 << bu, 1u64)) == (n_lo_u & sub(1u64 << bu, 1u64)) &&
                                ((n_hi_u >> bu) & 1u64) == 1u64) by (bit_vector)
                                requires bu < 6u64, n_lo_u < (1u64 << bu), n_hi_u == add(1u64 << bu, n_lo_u);
                            lemma_window_e_lin_low_bits(limb_idx as nat, window as nat, n_hi_u, n_lo_u, bit as nat);
                            lemma_e_mul_distrib_right(
                                r,
                                window_e_lin(limb_idx as nat, window as nat, n_hi_u, bit as nat),
                                e_basis(limb_idx as nat, 6 * (window as nat) + (bit as nat)),
                            );
                        }
                        low = low + 1;
                    }
                    proof {
                        assert forall|n: u64| n < (1u64 << ((bit + 1) as u64)) implies
                            #[trigger] tables[base_idx as int + n as int] ==
                                e_mul_spec(r, window_e_lin(limb_idx as nat, window as nat, n, (bit + 1) as nat)) by {
                            let bu = bit as u64;
                            assert((1u64 << add(bu, 1u64)) == add(1u64 << bu, 1u64 << bu)) by (bit_vector)
                                requires bu < 6u64;
                            if n < (stride as u64) {
                                assert(((n >> bu) & 1u64) == 0u64) by (bit_vector)
                                    requires bu < 6u64, n < (1u64 << bu);
                            }
                        };
                    }
                    power = E::new(times_x(power.c0), times_x(power.c1));
                    proof {
                        lemma_e_mul_times_x(e_mul_spec(r, e_basis(limb_idx as nat, 6 * (window as nat) + (bit as nat))));
                        lemma_e_mul_assoc(
                            r,
                            e_basis(limb_idx as nat, 6 * (window as nat) + (bit as nat)),
                            E { c0: 2u64, c1: 0u64 },
                        );
                        lemma_e_basis_step_x(limb_idx as nat, 6 * (window as nat) + (bit as nat));
                    }
                    bit = bit + 1;
                }
                proof {
                    assert((1u64 << 6u64) == 64u64) by (bit_vector);
                }
                window = window + 1;
            }
            monomial = E::new(monomial.c1, monomial.c0 ^ times_x(monomial.c1));
            proof {
                if limb_idx == 0 {
                    lemma_e_mul_times_y(r);
                    lemma_e_mul_one(r);
                    assert(e_basis(1, 0) == (E { c0: 0u64, c1: 1u64 }));
                }
            }
            limb_idx = limb_idx + 1;
        }
        Self { tables, factor: Ghost(r) }
    }

    /// Exact multiplication `a * self.factor@` via 6-bit window lookups, with zero panics!
    pub fn mul(&self, a: E) -> (out: E)
        requires
            self.wf(),
        ensures
            out == e_mul_spec(a, self.factor@),
    {
        let mut product = E::ZERO;
        let ghost mut acc_a: E = e_zero();
        let ac0: u64 = a.c0;
        let ac1: u64 = a.c1;
        // Limb 0 (`a.c0`):
        let mut w0: usize = 0;
        proof {
            lemma_e_mul_zero(self.factor@);
            assert((ac0 & sub(1u64 << 0u64, 1u64)) == 0u64) by (bit_vector);
        }
        while w0 < WINDOWS_PER_LIMB
            invariant
                self.wf(),
                ac0 == a.c0,
                ac1 == a.c1,
                0 <= w0 <= WINDOWS_PER_LIMB,
                acc_a.c1 == 0u64,
                acc_a.c0 == if w0 == WINDOWS_PER_LIMB { a.c0 } else { a.c0 & sub(1u64 << ((6 * w0) as u64), 1u64) },
                product == e_mul_spec(acc_a, self.factor@),
            decreases WINDOWS_PER_LIMB - w0,
        {
            let shift: u64 = (6 * w0) as u64;
            let nib_u: u64 = (ac0 >> shift) & 63u64;
            proof {
                assert(nib_u < 64u64) by (bit_vector) requires nib_u == ((ac0 >> shift) & 63u64);
            }
            let nib: usize = nib_u as usize;
            let idx: usize = w0 * 64 + nib;
            let entry = self.tables[idx];
            product = product.add_e(entry);
            proof {
                let w_e = window_e(0, w0 as nat, nib_u as nat);
                assert(self.tables[(0nat * WINDOWS_PER_LIMB + w0 as nat) * 64 + nib_u as int] ==
                    e_mul_spec(self.factor@, window_e_lin(0, w0 as nat, nib_u, 6)));
                assert((0nat * WINDOWS_PER_LIMB + w0 as nat) * 64 + nib_u as int == idx as int);
                if w0 < 10 {
                    assert(nib_u < (1u64 << 6u64)) by (bit_vector) requires nib_u == ((ac0 >> shift) & 63u64);
                    lemma_window_e_lin_eq(0, w0 as nat, nib_u, 6);
                } else {
                    assert(nib_u < 16u64 && nib_u < (1u64 << 4u64)) by (bit_vector)
                        requires shift == 60u64, nib_u == ((ac0 >> shift) & 63u64);
                    lemma_window_e_lin_top4(0, nib_u);
                    lemma_window_e_lin_eq(0, 10, nib_u, 4);
                }
                assert(entry == e_mul_spec(self.factor@, w_e));
                lemma_e_mul_comm(self.factor@, w_e);
                lemma_e_mul_distrib_left(acc_a, w_e, self.factor@);
                let acc0 = acc_a.c0;
                let we0 = w_e.c0;
                let next_c0 = acc0 ^ we0;
                if w0 < 10 {
                    let sh_next = (6 * (w0 + 1)) as u64;
                    assert(next_c0 == (ac0 & sub(1u64 << sh_next, 1u64))) by (bit_vector)
                        requires
                            shift <= 54u64, sh_next == add(shift, 6u64),
                            acc0 == (ac0 & sub(1u64 << shift, 1u64)),
                            nib_u == ((ac0 >> shift) & 63u64),
                            we0 == (nib_u << shift),
                            next_c0 == (acc0 ^ we0);
                } else {
                    assert(next_c0 == ac0) by (bit_vector)
                        requires
                            shift == 60u64,
                            acc0 == (ac0 & sub(1u64 << 60u64, 1u64)),
                            nib_u == ((ac0 >> 60u64) & 63u64),
                            we0 == (nib_u << 60u64),
                            next_c0 == (acc0 ^ we0);
                }
                assert((0u64 ^ 0u64) == 0u64) by (bit_vector);
                acc_a = e_add_spec(acc_a, w_e);
            }
            w0 = w0 + 1;
        }
        // Limb 1 (`a.c1`):
        proof {
            assert((ac1 & sub(1u64 << 0u64, 1u64)) == 0u64) by (bit_vector);
        }
        let mut w1: usize = 0;
        while w1 < WINDOWS_PER_LIMB
            invariant
                self.wf(),
                ac0 == a.c0,
                ac1 == a.c1,
                0 <= w1 <= WINDOWS_PER_LIMB,
                acc_a.c0 == a.c0,
                acc_a.c1 == if w1 == WINDOWS_PER_LIMB { a.c1 } else { a.c1 & sub(1u64 << ((6 * w1) as u64), 1u64) },
                product == e_mul_spec(acc_a, self.factor@),
            decreases WINDOWS_PER_LIMB - w1,
        {
            let shift: u64 = (6 * w1) as u64;
            let nib_u: u64 = (ac1 >> shift) & 63u64;
            proof {
                assert(nib_u < 64u64) by (bit_vector) requires nib_u == ((ac1 >> shift) & 63u64);
            }
            let nib: usize = nib_u as usize;
            let idx: usize = (WINDOWS_PER_LIMB + w1) * 64 + nib;
            let entry = self.tables[idx];
            product = product.add_e(entry);
            proof {
                let w_e = window_e(1, w1 as nat, nib_u as nat);
                assert(self.tables[(1nat * WINDOWS_PER_LIMB + w1 as nat) * 64 + nib_u as int] ==
                    e_mul_spec(self.factor@, window_e_lin(1, w1 as nat, nib_u, 6)));
                assert((1nat * WINDOWS_PER_LIMB + w1 as nat) * 64 + nib_u as int == idx as int);
                if w1 < 10 {
                    assert(nib_u < (1u64 << 6u64)) by (bit_vector) requires nib_u == ((ac1 >> shift) & 63u64);
                    lemma_window_e_lin_eq(1, w1 as nat, nib_u, 6);
                } else {
                    assert(nib_u < 16u64 && nib_u < (1u64 << 4u64)) by (bit_vector)
                        requires shift == 60u64, nib_u == ((ac1 >> shift) & 63u64);
                    lemma_window_e_lin_top4(1, nib_u);
                    lemma_window_e_lin_eq(1, 10, nib_u, 4);
                }
                assert(entry == e_mul_spec(self.factor@, w_e));
                lemma_e_mul_comm(self.factor@, w_e);
                lemma_e_mul_distrib_left(acc_a, w_e, self.factor@);
                let acc0 = acc_a.c0;
                let acc1 = acc_a.c1;
                let we1 = w_e.c1;
                let next_c1 = acc1 ^ we1;
                if w1 < 10 {
                    let sh_next = (6 * (w1 + 1)) as u64;
                    assert(next_c1 == (ac1 & sub(1u64 << sh_next, 1u64))) by (bit_vector)
                        requires
                            shift <= 54u64, sh_next == add(shift, 6u64),
                            acc1 == (ac1 & sub(1u64 << shift, 1u64)),
                            nib_u == ((ac1 >> shift) & 63u64),
                            we1 == (nib_u << shift),
                            next_c1 == (acc1 ^ we1);
                } else {
                    assert(next_c1 == ac1) by (bit_vector)
                        requires
                            shift == 60u64,
                            acc1 == (ac1 & sub(1u64 << 60u64, 1u64)),
                            nib_u == ((ac1 >> 60u64) & 63u64),
                            we1 == (nib_u << 60u64),
                            next_c1 == (acc1 ^ we1);
                }
                assert((acc0 ^ 0u64) == acc0) by (bit_vector);
                acc_a = e_add_spec(acc_a, w_e);
            }
            w1 = w1 + 1;
        }
        product
    }
}

proof fn lemma_window_e_lin_top4(limb_idx: nat, n: u64)
    requires
        n < 16u64,
    ensures
        window_e_lin(limb_idx, 10, n, 6) == window_e_lin(limb_idx, 10, n, 4),
{
    assert(((n >> 4u64) & 1u64) == 0u64 && ((n >> 5u64) & 1u64) == 0u64) by (bit_vector)
        requires n < 16u64;
    assert(!bit64(n, 4) && !bit64(n, 5));
    assert(window_e_lin(limb_idx, 10, n, 5) == window_e_lin(limb_idx, 10, n, 4));
}

/// `[1, base, base^2, ...]`, `count` terms.
pub fn powers(base: E, count: usize) -> (out: Vec<E>)
    ensures
        out.len() == count,
        forall|i: int| 0 <= i < count ==> out[i] == e_pow_spec(base, i as nat),
{
    let mut out: Vec<E> = Vec::new();
    let mut cur = E::ONE;
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count,
            out.len() == i,
            cur == e_pow_spec(base, i as nat),
            forall|j: int| 0 <= j < i ==> out[j] == e_pow_spec(base, j as nat),
        decreases count - i,
    {
        out.push(cur);
        cur = cur.mul_e(base);
        i = i + 1;
    }
    out
}

// ============================================================================
// Repeated squaring (Frobenius `v -> v^(2^k)`) and `E::GEN^(2^64) == E::GEN`
// ============================================================================

pub open spec fn e_frob_spec(v: E, k: nat) -> E
    decreases k,
{
    if k == 0 {
        v
    } else {
        let prev = e_frob_spec(v, (k - 1) as nat);
        e_mul_spec(prev, prev)
    }
}

proof fn lemma_k_sq_const(a: u64, b: u64)
    requires
        reduce_spec(spread_spec(a)) == b,
    ensures
        e_mul_spec(E { c0: a, c1: 0u64 }, E { c0: a, c1: 0u64 }) == (E { c0: b, c1: 0u64 }),
{
    reveal(e_mul_spec);
    lemma_spread_eq_clmul_self(a);
    lemma_k_mul_zero_right(a);
    lemma_k_mul_zero_left(a);
    lemma_k_mul_zero_left(0u64);
    lemma_k_mul_zero_left(2u64);
    assert((b ^ 0u64) == b && (0u64 ^ 0u64 ^ 0u64) == 0u64) by (bit_vector);
}

proof fn lemma_e_frob_step_const(v: E, k: nat, a: u64, b: u64)
    requires
        e_frob_spec(v, k) == (E { c0: a, c1: 0u64 }),
        reduce_spec(spread_spec(a)) == b,
    ensures
        e_frob_spec(v, k + 1) == (E { c0: b, c1: 0u64 }),
{
    lemma_k_sq_const(a, b);
}

proof fn lemma_e_gen_frob_0_16()
    ensures
        e_frob_spec(E::GEN, 16) == (E { c0: 0x015f0144001a114fu64, c1: 0u64 }),
{
    assert(
        reduce_spec(spread_spec(0x0000000000000002u64)) == 0x0000000000000004u64 &&
        reduce_spec(spread_spec(0x0000000000000004u64)) == 0x0000000000000010u64 &&
        reduce_spec(spread_spec(0x0000000000000010u64)) == 0x0000000000000100u64 &&
        reduce_spec(spread_spec(0x0000000000000100u64)) == 0x0000000000010000u64 &&
        reduce_spec(spread_spec(0x0000000000010000u64)) == 0x0000000100000000u64 &&
        reduce_spec(spread_spec(0x0000000100000000u64)) == 0x000000000000001bu64 &&
        reduce_spec(spread_spec(0x000000000000001bu64)) == 0x0000000000000145u64 &&
        reduce_spec(spread_spec(0x0000000000000145u64)) == 0x0000000000011011u64 &&
        reduce_spec(spread_spec(0x0000000000011011u64)) == 0x0000000101000101u64 &&
        reduce_spec(spread_spec(0x0000000101000101u64)) == 0x000100000001001au64 &&
        reduce_spec(spread_spec(0x000100000001001au64)) == 0x0000001a00000144u64 &&
        reduce_spec(spread_spec(0x0000001a00000144u64)) == 0x0000000000010dbcu64 &&
        reduce_spec(spread_spec(0x0000000000010dbcu64)) == 0x0000000100514550u64 &&
        reduce_spec(spread_spec(0x0000000100514550u64)) == 0x000011011011111bu64 &&
        reduce_spec(spread_spec(0x000011011011111bu64)) == 0x010001011a1a015eu64 &&
        reduce_spec(spread_spec(0x010001011a1a015eu64)) == 0x015f0144001a114fu64
    ) by (bit_vector);
    lemma_e_frob_step_const(E::GEN, 0, 0x0000000000000002u64, 0x0000000000000004u64);
    lemma_e_frob_step_const(E::GEN, 1, 0x0000000000000004u64, 0x0000000000000010u64);
    lemma_e_frob_step_const(E::GEN, 2, 0x0000000000000010u64, 0x0000000000000100u64);
    lemma_e_frob_step_const(E::GEN, 3, 0x0000000000000100u64, 0x0000000000010000u64);
    lemma_e_frob_step_const(E::GEN, 4, 0x0000000000010000u64, 0x0000000100000000u64);
    lemma_e_frob_step_const(E::GEN, 5, 0x0000000100000000u64, 0x000000000000001bu64);
    lemma_e_frob_step_const(E::GEN, 6, 0x000000000000001bu64, 0x0000000000000145u64);
    lemma_e_frob_step_const(E::GEN, 7, 0x0000000000000145u64, 0x0000000000011011u64);
    lemma_e_frob_step_const(E::GEN, 8, 0x0000000000011011u64, 0x0000000101000101u64);
    lemma_e_frob_step_const(E::GEN, 9, 0x0000000101000101u64, 0x000100000001001au64);
    lemma_e_frob_step_const(E::GEN, 10, 0x000100000001001au64, 0x0000001a00000144u64);
    lemma_e_frob_step_const(E::GEN, 11, 0x0000001a00000144u64, 0x0000000000010dbcu64);
    lemma_e_frob_step_const(E::GEN, 12, 0x0000000000010dbcu64, 0x0000000100514550u64);
    lemma_e_frob_step_const(E::GEN, 13, 0x0000000100514550u64, 0x000011011011111bu64);
    lemma_e_frob_step_const(E::GEN, 14, 0x000011011011111bu64, 0x010001011a1a015eu64);
    lemma_e_frob_step_const(E::GEN, 15, 0x010001011a1a015eu64, 0x015f0144001a114fu64);
}

proof fn lemma_e_gen_frob_16_32()
    requires
        e_frob_spec(E::GEN, 16) == (E { c0: 0x015f0144001a114fu64, c1: 0u64 }),
    ensures
        e_frob_spec(E::GEN, 32) == (E { c0: 0x5c62236777028505u64, c1: 0u64 }),
{
    assert(
        reduce_spec(spread_spec(0x015f0144001a114fu64)) == 0x001aad43011ba1e5u64 &&
        reduce_spec(spread_spec(0x001aad43011ba1e5u64)) == 0x00011cefef6be466u64 &&
        reduce_spec(spread_spec(0x00011cefef6be466u64)) == 0x5455145e48670f13u64 &&
        reduce_spec(spread_spec(0x5455145e48670f13u64)) == 0xbaf1bebe1ae4ad02u64 &&
        reduce_spec(spread_spec(0xbaf1bebe1ae4ad02u64)) == 0xb0ef530df44bb042u64 &&
        reduce_spec(spread_spec(0xb0ef530df44bb042u64)) == 0xe2170b43ee771735u64 &&
        reduce_spec(spread_spec(0xe2170b43ee771735u64)) == 0x48380fd207a3b527u64 &&
        reduce_spec(spread_spec(0x48380fd207a3b527u64)) == 0xb6d535c542116f62u64 &&
        reduce_spec(spread_spec(0xb6d535c542116f62u64)) == 0xa6df6baa62f965f5u64 &&
        reduce_spec(spread_spec(0xa6df6baa62f965f5u64)) == 0xb9df3947cea0ffe7u64 &&
        reduce_spec(spread_spec(0xb9df3947cea0ffe7u64)) == 0xe1882807248fe588u64 &&
        reduce_spec(spread_spec(0xe1882807248fe588u64)) == 0x180d86953ed141c6u64 &&
        reduce_spec(spread_spec(0x180d86953ed141c6u64)) == 0x1894566cd1db8abfu64 &&
        reduce_spec(spread_spec(0x1894566cd1db8abfu64)) == 0x4cc78bf4ea999e25u64 &&
        reduce_spec(spread_spec(0x4cc78bf4ea999e25u64)) == 0xe333308087e402bau64 &&
        reduce_spec(spread_spec(0xe333308087e402bau64)) == 0x5c62236777028505u64
    ) by (bit_vector);
    lemma_e_frob_step_const(E::GEN, 16, 0x015f0144001a114fu64, 0x001aad43011ba1e5u64);
    lemma_e_frob_step_const(E::GEN, 17, 0x001aad43011ba1e5u64, 0x00011cefef6be466u64);
    lemma_e_frob_step_const(E::GEN, 18, 0x00011cefef6be466u64, 0x5455145e48670f13u64);
    lemma_e_frob_step_const(E::GEN, 19, 0x5455145e48670f13u64, 0xbaf1bebe1ae4ad02u64);
    lemma_e_frob_step_const(E::GEN, 20, 0xbaf1bebe1ae4ad02u64, 0xb0ef530df44bb042u64);
    lemma_e_frob_step_const(E::GEN, 21, 0xb0ef530df44bb042u64, 0xe2170b43ee771735u64);
    lemma_e_frob_step_const(E::GEN, 22, 0xe2170b43ee771735u64, 0x48380fd207a3b527u64);
    lemma_e_frob_step_const(E::GEN, 23, 0x48380fd207a3b527u64, 0xb6d535c542116f62u64);
    lemma_e_frob_step_const(E::GEN, 24, 0xb6d535c542116f62u64, 0xa6df6baa62f965f5u64);
    lemma_e_frob_step_const(E::GEN, 25, 0xa6df6baa62f965f5u64, 0xb9df3947cea0ffe7u64);
    lemma_e_frob_step_const(E::GEN, 26, 0xb9df3947cea0ffe7u64, 0xe1882807248fe588u64);
    lemma_e_frob_step_const(E::GEN, 27, 0xe1882807248fe588u64, 0x180d86953ed141c6u64);
    lemma_e_frob_step_const(E::GEN, 28, 0x180d86953ed141c6u64, 0x1894566cd1db8abfu64);
    lemma_e_frob_step_const(E::GEN, 29, 0x1894566cd1db8abfu64, 0x4cc78bf4ea999e25u64);
    lemma_e_frob_step_const(E::GEN, 30, 0x4cc78bf4ea999e25u64, 0xe333308087e402bau64);
    lemma_e_frob_step_const(E::GEN, 31, 0xe333308087e402bau64, 0x5c62236777028505u64);
}

proof fn lemma_e_gen_frob_32_48()
    requires
        e_frob_spec(E::GEN, 32) == (E { c0: 0x5c62236777028505u64, c1: 0u64 }),
    ensures
        e_frob_spec(E::GEN, 48) == (E { c0: 0xfa5ac498d20dd97eu64, c1: 0u64 }),
{
    assert(
        reduce_spec(spread_spec(0x5c62236777028505u64)) == 0xb964dc682c67ddcdu64 &&
        reduce_spec(spread_spec(0xb964dc682c67ddcdu64)) == 0xb58ac9a23d208acbu64 &&
        reduce_spec(spread_spec(0xb58ac9a23d208acbu64)) == 0xb3fcc2ab3699fc73u64 &&
        reduce_spec(spread_spec(0xb3fcc2ab3699fc73u64)) == 0xb2644136253abfe8u64 &&
        reduce_spec(spread_spec(0xb2644136253abfe8u64)) == 0xb37cd8f5f54e22c6u64 &&
        reduce_spec(spread_spec(0xb37cd8f5f54e22c6u64)) == 0xe267d02369c356e5u64 &&
        reduce_spec(spread_spec(0xe267d02369c356e5u64)) == 0x082c8dc57a143827u64 &&
        reduce_spec(spread_spec(0x082c8dc57a143827u64)) == 0x13846a66c22c75beu64 &&
        reduce_spec(spread_spec(0x13846a66c22c75beu64)) == 0x4b75c5e1cfbc9888u64 &&
        reduce_spec(spread_spec(0x4b75c5e1cfbc9888u64)) == 0xe6e383fc30ec5c40u64 &&
        reduce_spec(spread_spec(0xe6e383fc30ec5c40u64)) == 0x18db4821d1201031u64 &&
        reduce_spec(spread_spec(0x18db4821d1201031u64)) == 0x4cc669b6b7c0691au64 &&
        reduce_spec(spread_spec(0x4cc669b6b7c0691au64)) == 0xf26221ddce9cb783u64 &&
        reduce_spec(spread_spec(0xf26221ddce9cb783u64)) == 0x57399d3c29092c2fu64 &&
        reduce_spec(spread_spec(0x57399d3c29092c2fu64)) == 0xae86719cd83b743eu64 &&
        reduce_spec(spread_spec(0xae86719cd83b743eu64)) == 0xfa5ac498d20dd97eu64
    ) by (bit_vector);
    lemma_e_frob_step_const(E::GEN, 32, 0x5c62236777028505u64, 0xb964dc682c67ddcdu64);
    lemma_e_frob_step_const(E::GEN, 33, 0xb964dc682c67ddcdu64, 0xb58ac9a23d208acbu64);
    lemma_e_frob_step_const(E::GEN, 34, 0xb58ac9a23d208acbu64, 0xb3fcc2ab3699fc73u64);
    lemma_e_frob_step_const(E::GEN, 35, 0xb3fcc2ab3699fc73u64, 0xb2644136253abfe8u64);
    lemma_e_frob_step_const(E::GEN, 36, 0xb2644136253abfe8u64, 0xb37cd8f5f54e22c6u64);
    lemma_e_frob_step_const(E::GEN, 37, 0xb37cd8f5f54e22c6u64, 0xe267d02369c356e5u64);
    lemma_e_frob_step_const(E::GEN, 38, 0xe267d02369c356e5u64, 0x082c8dc57a143827u64);
    lemma_e_frob_step_const(E::GEN, 39, 0x082c8dc57a143827u64, 0x13846a66c22c75beu64);
    lemma_e_frob_step_const(E::GEN, 40, 0x13846a66c22c75beu64, 0x4b75c5e1cfbc9888u64);
    lemma_e_frob_step_const(E::GEN, 41, 0x4b75c5e1cfbc9888u64, 0xe6e383fc30ec5c40u64);
    lemma_e_frob_step_const(E::GEN, 42, 0xe6e383fc30ec5c40u64, 0x18db4821d1201031u64);
    lemma_e_frob_step_const(E::GEN, 43, 0x18db4821d1201031u64, 0x4cc669b6b7c0691au64);
    lemma_e_frob_step_const(E::GEN, 44, 0x4cc669b6b7c0691au64, 0xf26221ddce9cb783u64);
    lemma_e_frob_step_const(E::GEN, 45, 0xf26221ddce9cb783u64, 0x57399d3c29092c2fu64);
    lemma_e_frob_step_const(E::GEN, 46, 0x57399d3c29092c2fu64, 0xae86719cd83b743eu64);
    lemma_e_frob_step_const(E::GEN, 47, 0xae86719cd83b743eu64, 0xfa5ac498d20dd97eu64);
}

proof fn lemma_e_gen_frob_48_64()
    requires
        e_frob_spec(E::GEN, 48) == (E { c0: 0xfa5ac498d20dd97eu64, c1: 0u64 }),
    ensures
        e_frob_spec(E::GEN, 64) == E::GEN,
{
    assert(
        reduce_spec(spread_spec(0xfa5ac498d20dd97eu64)) == 0x50a9adfa20f7c8d5u64 &&
        reduce_spec(spread_spec(0x50a9adfa20f7c8d5u64)) == 0xaf06ffc8fb2c50a6u64 &&
        reduce_spec(spread_spec(0xaf06ffc8fb2c50a6u64)) == 0xfe42058b1100328eu64 &&
        reduce_spec(spread_spec(0xfe42058b1100328eu64)) == 0x011cb06c04a986a2u64 &&
        reduce_spec(spread_spec(0x011cb06c04a986a2u64)) == 0x000b5837f7159f74u64 &&
        reduce_spec(spread_spec(0x000b5837f7159f74u64)) == 0x551507a7ec9563d7u64 &&
        reduce_spec(spread_spec(0x551507a7ec9563d7u64)) == 0xfefb5bba15c4fcc9u64 &&
        reduce_spec(spread_spec(0xfefb5bba15c4fcc9u64)) == 0x010a51a6f8e1e1acu64 &&
        reduce_spec(spread_spec(0x010a51a6f8e1e1acu64)) == 0x555b52acff1ce98cu64 &&
        reduce_spec(spread_spec(0x555b52acff1ce98cu64)) == 0xfffface6ff2beb3bu64 &&
        reduce_spec(spread_spec(0xfffface6ff2beb3bu64)) == 0x55550444ff3218d8u64 &&
        reduce_spec(spread_spec(0x55550444ff3218d8u64)) == 0xffffafaf00f1e0ebu64 &&
        reduce_spec(spread_spec(0xffffafaf00f1e0ebu64)) == 0x00005500ff01ff03u64 &&
        reduce_spec(spread_spec(0x00005500ff01ff03u64)) == 0x55550000fffe0005u64 &&
        reduce_spec(spread_spec(0x55550000fffe0005u64)) == 0xffffffff0000000au64 &&
        reduce_spec(spread_spec(0xffffffff0000000au64)) == 0x0000000000000002u64
    ) by (bit_vector);
    lemma_e_frob_step_const(E::GEN, 48, 0xfa5ac498d20dd97eu64, 0x50a9adfa20f7c8d5u64);
    lemma_e_frob_step_const(E::GEN, 49, 0x50a9adfa20f7c8d5u64, 0xaf06ffc8fb2c50a6u64);
    lemma_e_frob_step_const(E::GEN, 50, 0xaf06ffc8fb2c50a6u64, 0xfe42058b1100328eu64);
    lemma_e_frob_step_const(E::GEN, 51, 0xfe42058b1100328eu64, 0x011cb06c04a986a2u64);
    lemma_e_frob_step_const(E::GEN, 52, 0x011cb06c04a986a2u64, 0x000b5837f7159f74u64);
    lemma_e_frob_step_const(E::GEN, 53, 0x000b5837f7159f74u64, 0x551507a7ec9563d7u64);
    lemma_e_frob_step_const(E::GEN, 54, 0x551507a7ec9563d7u64, 0xfefb5bba15c4fcc9u64);
    lemma_e_frob_step_const(E::GEN, 55, 0xfefb5bba15c4fcc9u64, 0x010a51a6f8e1e1acu64);
    lemma_e_frob_step_const(E::GEN, 56, 0x010a51a6f8e1e1acu64, 0x555b52acff1ce98cu64);
    lemma_e_frob_step_const(E::GEN, 57, 0x555b52acff1ce98cu64, 0xfffface6ff2beb3bu64);
    lemma_e_frob_step_const(E::GEN, 58, 0xfffface6ff2beb3bu64, 0x55550444ff3218d8u64);
    lemma_e_frob_step_const(E::GEN, 59, 0x55550444ff3218d8u64, 0xffffafaf00f1e0ebu64);
    lemma_e_frob_step_const(E::GEN, 60, 0xffffafaf00f1e0ebu64, 0x00005500ff01ff03u64);
    lemma_e_frob_step_const(E::GEN, 61, 0x00005500ff01ff03u64, 0x55550000fffe0005u64);
    lemma_e_frob_step_const(E::GEN, 62, 0x55550000fffe0005u64, 0xffffffff0000000au64);
    lemma_e_frob_step_const(E::GEN, 63, 0xffffffff0000000au64, 0x0000000000000002u64);
}

/// Fermat's Little Theorem for the base-field generator `x = E::GEN in GF(2^64)`: `x^(2^64) == x`.
pub proof fn lemma_e_gen_frob_64()
    ensures
        e_frob_spec(E::GEN, 64) == E::GEN,
{
    lemma_e_gen_frob_0_16();
    lemma_e_gen_frob_16_32();
    lemma_e_gen_frob_32_48();
    lemma_e_gen_frob_48_64();
}

} // verus!
