//! Verified multilinear extension, Horner evaluation, padding weight (`lem:suffix`),
//! index MLE, and stacked-hypercube placement helpers.
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/multilinear.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::error::{VerifierError, require};
use crate::field::{
    E, K, Scaled, e_add_spec, e_mul_spec, e_one, e_pow_spec, e_zero,
    lemma_e_add_assoc, lemma_e_add_comm, lemma_e_add_self, lemma_e_add_zero,
    lemma_e_mul_assoc, lemma_e_mul_comm, lemma_e_mul_distrib_left, lemma_e_mul_distrib_right,
    lemma_e_mul_one, lemma_e_mul_zero, lemma_e_one_plus_one_plus, lemma_e_one_plus_r_plus_r,
    lemma_e_one_plus_zero_plus, lemma_e_pow_add, pow2,
};

verus! {

// ============================================================================
// Power-of-two arithmetic & exact log2_ceil / log2_strict
// ============================================================================

pub proof fn lemma_pow2_pos(n: nat)
    ensures
        pow2(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_pow2_pos((n - 1) as nat);
    }
}

pub proof fn lemma_pow2_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow2(a) <= pow2(b),
    decreases b - a,
{
    if a < b {
        lemma_pow2_mono(a, (b - 1) as nat);
        lemma_pow2_pos((b - 1) as nat);
    }
}

pub proof fn lemma_pow2_strict_mono(a: nat, b: nat)
    requires
        a < b,
    ensures
        pow2(a) < pow2(b),
{
    lemma_pow2_mono(a + 1, b);
    lemma_pow2_pos(a);
    assert(pow2(a + 1) == 2 * pow2(a));
}

pub proof fn lemma_pow2_u64_shift(k: nat)
    requires
        k < 64,
    ensures
        (1u64 << (k as u64)) as nat == pow2(k),
    decreases k,
{
    if k == 0 {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
    } else {
        let k1 = (k - 1) as nat;
        lemma_pow2_u64_shift(k1);
        let k1u = k1 as u64;
        let ku = k as u64;
        assert((1u64 << ku) == add(1u64 << k1u, 1u64 << k1u) && (1u64 << k1u) <= 0x4000_0000_0000_0000u64)
            by (bit_vector)
            requires k1u < 63u64, ku == add(k1u, 1u64);
    }
}

pub proof fn lemma_pow2_64()
    ensures
        pow2(64) == 0x1_0000_0000_0000_0000nat,
{
    lemma_pow2_u64_shift(63);
    assert((1u64 << 63u64) == 0x8000_0000_0000_0000u64) by (bit_vector);
    assert(pow2(64) == 2 * pow2(63));
}

pub proof fn lemma_pow2_add_ml(a: nat, b: nat)
    ensures
        pow2(a + b) == pow2(a) * pow2(b),
    decreases a,
{
    if a == 0 {
        assert(1nat * pow2(b) == pow2(b)) by (nonlinear_arith);
    } else {
        let a1 = (a - 1) as nat;
        lemma_pow2_add_ml(a1, b);
        assert(2nat * (pow2(a1) * pow2(b)) == (2nat * pow2(a1)) * pow2(b)) by (nonlinear_arith);
    }
}

/// Verified exact `log2_ceil(value)`: smallest `k` with `value <= 2^k` (and `0` for `value <= 1`).
pub fn log2_ceil(value: u64) -> (out: usize)
    ensures
        value <= 1u64 ==> out == 0,
        value > 1u64 ==> (1 <= out <= 64 && pow2((out - 1) as nat) < (value as nat) && (value as nat) <= pow2(out as nat)),
{
    if value <= 1 {
        return 0;
    }
    let m: u64 = value - 1;
    let mut k: usize = 0;
    let mut cur: u64 = m;
    proof {
        assert((m >> 0u64) == m) by (bit_vector);
    }
    while cur > 0
        invariant
            0 <= k <= 64,
            m == value - 1,
            m >= 1,
            k < 64 ==> cur == (m >> (k as u64)),
            k == 64 ==> cur == 0u64,
            k > 0 ==> (m as nat) >= pow2((k - 1) as nat),
            cur == 0u64 ==> (m as nat) < pow2(k as nat),
        decreases 64 - k,
    {
        proof {
            let ku = k as u64;
            lemma_pow2_u64_shift(k as nat);
            assert((m >> ku) >= 1u64 ==> m >= (1u64 << ku)) by (bit_vector)
                requires ku < 64u64;
            if k == 63 {
                assert((m >> 63u64) > 0u64 ==> m >= (1u64 << 63u64)) by (bit_vector);
                assert(((m >> 63u64) >> 1u64) == 0u64) by (bit_vector);
                lemma_pow2_64();
            } else {
                let k1u = (k + 1) as u64;
                lemma_pow2_u64_shift((k + 1) as nat);
                assert(((m >> ku) >> 1u64) == (m >> k1u)) by (bit_vector)
                    requires ku < 63u64, k1u == add(ku, 1u64);
                assert((m >> k1u) == 0u64 ==> m < (1u64 << k1u)) by (bit_vector)
                    requires k1u < 64u64;
            }
        }
        cur = cur >> 1;
        k = k + 1;
    }
    k
}

/// Verified exact `log2_strict(value)`: succeeds iff `value` is an exact power of two `2^k`.
pub fn log2_strict(value: u64) -> (res: Result<usize, VerifierError>)
    ensures
        res is Ok ==> (res.unwrap() < 64 && value as nat == pow2(res.unwrap() as nat)),
        res is Err ==> (res == Err::<usize, VerifierError>(VerifierError::NotPowerOfTwo) &&
            forall|k: nat| value as nat != pow2(k)),
{
    if value == 0 {
        proof {
            assert forall|k: nat| 0nat != pow2(k) by {
                lemma_pow2_pos(k);
            };
        }
        return Err(VerifierError::NotPowerOfTwo);
    }
    let k = log2_ceil(value);
    if k == 64 {
        proof {
            lemma_pow2_64();
            assert(pow2(63) < (value as nat) && (value as nat) < pow2(64));
            assert forall|j: nat| (value as nat) != pow2(j) by {
                if j <= 63 {
                    lemma_pow2_mono(j, 63);
                } else {
                    lemma_pow2_mono(64, j);
                }
            };
        }
        return Err(VerifierError::NotPowerOfTwo);
    }
    proof {
        lemma_pow2_u64_shift(k as nat);
    }
    let p: u64 = 1u64 << (k as u64);
    if value == p {
        Ok(k)
    } else {
        proof {
            assert forall|j: nat| value as nat != pow2(j) by {
                if k == 0 {
                    assert(value == 1u64);
                } else {
                    assert(pow2((k - 1) as nat) < (value as nat) && (value as nat) < pow2(k as nat));
                    if j <= (k - 1) as nat {
                        lemma_pow2_mono(j, (k - 1) as nat);
                    } else {
                        lemma_pow2_mono(k as nat, j);
                    }
                }
            };
        }
        Err(VerifierError::NotPowerOfTwo)
    }
}

// ============================================================================
// Pure algebraic specifications over `E`
// ============================================================================

pub open spec fn e_sum_spec(xs: Seq<E>) -> E
    decreases xs.len(),
{
    if xs.len() == 0 {
        e_zero()
    } else {
        e_add_spec(e_sum_spec(xs.drop_last()), xs.last())
    }
}

pub open spec fn dot_spec(left: Seq<E>, right: Seq<E>) -> E
    decreases left.len(),
{
    if left.len() == 0 {
        e_zero()
    } else {
        e_add_spec(
            dot_spec(left.drop_last(), right.drop_last()),
            e_mul_spec(left.last(), right.last()),
        )
    }
}

pub open spec fn eq_eval_spec(left: Seq<E>, right: Seq<E>) -> E
    decreases left.len(),
{
    if left.len() == 0 {
        e_one()
    } else {
        e_mul_spec(
            eq_eval_spec(left.drop_last(), right.drop_last()),
            e_add_spec(e_add_spec(e_one(), left.last()), right.last()),
        )
    }
}

pub open spec fn is_bool_e(x: E) -> bool {
    x == e_zero() || x == e_one()
}

pub open spec fn is_bool_seq(xs: Seq<E>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> is_bool_e(xs[i])
}

pub open spec fn bit_e(idx: nat, k: nat) -> E {
    if (idx / pow2(k)) % 2 == 1 { e_one() } else { e_zero() }
}

pub open spec fn bits_e_spec(idx: nat, len: nat) -> Seq<E> {
    Seq::new(len, |k: int| bit_e(idx, k as nat))
}

pub open spec fn eq_kernel_spec(point: Seq<E>) -> Seq<E> {
    Seq::new(pow2(point.len()), |i: int| eq_eval_spec(bits_e_spec(i as nat, point.len()), point))
}

// ============================================================================
// Algebraic lemmas: sum linearity, eq Kronecker delta, eq split, partition of unity
// ============================================================================

pub proof fn lemma_e_sum_snoc(xs: Seq<E>, v: E)
    ensures
        e_sum_spec(xs.push(v)) == e_add_spec(e_sum_spec(xs), v),
{
    assert(xs.push(v).drop_last() =~= xs);
    assert(xs.push(v).last() == v);
}

pub proof fn lemma_e_sum_concat(a: Seq<E>, b: Seq<E>)
    ensures
        e_sum_spec(a + b) == e_add_spec(e_sum_spec(a), e_sum_spec(b)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        lemma_e_add_zero(e_sum_spec(a));
    } else {
        let b1 = b.drop_last();
        lemma_e_sum_concat(a, b1);
        assert((a + b).drop_last() =~= a + b1);
        assert((a + b).last() == b.last());
        lemma_e_add_assoc(e_sum_spec(a), e_sum_spec(b1), b.last());
    }
}

pub proof fn lemma_e_sum_scale_right(xs: Seq<E>, s: E)
    ensures
        e_sum_spec(Seq::new(xs.len(), |i: int| e_mul_spec(xs[i], s))) == e_mul_spec(e_sum_spec(xs), s),
    decreases xs.len(),
{
    let scaled = Seq::new(xs.len(), |i: int| e_mul_spec(xs[i], s));
    if xs.len() == 0 {
        lemma_e_mul_zero(s);
    } else {
        let x1 = xs.drop_last();
        lemma_e_sum_scale_right(x1, s);
        assert(scaled.drop_last() =~= Seq::new(x1.len(), |i: int| e_mul_spec(x1[i], s)));
        lemma_e_mul_distrib_left(e_sum_spec(x1), xs.last(), s);
    }
}

pub proof fn lemma_e_sum_add_pointwise(a: Seq<E>, b: Seq<E>)
    requires
        a.len() == b.len(),
    ensures
        e_sum_spec(Seq::new(a.len(), |i: int| e_add_spec(a[i], b[i]))) ==
            e_add_spec(e_sum_spec(a), e_sum_spec(b)),
    decreases a.len(),
{
    let ab = Seq::new(a.len(), |i: int| e_add_spec(a[i], b[i]));
    if a.len() == 0 {
        lemma_e_add_zero(e_zero());
    } else {
        let a1 = a.drop_last();
        let b1 = b.drop_last();
        lemma_e_sum_add_pointwise(a1, b1);
        assert(ab.drop_last() =~= Seq::new(a1.len(), |i: int| e_add_spec(a1[i], b1[i])));
        let sa = e_sum_spec(a1);
        let sb = e_sum_spec(b1);
        let la = a.last();
        let lb = b.last();
        lemma_e_add_assoc(e_add_spec(sa, sb), la, lb);
        lemma_e_add_assoc(sa, sb, la);
        lemma_e_add_comm(sb, la);
        lemma_e_add_assoc(sa, la, sb);
        lemma_e_add_assoc(e_add_spec(sa, la), sb, lb);
    }
}

pub proof fn lemma_dot_eq_sum(left: Seq<E>, right: Seq<E>)
    requires
        left.len() == right.len(),
    ensures
        dot_spec(left, right) == e_sum_spec(Seq::new(left.len(), |i: int| e_mul_spec(left[i], right[i]))),
    decreases left.len(),
{
    let prods = Seq::new(left.len(), |i: int| e_mul_spec(left[i], right[i]));
    if left.len() > 0 {
        let l1 = left.drop_last();
        let r1 = right.drop_last();
        lemma_dot_eq_sum(l1, r1);
        assert(prods.drop_last() =~= Seq::new(l1.len(), |i: int| e_mul_spec(l1[i], r1[i])));
    }
}

/// On Boolean inputs `{0, 1}^n`, `eq_eval` is the exact Kronecker delta `1_{x == y}`.
pub proof fn lemma_eq_eval_boolean_kronecker(x: Seq<E>, y: Seq<E>)
    requires
        x.len() == y.len(),
        is_bool_seq(x),
        is_bool_seq(y),
    ensures
        eq_eval_spec(x, y) == if x == y { e_one() } else { e_zero() },
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x =~= y);
    } else {
        let x1 = x.drop_last();
        let y1 = y.drop_last();
        lemma_eq_eval_boolean_kronecker(x1, y1);
        let lx = x.last();
        let ly = y.last();
        let factor = e_add_spec(e_add_spec(e_one(), lx), ly);
        // Check all 4 Boolean pairs for `(lx, ly)`:
        assert((1u64 ^ 0u64 ^ 0u64) == 1u64 && (1u64 ^ 1u64 ^ 1u64) == 1u64 &&
            (1u64 ^ 0u64 ^ 1u64) == 0u64 && (1u64 ^ 1u64 ^ 0u64) == 0u64 &&
            (0u64 ^ 0u64 ^ 0u64) == 0u64) by (bit_vector);
        if lx == ly {
            assert(factor == e_one());
            lemma_e_mul_one(eq_eval_spec(x1, y1));
            if x1 == y1 {
                assert(x =~= x1.push(lx));
                assert(y =~= y1.push(ly));
                assert(x =~= y);
            } else {
                assert(x != y);
            }
        } else {
            assert(factor == e_zero());
            lemma_e_mul_zero(eq_eval_spec(x1, y1));
            assert(x != y);
        }
    }
}

/// Factoring identity: `eq(x1 || x2, y1 || y2) == eq(x1, y1) * eq(x2, y2)`.
pub proof fn lemma_eq_eval_concat(x1: Seq<E>, x2: Seq<E>, y1: Seq<E>, y2: Seq<E>)
    requires
        x1.len() == y1.len(),
        x2.len() == y2.len(),
    ensures
        eq_eval_spec(x1 + x2, y1 + y2) == e_mul_spec(eq_eval_spec(x1, y1), eq_eval_spec(x2, y2)),
    decreases x2.len(),
{
    if x2.len() == 0 {
        assert(x1 + x2 =~= x1);
        assert(y1 + y2 =~= y1);
        lemma_e_mul_one(eq_eval_spec(x1, y1));
    } else {
        let x2p = x2.drop_last();
        let y2p = y2.drop_last();
        lemma_eq_eval_concat(x1, x2p, y1, y2p);
        assert((x1 + x2).drop_last() =~= x1 + x2p);
        assert((y1 + y2).drop_last() =~= y1 + y2p);
        let f = e_add_spec(e_add_spec(e_one(), x2.last()), y2.last());
        lemma_e_mul_assoc(eq_eval_spec(x1, y1), eq_eval_spec(x2p, y2p), f);
    }
}

pub proof fn lemma_eq_eval_snoc(x: Seq<E>, y: Seq<E>, a: E, b: E)
    requires
        x.len() == y.len(),
    ensures
        eq_eval_spec(x.push(a), y.push(b)) ==
            e_mul_spec(eq_eval_spec(x, y), e_add_spec(e_add_spec(e_one(), a), b)),
{
    assert(x.push(a).drop_last() =~= x);
    assert(y.push(b).drop_last() =~= y);
}

pub proof fn lemma_eq_eval_cons(a: E, b: E, x: Seq<E>, y: Seq<E>)
    requires
        x.len() == y.len(),
    ensures
        eq_eval_spec(seq![a] + x, seq![b] + y) ==
            e_mul_spec(e_add_spec(e_add_spec(e_one(), a), b), eq_eval_spec(x, y)),
{
    lemma_eq_eval_concat(seq![a], x, seq![b], y);
    let f = e_add_spec(e_add_spec(e_one(), a), b);
    assert(seq![a].drop_last() =~= Seq::<E>::empty());
    assert(seq![b].drop_last() =~= Seq::<E>::empty());
    assert(seq![a].last() == a && seq![b].last() == b);
    assert(eq_eval_spec(Seq::<E>::empty(), Seq::<E>::empty()) == e_one());
    lemma_e_mul_one(f);
    assert(eq_eval_spec(seq![a], seq![b]) == f);
}

proof fn lemma_bits_e_high_bit(idx: nat, k: nat)
    requires
        idx < pow2(k),
    ensures
        bits_e_spec(idx, k + 1) =~= bits_e_spec(idx, k).push(e_zero()),
        bits_e_spec(idx + pow2(k), k + 1) =~= bits_e_spec(idx, k).push(e_one()),
{
    lemma_pow2_pos(k);
    assert forall|j: int| 0 <= j < (k + 1) as int implies
        bits_e_spec(idx, k + 1)[j] == bits_e_spec(idx, k).push(e_zero())[j] &&
        bits_e_spec(idx + pow2(k), k + 1)[j] == bits_e_spec(idx, k).push(e_one())[j]
    by {
        if j == k as int {
            assert(idx / pow2(k) == 0) by (nonlinear_arith)
                requires idx < pow2(k), pow2(k) >= 1;
            assert((idx + pow2(k)) / pow2(k) == 1) by (nonlinear_arith)
                requires idx < pow2(k), pow2(k) >= 1;
        } else {
            let jn = j as nat;
            lemma_pow2_add_ml(jn, (k - jn) as nat);
            assert(pow2(k) == pow2(jn) * pow2((k - jn) as nat));
            assert((k - jn) >= 1);
            lemma_pow2_pos(((k - jn) - 1) as nat);
            let half = pow2(((k - jn) - 1) as nat);
            assert(pow2((k - jn) as nat) == 2 * half);
            lemma_pow2_pos(jn);
            assert((idx + pow2(jn) * (2 * half)) / pow2(jn) == idx / pow2(jn) + 2 * half)
                by (nonlinear_arith)
                requires pow2(jn) >= 1, half >= 1;
            assert((idx / pow2(jn) + 2 * half) % 2 == (idx / pow2(jn)) % 2);
        }
    };
}

proof fn lemma_bits_e_low_bit(idx: nat, k: nat)
    ensures
        bits_e_spec(2 * idx, k + 1) =~= seq![e_zero()] + bits_e_spec(idx, k),
        bits_e_spec(2 * idx + 1, k + 1) =~= seq![e_one()] + bits_e_spec(idx, k),
{
    assert forall|j: int| 0 <= j < (k + 1) as int implies
        bits_e_spec(2 * idx, k + 1)[j] == (seq![e_zero()] + bits_e_spec(idx, k))[j] &&
        bits_e_spec(2 * idx + 1, k + 1)[j] == (seq![e_one()] + bits_e_spec(idx, k))[j]
    by {
        if j == 0 {
            assert(pow2(0) == 1);
            assert((2 * idx) / 1 == 2 * idx && (2 * idx) % 2 == 0);
            assert((2 * idx + 1) / 1 == 2 * idx + 1 && (2 * idx + 1) % 2 == 1);
        } else {
            let j1 = (j - 1) as nat;
            lemma_pow2_pos(j1);
            assert(pow2(j as nat) == 2 * pow2(j1));
            assert((2 * idx) / (2 * pow2(j1)) == idx / pow2(j1)) by (nonlinear_arith)
                requires pow2(j1) >= 1;
            assert((2 * idx + 1) / (2 * pow2(j1)) == idx / pow2(j1)) by (nonlinear_arith)
                requires pow2(j1) >= 1;
        }
    };
}

/// Partition of unity: `sum_{i < 2^n} eq(i, point) == 1` for every `point` in `E^n`.
pub proof fn lemma_eq_kernel_sum_one(point: Seq<E>)
    ensures
        e_sum_spec(eq_kernel_spec(point)) == e_one(),
    decreases point.len(),
{
    if point.len() == 0 {
        let k0 = eq_kernel_spec(point);
        assert(k0.len() == 1);
        assert(k0[0] == e_one());
        assert(k0.drop_last() =~= Seq::<E>::empty());
        assert(k0.last() == e_one());
        assert(e_sum_spec(Seq::<E>::empty()) == e_zero());
        lemma_e_add_zero(e_one());
    } else {
        let p1 = point.drop_last();
        let r = point.last();
        let n = p1.len();
        lemma_eq_kernel_sum_one(p1);
        let k_prev = eq_kernel_spec(p1);
        let k_cur = eq_kernel_spec(point);
        let one_plus_r = e_add_spec(e_one(), r);
        let low = Seq::new(pow2(n), |i: int| e_mul_spec(k_prev[i], one_plus_r));
        let high = Seq::new(pow2(n), |i: int| e_mul_spec(k_prev[i], r));
        assert forall|i: int| 0 <= i < pow2(n) implies
            k_cur[i] == low[i] && k_cur[i + pow2(n) as int] == high[i]
        by {
            lemma_bits_e_high_bit(i as nat, n);
            assert(bits_e_spec(i as nat, n + 1) == bits_e_spec(i as nat, n).push(e_zero()));
            assert(bits_e_spec(i as nat + pow2(n), n + 1) == bits_e_spec(i as nat, n).push(e_one()));
            assert(point == p1.push(r));
            lemma_eq_eval_snoc(bits_e_spec(i as nat, n), p1, e_zero(), r);
            lemma_eq_eval_snoc(bits_e_spec(i as nat, n), p1, e_one(), r);
            lemma_e_one_plus_zero_plus(r);
            lemma_e_one_plus_one_plus(r);
        };
        assert(k_cur =~= low + high);
        lemma_e_sum_concat(low, high);
        lemma_e_sum_scale_right(k_prev, one_plus_r);
        lemma_e_sum_scale_right(k_prev, r);
        lemma_e_mul_one(one_plus_r);
        lemma_e_mul_one(r);
        assert(e_sum_spec(low) == one_plus_r);
        assert(e_sum_spec(high) == r);
        lemma_e_one_plus_r_plus_r(r);
    }
}

// ============================================================================
// Verified `Scaler` + `eq_kernel` + `eq_eval` + `dot` + `multilinear_eval`
// ============================================================================

/// Multiplication by `r`, through [`Scaled`] once it multiplies enough values to repay the table.
enum Scaler {
    Table(Scaled),
    Plain(E),
}

impl Scaler {
    spec fn factor_spec(&self) -> E {
        match self {
            Scaler::Table(t) => t.factor@,
            Scaler::Plain(r) => *r,
        }
    }

    spec fn wf(&self) -> bool {
        match self {
            Scaler::Table(t) => t.wf(),
            Scaler::Plain(_) => true,
        }
    }

    fn new(r: E, uses: usize) -> (out: Self)
        ensures
            out.wf(),
            out.factor_spec() == r,
    {
        if uses >= 256 {
            Scaler::Table(Scaled::new(r))
        } else {
            Scaler::Plain(r)
        }
    }

    fn mul(&self, value: E) -> (out: E)
        requires
            self.wf(),
        ensures
            out == e_mul_spec(value, self.factor_spec()),
    {
        match self {
            Scaler::Table(table) => table.mul(value),
            Scaler::Plain(r) => value.mul_e(*r),
        }
    }
}

/// `eq(i, point)` for every index `i`, LSB-first, at one product per entry: `v * (1 + r) = v + v * r`.
pub fn eq_kernel(point: &[E]) -> (out: Vec<E>)
    requires
        point.len() < 30,
    ensures
        out@ == eq_kernel_spec(point@),
{
    let n = point.len();
    let total_u64: u64 = 1u64 << (n as u64);
    proof {
        lemma_pow2_u64_shift(n as nat);
        lemma_pow2_pos(n as nat);
        assert((1u64 << (n as u64)) <= (1u64 << 29u64)) by (bit_vector) requires (n as u64) < 30u64;
        assert((1u64 << 29u64) == 536_870_912u64) by (bit_vector);
    }
    let total: usize = total_u64 as usize;
    let mut out: Vec<E> = Vec::new();
    let mut init_i: usize = 0;
    while init_i < total
        invariant
            0 <= init_i <= total,
            out.len() == init_i,
            total as nat == pow2(n as nat),
        decreases total - init_i,
    {
        out.push(E::ZERO);
        init_i = init_i + 1;
    }
    out.set(0, E::ONE);
    proof {
        assert(pow2(0) == 1);
        assert(point@.subrange(0, 0) =~= Seq::<E>::empty());
        assert(out@.subrange(0, 1) =~= eq_kernel_spec(point@.subrange(0, 0)));
    }
    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n < 30,
            n == point.len(),
            out.len() == total,
            total as nat == pow2(n as nat),
            pow2(k as nat) <= total as nat,
            out@.subrange(0, pow2(k as nat) as int) == eq_kernel_spec(point@.subrange(0, k as int)),
        decreases n - k,
    {
        let r = point[k];
        let half_u64: u64 = 1u64 << (k as u64);
        proof {
            lemma_pow2_u64_shift(k as nat);
            lemma_pow2_mono((k + 1) as nat, n as nat);
            assert(pow2((k + 1) as nat) == 2 * pow2(k as nat));
            assert((1u64 << (k as u64)) < (1u64 << 30u64)) by (bit_vector) requires (k as u64) < 30u64;
            assert((1u64 << 30u64) == 1_073_741_824u64) by (bit_vector);
        }
        let half: usize = half_u64 as usize;
        let scale = Scaler::new(r, half);
        let ghost prev_prefix = eq_kernel_spec(point@.subrange(0, k as int));
        let mut i: usize = 0;
        while i < half
            invariant
                0 <= k < n < 30,
                n == point.len(),
                0 <= i <= half,
                half as nat == pow2(k as nat),
                2 * half <= out.len(),
                out.len() == total,
                total as nat == pow2(n as nat),
                scale.wf(),
                scale.factor_spec() == r,
                r == point@[k as int],
                prev_prefix == eq_kernel_spec(point@.subrange(0, k as int)),
                prev_prefix.len() == half,
                forall|j: int| 0 <= j < i ==>
                    out@[j] == e_mul_spec(prev_prefix[j], e_add_spec(e_one(), r)) &&
                    out@[half as int + j] == e_mul_spec(prev_prefix[j], r),
                forall|j: int| i <= j < half ==> out@[j] == prev_prefix[j],
            decreases half - i,
        {
            let v = out[i];
            let h = scale.mul(v);
            let new_v = v.add_e(h);
            out.set(half + i, h);
            out.set(i, new_v);
            proof {
                lemma_e_mul_distrib_right(v, e_one(), r);
                lemma_e_mul_one(v);
            }
            i = i + 1;
        }
        proof {
            let p_prev = point@.subrange(0, k as int);
            let p_next = point@.subrange(0, (k + 1) as int);
            assert(p_next =~= p_prev.push(r));
            let next_spec = eq_kernel_spec(p_next);
            assert forall|j: int| 0 <= j < (2 * half) as int implies out@[j] == next_spec[j] by {
                lemma_e_one_plus_zero_plus(r);
                lemma_e_one_plus_one_plus(r);
                assert(p_next == p_prev.push(r));
                if j < half as int {
                    lemma_bits_e_high_bit(j as nat, k as nat);
                    assert(bits_e_spec(j as nat, (k + 1) as nat) == bits_e_spec(j as nat, k as nat).push(e_zero()));
                    lemma_eq_eval_snoc(bits_e_spec(j as nat, k as nat), p_prev, e_zero(), r);
                    assert(prev_prefix[j] == eq_eval_spec(bits_e_spec(j as nat, k as nat), p_prev));
                    assert(out@[j] == e_mul_spec(prev_prefix[j], e_add_spec(e_one(), r)));
                    assert(next_spec[j] == eq_eval_spec(bits_e_spec(j as nat, (k + 1) as nat), p_next));
                } else {
                    let j0 = (j - half as int) as nat;
                    lemma_bits_e_high_bit(j0, k as nat);
                    assert(j as nat == j0 + pow2(k as nat));
                    assert(bits_e_spec(j as nat, (k + 1) as nat) == bits_e_spec(j0, k as nat).push(e_one()));
                    lemma_eq_eval_snoc(bits_e_spec(j0, k as nat), p_prev, e_one(), r);
                    assert(prev_prefix[j0 as int] == eq_eval_spec(bits_e_spec(j0, k as nat), p_prev));
                    assert(out@[j] == out@[half as int + j0 as int]);
                    assert(out@[j] == e_mul_spec(prev_prefix[j0 as int], r));
                    assert(next_spec[j] == eq_eval_spec(bits_e_spec(j as nat, (k + 1) as nat), p_next));
                }
            };
            assert(out@.subrange(0, pow2((k + 1) as nat) as int) =~= next_spec);
        }
        k = k + 1;
    }
    proof {
        assert(point@.subrange(0, n as int) =~= point@);
        assert(out@.subrange(0, pow2(n as nat) as int) =~= out@);
    }
    out
}

pub fn eq_eval(left: &[E], right: &[E]) -> (out: E)
    requires
        left.len() == right.len(),
    ensures
        out == eq_eval_spec(left@, right@),
{
    let mut result = E::ONE;
    let mut i: usize = 0;
    while i < left.len()
        invariant
            0 <= i <= left.len(),
            left.len() == right.len(),
            result == eq_eval_spec(left@.subrange(0, i as int), right@.subrange(0, i as int)),
        decreases left.len() - i,
    {
        let factor = E::ONE.add_e(left[i]).add_e(right[i]);
        result = result.mul_e(factor);
        proof {
            assert(left@.subrange(0, (i + 1) as int).drop_last() =~= left@.subrange(0, i as int));
            assert(right@.subrange(0, (i + 1) as int).drop_last() =~= right@.subrange(0, i as int));
        }
        i = i + 1;
    }
    proof {
        assert(left@.subrange(0, left.len() as int) =~= left@);
        assert(right@.subrange(0, right.len() as int) =~= right@);
    }
    result
}

pub fn dot(left: &[E], right: &[E]) -> (out: E)
    requires
        left.len() == right.len(),
    ensures
        out == dot_spec(left@, right@),
{
    let mut result = E::ZERO;
    let mut i: usize = 0;
    while i < left.len()
        invariant
            0 <= i <= left.len(),
            left.len() == right.len(),
            result == dot_spec(left@.subrange(0, i as int), right@.subrange(0, i as int)),
        decreases left.len() - i,
    {
        result = result.add_e(left[i].mul_e(right[i]));
        proof {
            assert(left@.subrange(0, (i + 1) as int).drop_last() =~= left@.subrange(0, i as int));
            assert(right@.subrange(0, (i + 1) as int).drop_last() =~= right@.subrange(0, i as int));
        }
        i = i + 1;
    }
    proof {
        assert(left@.subrange(0, left.len() as int) =~= left@);
        assert(right@.subrange(0, right.len() as int) =~= right@);
    }
    result
}

/// Core fold step lemma: folding adjacent pairs `(cur[2*i], cur[2*i+1])` with `r = point[0]`
/// preserves the inner product with `eq_kernel_spec(point)`!
proof fn lemma_fold_preserves_dot(cur: Seq<E>, next: Seq<E>, point: Seq<E>)
    requires
        point.len() >= 1,
        cur.len() == pow2(point.len()),
        next.len() == pow2((point.len() - 1) as nat),
        forall|i: int| 0 <= i < next.len() ==>
            next[i] == e_add_spec(cur[2 * i], e_mul_spec(e_add_spec(cur[2 * i], cur[2 * i + 1]), point[0])),
    ensures
        dot_spec(next, eq_kernel_spec(point.subrange(1, point.len() as int))) ==
            dot_spec(cur, eq_kernel_spec(point)),
{
    let r = point[0];
    let rest = point.subrange(1, point.len() as int);
    assert(point =~= seq![r] + rest);
    let k_rest = eq_kernel_spec(rest);
    let k_full = eq_kernel_spec(point);
    lemma_fold_prefix_dot(cur, next, r, rest, k_rest, k_full, next.len());
    assert(next.subrange(0, next.len() as int) =~= next);
    assert(k_rest.subrange(0, next.len() as int) =~= k_rest);
    assert(cur.subrange(0, (2 * next.len()) as int) =~= cur);
    assert(k_full.subrange(0, (2 * next.len()) as int) =~= k_full);
}

proof fn lemma_fold_prefix_dot(
    cur: Seq<E>,
    next: Seq<E>,
    r: E,
    rest: Seq<E>,
    k_rest: Seq<E>,
    k_full: Seq<E>,
    m: nat,
)
    requires
        cur.len() == 2 * next.len(),
        next.len() == pow2(rest.len()),
        k_rest == eq_kernel_spec(rest),
        k_full == eq_kernel_spec(seq![r] + rest),
        m <= next.len(),
        forall|i: int| 0 <= i < next.len() ==>
            next[i] == e_add_spec(cur[2 * i], e_mul_spec(e_add_spec(cur[2 * i], cur[2 * i + 1]), r)),
    ensures
        dot_spec(next.subrange(0, m as int), k_rest.subrange(0, m as int)) ==
            dot_spec(cur.subrange(0, (2 * m) as int), k_full.subrange(0, (2 * m) as int)),
    decreases m,
{
    if m > 0 {
        let m1 = (m - 1) as nat;
        lemma_fold_prefix_dot(cur, next, r, rest, k_rest, k_full, m1);
        let i = m1 as int;
        assert(next.subrange(0, m as int).drop_last() =~= next.subrange(0, m1 as int));
        assert(k_rest.subrange(0, m as int).drop_last() =~= k_rest.subrange(0, m1 as int));
        assert(cur.subrange(0, (2 * m) as int).drop_last() =~= cur.subrange(0, (2 * m1 + 1) as int));
        assert(k_full.subrange(0, (2 * m) as int).drop_last() =~= k_full.subrange(0, (2 * m1 + 1) as int));
        assert(cur.subrange(0, (2 * m1 + 1) as int).drop_last() =~= cur.subrange(0, (2 * m1) as int));
        assert(k_full.subrange(0, (2 * m1 + 1) as int).drop_last() =~= k_full.subrange(0, (2 * m1) as int));

        // Prove `next[i] * k_rest[i] == cur[2i] * k_full[2i] + cur[2i+1] * k_full[2i+1]`.
        lemma_bits_e_low_bit(m1, rest.len());
        lemma_eq_eval_cons(e_zero(), r, bits_e_spec(m1, rest.len()), rest);
        lemma_eq_eval_cons(e_one(), r, bits_e_spec(m1, rest.len()), rest);
        let one_plus_r = e_add_spec(e_one(), r);
        lemma_e_one_plus_zero_plus(r);
        lemma_e_one_plus_one_plus(r);
        assert(k_full[2 * i] == e_mul_spec(one_plus_r, k_rest[i]));
        assert(k_full[2 * i + 1] == e_mul_spec(r, k_rest[i]));

        let a = cur[2 * i];
        let b = cur[2 * i + 1];
        let w = k_rest[i];
        // `next[i] = a + (a + b) * r = a * (1 + r) + b * r`:
        lemma_e_mul_distrib_left(a, b, r);
        lemma_e_mul_distrib_right(a, e_one(), r);
        lemma_e_mul_one(a);
        lemma_e_add_assoc(a, e_mul_spec(a, r), e_mul_spec(b, r));
        assert(next[i] == e_add_spec(e_mul_spec(a, one_plus_r), e_mul_spec(b, r)));
        lemma_e_mul_distrib_left(e_mul_spec(a, one_plus_r), e_mul_spec(b, r), w);
        lemma_e_mul_assoc(a, one_plus_r, w);
        lemma_e_mul_assoc(b, r, w);
        let prev_dot = dot_spec(next.subrange(0, m1 as int), k_rest.subrange(0, m1 as int));
        let mid_dot = dot_spec(cur.subrange(0, (2 * m1 + 1) as int), k_full.subrange(0, (2 * m1 + 1) as int));
        assert(mid_dot == e_add_spec(prev_dot, e_mul_spec(a, k_full[2 * i])));
        assert(dot_spec(cur.subrange(0, (2 * m) as int), k_full.subrange(0, (2 * m) as int)) ==
            e_add_spec(mid_dot, e_mul_spec(b, k_full[2 * i + 1])));
        assert(dot_spec(next.subrange(0, m as int), k_rest.subrange(0, m as int)) ==
            e_add_spec(prev_dot, e_mul_spec(next[i], w)));
        lemma_e_add_assoc(prev_dot, e_mul_spec(a, k_full[2 * i]), e_mul_spec(b, k_full[2 * i + 1]));
    }
}

pub open spec fn mle_eval_spec(mle: Seq<E>, point: Seq<E>) -> E {
    dot_spec(mle, eq_kernel_spec(point))
}

/// Verified multilinear extension evaluation: returns `dot(mle, eq_kernel(point))` via `Scaler` folds.
pub fn multilinear_eval(mle: &[E], point: &[E]) -> (res: Result<E, VerifierError>)
    ensures
        res is Ok ==> (point.len() < 64 && mle.len() as nat == pow2(point@.len()) &&
            res.unwrap() == mle_eval_spec(mle@, point@)),
        res is Err ==> (res == Err::<E, VerifierError>(VerifierError::MultilinearSize) &&
            !(point.len() < 64 && mle.len() as nat == pow2(point@.len()))),
{
    if point.len() >= 64 {
        return Err(VerifierError::MultilinearSize);
    }
    let expected_u64: u64 = 1u64 << (point.len() as u64);
    proof {
        lemma_pow2_u64_shift(point@.len());
    }
    if (mle.len() as u64) != expected_u64 {
        return Err(VerifierError::MultilinearSize);
    }
    let mut cur: Vec<E> = Vec::new();
    let mut copy_i: usize = 0;
    while copy_i < mle.len()
        invariant
            0 <= copy_i <= mle.len(),
            cur@ == mle@.subrange(0, copy_i as int),
        decreases mle.len() - copy_i,
    {
        cur.push(mle[copy_i]);
        copy_i = copy_i + 1;
    }
    proof {
        assert(cur@ =~= mle@);
        assert(point@.subrange(0, point.len() as int) =~= point@);
    }
    let mut round: usize = 0;
    while round < point.len()
        invariant
            0 <= round <= point.len() < 64,
            cur.len() as nat == pow2((point.len() - round) as nat),
            dot_spec(cur@, eq_kernel_spec(point@.subrange(round as int, point.len() as int))) ==
                mle_eval_spec(mle@, point@),
        decreases point.len() - round,
    {
        let r = point[round];
        let half = cur.len() / 2;
        proof {
            assert(pow2((point.len() - round) as nat) == 2 * pow2((point.len() - round - 1) as nat));
            assert(cur.len() == 2 * half);
        }
        let scale = Scaler::new(r, half);
        let ghost prev_cur = cur@;
        let mut next: Vec<E> = Vec::new();
        let mut i: usize = 0;
        while i < half
            invariant
                0 <= i <= half,
                cur@ == prev_cur,
                cur.len() == 2 * half,
                next.len() == i,
                scale.wf(),
                scale.factor_spec() == r,
                forall|j: int| 0 <= j < i ==>
                    next@[j] == e_add_spec(prev_cur[2 * j], e_mul_spec(e_add_spec(prev_cur[2 * j], prev_cur[2 * j + 1]), r)),
            decreases half - i,
        {
            let lo = cur[2 * i];
            let hi = cur[2 * i + 1];
            let folded = lo.add_e(scale.mul(lo.add_e(hi)));
            next.push(folded);
            i = i + 1;
        }
        proof {
            let rem = point@.subrange(round as int, point.len() as int);
            assert(rem.subrange(1, rem.len() as int) =~= point@.subrange((round + 1) as int, point.len() as int));
            lemma_fold_preserves_dot(prev_cur, next@, rem);
        }
        cur = next;
        round = round + 1;
    }
    proof {
        assert(pow2(0) == 1);
        assert(cur@.len() == 1);
        assert(point@.subrange(point.len() as int, point.len() as int) =~= Seq::<E>::empty());
        let k0 = eq_kernel_spec(Seq::<E>::empty());
        assert(k0.len() == 1 && k0[0] == e_one());
        assert(cur@.drop_last() =~= Seq::<E>::empty());
        assert(k0.drop_last() =~= Seq::<E>::empty());
        assert(cur@.last() == cur@[0] && k0.last() == e_one());
        assert(dot_spec(Seq::<E>::empty(), Seq::<E>::empty()) == e_zero());
        lemma_e_mul_one(cur@[0]);
        lemma_e_add_zero(cur@[0]);
        assert(dot_spec(cur@, k0) == cur@[0]);
    }
    Ok(cur[0])
}

/// Verified `multilinear_eval` for base-field `K` tables (embeds `K -> E`).
pub fn multilinear_eval_k(mle: &[K], point: &[E]) -> (res: Result<E, VerifierError>)
    ensures
        res is Ok ==> (point.len() < 64 && mle.len() as nat == pow2(point@.len()) &&
            res.unwrap() == mle_eval_spec(Seq::new(mle@.len(), |i: int| E { c0: mle@[i].0, c1: 0u64 }), point@)),
        res is Err ==> (res == Err::<E, VerifierError>(VerifierError::MultilinearSize) &&
            !(point.len() < 64 && mle.len() as nat == pow2(point@.len()))),
{
    if point.len() >= 64 {
        return Err(VerifierError::MultilinearSize);
    }
    let expected_u64: u64 = 1u64 << (point.len() as u64);
    proof {
        lemma_pow2_u64_shift(point@.len());
    }
    if (mle.len() as u64) != expected_u64 {
        return Err(VerifierError::MultilinearSize);
    }
    let mut lifted: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < mle.len()
        invariant
            0 <= i <= mle.len(),
            lifted.len() == i,
            forall|j: int| 0 <= j < i ==> lifted@[j] == (E { c0: mle@[j].0, c1: 0u64 }),
        decreases mle.len() - i,
    {
        lifted.push(E::from_k(mle[i]));
        i = i + 1;
    }
    proof {
        assert(lifted@ =~= Seq::new(mle@.len(), |j: int| E { c0: mle@[j].0, c1: 0u64 }));
    }
    multilinear_eval(lifted.as_slice(), point)
}

// ============================================================================
// Verified `padding_weight` (`lem:suffix`: exact MLE of `[z >= n]`)
// ============================================================================

pub open spec fn padding_low_spec(point: Seq<E>, n: nat) -> E
    decreases point.len(),
{
    if point.len() == 0 {
        e_one()
    } else {
        let k = (point.len() - 1) as nat;
        let pad = padding_low_spec(point.drop_last(), n);
        let b = bit_e(n, k);
        let r = point.last();
        e_add_spec(
            e_mul_spec(e_add_spec(e_one(), b), r),
            e_mul_spec(e_add_spec(e_add_spec(e_one(), b), r), pad),
        )
    }
}

pub open spec fn padding_weight_spec(point: Seq<E>, n: nat) -> E {
    e_mul_spec(e_add_spec(e_one(), bit_e(n, point.len())), padding_low_spec(point, n))
}

pub open spec fn suffix_indicator_seq(len: nat, n: nat) -> Seq<E> {
    Seq::new(pow2(len), |z: int| if (z as nat) >= n { e_one() } else { e_zero() })
}

/// Splitting an MLE along its highest coordinate `r = point.last()`:
/// `mle(f, p1 || [r]) == mle(f_lo, p1) * (1 + r) + mle(f_hi, p1) * r`.
pub proof fn lemma_mle_split_last(f: Seq<E>, point: Seq<E>)
    requires
        point.len() >= 1,
        f.len() == pow2(point.len()),
    ensures
        mle_eval_spec(f, point) == e_add_spec(
            e_mul_spec(mle_eval_spec(f.subrange(0, pow2((point.len() - 1) as nat) as int), point.drop_last()), e_add_spec(e_one(), point.last())),
            e_mul_spec(mle_eval_spec(f.subrange(pow2((point.len() - 1) as nat) as int, f.len() as int), point.drop_last()), point.last()),
        ),
{
    let p1 = point.drop_last();
    let r = point.last();
    let k1 = p1.len();
    let half = pow2(k1);
    assert(pow2(point.len()) == 2 * half);
    assert(point =~= p1.push(r));
    let eq_cur = eq_kernel_spec(point);
    let eq_prev = eq_kernel_spec(p1);
    let one_plus_r = e_add_spec(e_one(), r);
    let f_lo = f.subrange(0, half as int);
    let f_hi = f.subrange(half as int, (2 * half) as int);

    lemma_dot_eq_sum(f, eq_cur);
    let prods = Seq::new(2 * half, |z: int| e_mul_spec(f[z], eq_cur[z]));
    let lo_raw = Seq::new(half, |z: int| e_mul_spec(f_lo[z], eq_prev[z]));
    let hi_raw = Seq::new(half, |z: int| e_mul_spec(f_hi[z], eq_prev[z]));
    let lo_prods = Seq::new(half, |z: int| e_mul_spec(lo_raw[z], one_plus_r));
    let hi_prods = Seq::new(half, |z: int| e_mul_spec(hi_raw[z], r));
    assert forall|z: int| 0 <= z < half as int implies
        prods[z] == lo_prods[z] && prods[z + half as int] == hi_prods[z]
    by {
        lemma_bits_e_high_bit(z as nat, k1);
        assert(bits_e_spec(z as nat, k1 + 1) == bits_e_spec(z as nat, k1).push(e_zero()));
        assert(bits_e_spec(z as nat + half, k1 + 1) == bits_e_spec(z as nat, k1).push(e_one()));
        lemma_eq_eval_snoc(bits_e_spec(z as nat, k1), p1, e_zero(), r);
        lemma_eq_eval_snoc(bits_e_spec(z as nat, k1), p1, e_one(), r);
        lemma_e_one_plus_zero_plus(r);
        lemma_e_one_plus_one_plus(r);
        lemma_e_mul_assoc(f_lo[z], eq_prev[z], one_plus_r);
        lemma_e_mul_assoc(f_hi[z], eq_prev[z], r);
    };
    assert(prods =~= lo_prods + hi_prods);
    lemma_e_sum_concat(lo_prods, hi_prods);
    lemma_e_sum_scale_right(lo_raw, one_plus_r);
    lemma_e_sum_scale_right(hi_raw, r);
    lemma_dot_eq_sum(f_lo, eq_prev);
    lemma_dot_eq_sum(f_hi, eq_prev);
}

/// Proof of Lemma `lem:suffix`: for any `n <= 2^k`, `padding_weight_spec(point, n)` is the exact
/// multilinear extension of `[z >= n]` over the Boolean hypercube `{0, 1}^k`!
pub proof fn lemma_padding_weight_is_mle(point: Seq<E>, n: nat)
    requires
        n <= pow2(point.len()),
    ensures
        padding_weight_spec(point, n) == mle_eval_spec(suffix_indicator_seq(point.len(), n), point),
    decreases point.len(),
{
    let k = point.len();
    lemma_pow2_pos(k);
    if k == 0 {
        assert(pow2(0) == 1);
        let ind = suffix_indicator_seq(0, n);
        let eq0 = eq_kernel_spec(point);
        assert(ind.len() == 1 && eq0.len() == 1);
        assert(ind.drop_last() =~= Seq::<E>::empty());
        assert(eq0.drop_last() =~= Seq::<E>::empty());
        assert(dot_spec(Seq::<E>::empty(), Seq::<E>::empty()) == e_zero());
        assert(eq0[0] == e_one());
        if n == 0 {
            assert(bit_e(0, 0) == e_zero());
            assert((1u64 ^ 0u64) == 1u64 && (0u64 ^ 0u64) == 0u64) by (bit_vector);
            lemma_e_mul_one(e_one());
            lemma_e_add_zero(e_one());
        } else {
            assert(n == 1);
            assert(1nat / 1nat == 1nat && (1nat % 2nat) == 1nat);
            assert(bit_e(1, 0) == e_one());
            assert((1u64 ^ 1u64) == 0u64 && (0u64 ^ 0u64) == 0u64) by (bit_vector);
            lemma_e_mul_zero(e_one());
            lemma_e_add_zero(e_zero());
        }
    } else {
        let p1 = point.drop_last();
        let r = point.last();
        let k1 = p1.len();
        let half = pow2(k1);
        assert(pow2(k) == 2 * half);
        let ind = suffix_indicator_seq(k, n);
        let one_plus_r = e_add_spec(e_one(), r);
        lemma_mle_split_last(ind, point);
        let lo_ind = ind.subrange(0, half as int);
        let hi_ind = ind.subrange(half as int, (2 * half) as int);

        if n == 2 * half {
            assert(n / pow2(k) == 1) by (nonlinear_arith) requires n == 2 * half, pow2(k) == 2 * half, half >= 1;
            assert(bit_e(n, k) == e_one());
            assert((1u64 ^ 1u64) == 0u64 && (0u64 ^ 0u64) == 0u64) by (bit_vector);
            lemma_e_mul_zero(padding_low_spec(point, n));
            assert(lo_ind =~= suffix_indicator_seq(k1, half));
            assert(hi_ind =~= suffix_indicator_seq(k1, half));
            lemma_padding_weight_is_mle(p1, half);
            assert(half / pow2(k1) == 1) by (nonlinear_arith) requires half == pow2(k1), half >= 1;
            assert(bit_e(half, k1) == e_one());
            lemma_e_mul_zero(padding_low_spec(p1, half));
            lemma_e_mul_zero(one_plus_r);
            lemma_e_mul_zero(r);
            lemma_e_add_zero(e_zero());
        } else {
            assert(n / pow2(k) == 0) by (nonlinear_arith) requires n < 2 * half, pow2(k) == 2 * half, half >= 1;
            assert(bit_e(n, k) == e_zero());
            assert((1u64 ^ 0u64) == 1u64 && (0u64 ^ 0u64) == 0u64) by (bit_vector);
            lemma_e_mul_one(padding_low_spec(point, n));
            if n < half {
                assert(n / half == 0) by (nonlinear_arith) requires n < half, half >= 1;
                assert(bit_e(n, k1) == e_zero());
                lemma_padding_weight_is_mle(p1, n);
                lemma_e_mul_one(padding_low_spec(p1, n));
                assert(lo_ind =~= suffix_indicator_seq(k1, n));
                assert(hi_ind =~= suffix_indicator_seq(k1, 0));
                lemma_mle_all_ones(p1);
                assert(mle_eval_spec(hi_ind, p1) == e_one());
                lemma_e_mul_one(r);
                lemma_e_one_plus_zero_plus(r);
                let pad = padding_low_spec(p1, n);
                lemma_e_mul_comm(one_plus_r, pad);
                lemma_e_add_comm(r, e_mul_spec(one_plus_r, pad));
            } else {
                let n_rem = (n - half) as nat;
                assert(n / half == 1) by (nonlinear_arith) requires half <= n < 2 * half, half >= 1;
                assert(bit_e(n, k1) == e_one());
                lemma_padding_low_mod(p1, n, n_rem);
                lemma_padding_weight_is_mle(p1, n_rem);
                assert(n_rem / half == 0) by (nonlinear_arith) requires n_rem < half, half >= 1;
                assert(bit_e(n_rem, k1) == e_zero());
                lemma_e_mul_one(padding_low_spec(p1, n_rem));
                assert(hi_ind =~= suffix_indicator_seq(k1, n_rem));
                assert(lo_ind =~= suffix_indicator_seq(k1, half));
                lemma_padding_weight_is_mle(p1, half);
                assert(half / half == 1) by (nonlinear_arith) requires half >= 1;
                assert(bit_e(half, k1) == e_one());
                assert((1u64 ^ 1u64) == 0u64 && (0u64 ^ 0u64) == 0u64) by (bit_vector);
                lemma_e_mul_zero(padding_low_spec(p1, half));
                lemma_e_mul_zero(one_plus_r);
                lemma_e_add_zero(e_mul_spec(padding_low_spec(p1, n_rem), r));
                lemma_e_one_plus_one_plus(r);
                lemma_e_mul_zero(r);
                let pad = padding_low_spec(p1, n_rem);
                lemma_e_add_zero(e_mul_spec(r, pad));
                lemma_e_mul_comm(r, pad);
            }
        }
    }
}

proof fn lemma_mle_all_ones(point: Seq<E>)
    ensures
        mle_eval_spec(suffix_indicator_seq(point.len(), 0), point) == e_one(),
{
    let ind = suffix_indicator_seq(point.len(), 0);
    let eq_p = eq_kernel_spec(point);
    lemma_dot_eq_sum(ind, eq_p);
    let prods = Seq::new(ind.len(), |z: int| e_mul_spec(ind[z], eq_p[z]));
    assert forall|z: int| 0 <= z < ind.len() implies prods[z] == eq_p[z] by {
        lemma_e_mul_one(eq_p[z]);
    };
    assert(prods =~= eq_p);
    lemma_eq_kernel_sum_one(point);
}

proof fn lemma_padding_low_mod(point: Seq<E>, n: nat, n_rem: nat)
    requires
        n == n_rem + pow2(point.len()),
    ensures
        padding_low_spec(point, n) == padding_low_spec(point, n_rem),
    decreases point.len(),
{
    if point.len() > 0 {
        let p1 = point.drop_last();
        let k = p1.len();
        lemma_pow2_pos(k);
        assert(pow2(point.len()) == 2 * pow2(k));
        // `bit_e(n_rem + 2 * pow2(k), k) == bit_e(n_rem, k)`:
        assert((n_rem + 2 * pow2(k)) / pow2(k) == n_rem / pow2(k) + 2) by (nonlinear_arith)
            requires pow2(k) >= 1;
        assert((n_rem / pow2(k) + 2) % 2 == (n_rem / pow2(k)) % 2);
        // And `n == (n_rem + pow2(k)) + pow2(k)`, apply twice!
        lemma_padding_low_mod(p1, n, n_rem + pow2(k));
        lemma_padding_low_mod(p1, n_rem + pow2(k), n_rem);
    }
}

proof fn lemma_bit_e_u64(n: u64, k: nat)
    requires
        k < 64,
    ensures
        bit_e(n as nat, k) == (E { c0: (n >> (k as u64)) & 1u64, c1: 0u64 }),
    decreases k,
{
    if k == 0 {
        assert(pow2(0) == 1);
        assert(((n >> 0u64) & 1u64) == 0u64 || ((n >> 0u64) & 1u64) == 1u64) by (bit_vector);
        assert(n == add(mul(n >> 1u64, 2u64), (n >> 0u64) & 1u64) && (n >> 1u64) <= 0x7FFF_FFFF_FFFF_FFFFu64)
            by (bit_vector);
        assert((n as nat) / 1nat == (n as nat) && (n as nat) % 2nat == (((n >> 0u64) & 1u64) as nat));
    } else {
        let k1 = (k - 1) as nat;
        let ku = k as u64;
        let k1u = k1 as u64;
        lemma_bit_e_u64(n >> 1u64, k1);
        assert(((n >> 1u64) >> k1u) == (n >> ku)) by (bit_vector)
            requires 1u64 <= ku, ku < 64u64, k1u == sub(ku, 1u64);
        assert(n == add(mul(n >> 1u64, 2u64), n & 1u64) && (n >> 1u64) <= 0x7FFF_FFFF_FFFF_FFFFu64)
            by (bit_vector);
        assert((n & 1u64) == 0u64 || (n & 1u64) == 1u64) by (bit_vector);
        lemma_pow2_pos(k1);
        assert(pow2(k) == 2 * pow2(k1));
        assert((n as nat) / (2 * pow2(k1)) == ((n >> 1u64) as nat) / pow2(k1)) by (nonlinear_arith)
            requires pow2(k1) >= 1, (n as nat) == 2 * ((n >> 1u64) as nat) + ((n & 1u64) as nat),
                ((n & 1u64) as nat) <= 1;
    }
}

/// `pad_n(point)`, the multilinear extension of `[z >= n]`, `n <= 2^len(point)` (lemma `lem:suffix`).
pub fn padding_weight(point: &[E], n: u64) -> (out: E)
    requires
        point.len() < 64,
    ensures
        out == padding_weight_spec(point@, n as nat),
        (n as nat) <= pow2(point@.len()) ==> out == mle_eval_spec(suffix_indicator_seq(point@.len(), n as nat), point@),
{
    let mut pad = E::ONE;
    let mut k: usize = 0;
    while k < point.len()
        invariant
            0 <= k <= point.len() < 64,
            pad == padding_low_spec(point@.subrange(0, k as int), n as nat),
        decreases point.len() - k,
    {
        let r = point[k];
        let b = E::new((n >> (k as u64)) & 1u64, 0);
        let t1 = E::ONE.add_e(b).mul_e(r);
        let t2 = E::ONE.add_e(b).add_e(r).mul_e(pad);
        pad = t1.add_e(t2);
        proof {
            lemma_bit_e_u64(n, k as nat);
            assert(point@.subrange(0, (k + 1) as int).drop_last() =~= point@.subrange(0, k as int));
        }
        k = k + 1;
    }
    let top_b = E::new((n >> (point.len() as u64)) & 1u64, 0);
    let out = E::ONE.add_e(top_b).mul_e(pad);
    proof {
        lemma_bit_e_u64(n, point@.len());
        assert(point@.subrange(0, point.len() as int) =~= point@);
        if (n as nat) <= pow2(point@.len()) {
            lemma_padding_weight_is_mle(point@, n as nat);
        }
    }
    out
}

// ============================================================================
// Verified `index_mle`: exact MLE of `[1, g, g^2, ...]`
// ============================================================================

pub open spec fn index_mle_spec(point: Seq<E>) -> E
    decreases point.len(),
{
    if point.len() == 0 {
        e_one()
    } else {
        let k = (point.len() - 1) as nat;
        let g_pow = e_pow_spec(E::GEN, pow2(k));
        let factor = e_add_spec(e_one(), e_mul_spec(point.last(), e_add_spec(e_one(), g_pow)));
        e_mul_spec(index_mle_spec(point.drop_last()), factor)
    }
}

pub open spec fn gen_powers_seq(len: nat) -> Seq<E> {
    Seq::new(pow2(len), |z: int| e_pow_spec(E::GEN, z as nat))
}

/// Proof that `index_mle_spec(point)` equals the exact multilinear extension of `[1, g, g^2, ...]`.
pub proof fn lemma_index_mle_is_mle(point: Seq<E>)
    ensures
        index_mle_spec(point) == mle_eval_spec(gen_powers_seq(point.len()), point),
    decreases point.len(),
{
    let k = point.len();
    lemma_pow2_pos(k);
    if k == 0 {
        let gp = gen_powers_seq(0);
        let eq0 = eq_kernel_spec(point);
        assert(gp.len() == 1 && eq0.len() == 1);
        assert(gp.drop_last() =~= Seq::<E>::empty());
        assert(eq0.drop_last() =~= Seq::<E>::empty());
        assert(dot_spec(Seq::<E>::empty(), Seq::<E>::empty()) == e_zero());
        assert(e_pow_spec(E::GEN, 0) == e_one());
        assert(gp[0] == e_one() && eq0[0] == e_one());
        lemma_e_mul_one(e_one());
        lemma_e_add_zero(e_one());
    } else {
        let p1 = point.drop_last();
        let r = point.last();
        let k1 = p1.len();
        let half = pow2(k1);
        assert(pow2(k) == 2 * half);
        lemma_index_mle_is_mle(p1);
        let gp = gen_powers_seq(k);
        let gp1 = gen_powers_seq(k1);
        let g_half = e_pow_spec(E::GEN, half);
        let one_plus_r = e_add_spec(e_one(), r);
        lemma_mle_split_last(gp, point);
        let gp_lo = gp.subrange(0, half as int);
        let gp_hi = gp.subrange(half as int, (2 * half) as int);
        assert(gp_lo =~= gp1);
        // `gp_hi[z] == gp1[z] * g_half`, so `mle(gp_hi, p1) == mle(gp1, p1) * g_half`:
        let eq_prev = eq_kernel_spec(p1);
        lemma_dot_eq_sum(gp_hi, eq_prev);
        lemma_dot_eq_sum(gp1, eq_prev);
        let raw = Seq::new(half, |z: int| e_mul_spec(gp1[z], eq_prev[z]));
        let hi_prods = Seq::new(half, |z: int| e_mul_spec(gp_hi[z], eq_prev[z]));
        let scaled = Seq::new(half, |z: int| e_mul_spec(raw[z], g_half));
        assert forall|z: int| 0 <= z < half as int implies hi_prods[z] == scaled[z] by {
            lemma_e_pow_add(E::GEN, z as nat, half);
            lemma_e_mul_assoc(gp1[z], g_half, eq_prev[z]);
            lemma_e_mul_comm(g_half, eq_prev[z]);
            lemma_e_mul_assoc(gp1[z], eq_prev[z], g_half);
        };
        assert(hi_prods =~= scaled);
        lemma_e_sum_scale_right(raw, g_half);
        let prev_val = index_mle_spec(p1);
        assert(mle_eval_spec(gp_hi, p1) == e_mul_spec(prev_val, g_half));
        lemma_e_mul_assoc(prev_val, g_half, r);
        lemma_e_mul_distrib_right(prev_val, one_plus_r, e_mul_spec(g_half, r));
        lemma_e_mul_distrib_right(r, e_one(), g_half);
        lemma_e_mul_one(r);
        lemma_e_mul_comm(g_half, r);
        lemma_e_add_assoc(e_one(), r, e_mul_spec(r, g_half));
    }
}

/// MLE of `[1, g, g^2, ...]` at an LSB-first point.
pub fn index_mle(point: &[E]) -> (out: E)
    ensures
        out == index_mle_spec(point@),
        out == mle_eval_spec(gen_powers_seq(point@.len()), point@),
{
    let mut result = E::ONE;
    let mut generator_power = E::GEN;
    let mut i: usize = 0;
    proof {
        assert(pow2(0) == 1);
        assert(e_pow_spec(E::GEN, 0) == e_one());
        lemma_e_mul_one(E::GEN);
        assert(e_pow_spec(E::GEN, 1) == E::GEN);
    }
    while i < point.len()
        invariant
            0 <= i <= point.len(),
            result == index_mle_spec(point@.subrange(0, i as int)),
            generator_power == e_pow_spec(E::GEN, pow2(i as nat)),
        decreases point.len() - i,
    {
        let challenge = point[i];
        let factor = E::ONE.add_e(challenge.mul_e(E::ONE.add_e(generator_power)));
        result = result.mul_e(factor);
        generator_power = generator_power.square();
        proof {
            assert(point@.subrange(0, (i + 1) as int).drop_last() =~= point@.subrange(0, i as int));
            let p = pow2(i as nat);
            lemma_e_pow_add(E::GEN, p, p);
            assert(pow2((i + 1) as nat) == p + p);
        }
        i = i + 1;
    }
    proof {
        assert(point@.subrange(0, point.len() as int) =~= point@);
        lemma_index_mle_is_mle(point@);
    }
    result
}

// ============================================================================
// Verified `poly_eval`: Horner == exact power sum `sum_i c_i * x^i`
// ============================================================================

pub open spec fn poly_eval_spec(coefficients: Seq<E>, point: E) -> E
    decreases coefficients.len(),
{
    if coefficients.len() == 0 {
        e_zero()
    } else {
        e_add_spec(
            e_mul_spec(poly_eval_spec(coefficients.subrange(1, coefficients.len() as int), point), point),
            coefficients[0],
        )
    }
}

pub open spec fn poly_power_sum_spec(coefficients: Seq<E>, point: E) -> E {
    e_sum_spec(Seq::new(coefficients.len(), |i: int| e_mul_spec(coefficients[i], e_pow_spec(point, i as nat))))
}

/// Proof that Horner evaluation `poly_eval_spec(c, x)` equals the exact power sum `sum_i c_i * x^i`.
pub proof fn lemma_poly_eval_eq_power_sum(coefficients: Seq<E>, point: E)
    ensures
        poly_eval_spec(coefficients, point) == poly_power_sum_spec(coefficients, point),
    decreases coefficients.len(),
{
    if coefficients.len() == 0 {
        assert(Seq::new(0, |i: int| e_mul_spec(coefficients[i], e_pow_spec(point, i as nat))).len() == 0);
    } else {
        let tail = coefficients.subrange(1, coefficients.len() as int);
        lemma_poly_eval_eq_power_sum(tail, point);
        let tail_terms = Seq::new(tail.len(), |i: int| e_mul_spec(tail[i], e_pow_spec(point, i as nat)));
        let shifted = Seq::new(tail.len(), |i: int| e_mul_spec(tail_terms[i], point));
        lemma_e_sum_scale_right(tail_terms, point);
        let full_terms = Seq::new(coefficients.len(), |i: int| e_mul_spec(coefficients[i], e_pow_spec(point, i as nat)));
        assert forall|i: int| 0 <= i < tail.len() implies full_terms[i + 1] == shifted[i] by {
            assert(e_pow_spec(point, (i + 1) as nat) == e_mul_spec(e_pow_spec(point, i as nat), point));
            lemma_e_mul_assoc(tail[i], e_pow_spec(point, i as nat), point);
        };
        assert(full_terms =~= seq![full_terms[0]] + shifted);
        lemma_e_sum_concat(seq![full_terms[0]], shifted);
        assert(seq![full_terms[0]].drop_last() =~= Seq::<E>::empty());
        assert(e_sum_spec(Seq::<E>::empty()) == e_zero());
        assert(seq![full_terms[0]].last() == full_terms[0]);
        lemma_e_add_zero(full_terms[0]);
        assert(e_sum_spec(seq![full_terms[0]]) == full_terms[0]);
        assert(e_pow_spec(point, 0) == e_one());
        lemma_e_mul_one(coefficients[0]);
        assert(full_terms[0] == coefficients[0]);
        lemma_e_add_comm(coefficients[0], e_sum_spec(shifted));
    }
}

/// A polynomial at `point`, by Horner over its coefficients, constant first.
pub fn poly_eval(coefficients: &[E], point: E) -> (out: E)
    ensures
        out == poly_eval_spec(coefficients@, point),
        out == poly_power_sum_spec(coefficients@, point),
{
    let mut acc = E::ZERO;
    let mut idx = coefficients.len();
    proof {
        assert(coefficients@.subrange(idx as int, coefficients.len() as int) =~= Seq::<E>::empty());
    }
    while idx > 0
        invariant
            0 <= idx <= coefficients.len(),
            acc == poly_eval_spec(coefficients@.subrange(idx as int, coefficients.len() as int), point),
        decreases idx,
    {
        idx = idx - 1;
        acc = acc.mul_e(point).add_e(coefficients[idx]);
        proof {
            let sub = coefficients@.subrange(idx as int, coefficients.len() as int);
            assert(sub.subrange(1, sub.len() as int) =~=
                coefficients@.subrange((idx + 1) as int, coefficients.len() as int));
        }
    }
    proof {
        assert(coefficients@.subrange(0, coefficients.len() as int) =~= coefficients@);
        lemma_poly_eval_eq_power_sum(coefficients@, point);
    }
    acc
}

// ============================================================================
// Verified `Placement` & `stack_offsets`
// ============================================================================

pub fn selector_point(selector: u64, length: usize) -> (out: Vec<E>)
    requires
        length < 64,
    ensures
        out@ == bits_e_spec(selector as nat, length as nat),
{
    let mut out: Vec<E> = Vec::new();
    let mut bit: usize = 0;
    while bit < length
        invariant
            0 <= bit <= length < 64,
            out.len() == bit,
            forall|k: int| 0 <= k < bit ==> out@[k] == bit_e(selector as nat, k as nat),
        decreases length - bit,
    {
        let v = E::new((selector >> (bit as u64)) & 1u64, 0);
        proof {
            lemma_bit_e_u64(selector, bit as nat);
        }
        out.push(v);
        bit = bit + 1;
    }
    proof {
        assert(out@ =~= bits_e_spec(selector as nat, length as nat));
    }
    out
}

/// Where something sits in the stacked cube: a claim's point fills the low `variables`
/// coordinates, the bits of `index` fixing the rest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Placement {
    pub variables: usize,
    pub index: u64,
}

impl Placement {
    pub fn stack_point(&self, point: &[E], stack_log: usize) -> (out: Vec<E>)
        requires
            self.variables < 64,
            self.variables <= stack_log,
            stack_log - self.variables < 64,
            point.len() == self.variables,
        ensures
            out@ == point@ + bits_e_spec((self.index >> (self.variables as u64)) as nat, (stack_log - self.variables) as nat),
    {
        let above = selector_point(self.index >> (self.variables as u64), stack_log - self.variables);
        let mut out: Vec<E> = Vec::new();
        let mut i: usize = 0;
        while i < point.len()
            invariant
                0 <= i <= point.len(),
                out@ == point@.subrange(0, i as int),
            decreases point.len() - i,
        {
            out.push(point[i]);
            i = i + 1;
        }
        let mut j: usize = 0;
        while j < above.len()
            invariant
                0 <= j <= above.len(),
                out@ == point@ + above@.subrange(0, j as int),
            decreases above.len() - j,
        {
            out.push(above[j]);
            j = j + 1;
        }
        proof {
            assert(above@.subrange(0, above.len() as int) =~= above@);
            assert(out@ =~= point@ + above@);
        }
        out
    }

    /// `eq` weight of the coordinates above the window.
    pub fn eq_above(&self, point: &[E]) -> (out: E)
        requires
            self.variables < 64,
            self.variables <= point.len(),
            point.len() - self.variables < 64,
        ensures
            out == eq_eval_spec(
                bits_e_spec((self.index >> (self.variables as u64)) as nat, (point.len() - self.variables) as nat),
                point@.subrange(self.variables as int, point.len() as int),
            ),
    {
        let bits = selector_point(self.index >> (self.variables as u64), point.len() - self.variables);
        let mut tail: Vec<E> = Vec::new();
        let mut i: usize = self.variables;
        while i < point.len()
            invariant
                self.variables <= i <= point.len(),
                tail@ == point@.subrange(self.variables as int, i as int),
            decreases point.len() - i,
        {
            tail.push(point[i]);
            i = i + 1;
        }
        eq_eval(bits.as_slice(), tail.as_slice())
    }
}

pub open spec fn sum_block_sizes(sizes: Seq<usize>, order: Seq<usize>, count: nat) -> nat
    decreases count,
{
    if count == 0 {
        0
    } else {
        sum_block_sizes(sizes, order, (count - 1) as nat) + pow2(sizes[order[(count - 1) as int] as int] as nat)
    }
}

/// Blocks of `2^size` laid end to end, largest first, ties by index:
/// proves every block is power-of-two aligned, pairwise disjoint, and fits within `2^stack_log`.
pub fn stack_offsets(sizes: &[usize]) -> (out: (Vec<u64>, usize))
    requires
        sizes.len() <= 1024,
        forall|i: int| 0 <= i < sizes.len() ==> sizes@[i] <= 50,
    ensures
        out.0.len() == sizes.len(),
        out.1 <= 60,
        (sizes.len() <= 256 && forall|i: int| 0 <= i < sizes.len() ==> sizes@[i] <= 36) ==> out.1 <= 44,
        forall|i: int| 0 <= i < sizes.len() ==>
            sizes@[i] <= out.1 &&
            (out.0@[i] as nat) % pow2(sizes@[i] as nat) == 0 &&
            (out.0@[i] as nat) + pow2(sizes@[i] as nat) <= pow2(out.1 as nat),
        forall|i: int, j: int| 0 <= i < sizes.len() && 0 <= j < sizes.len() && i != j ==>
            ((out.0@[i] as nat) + pow2(sizes@[i] as nat) <= (out.0@[j] as nat) ||
             (out.0@[j] as nat) + pow2(sizes@[j] as nat) <= (out.0@[i] as nat)),
{
    let (offsets, stack_log, _total) = stack_offsets_with_total(sizes);
    (offsets, stack_log)
}

#[verifier::opaque]
pub open spec fn is_sorted_stack_order(sizes: Seq<usize>, order: Seq<usize>) -> bool {
    order.len() == sizes.len() &&
    (forall|p: int| 0 <= p < sizes.len() ==> (order[p] as int) < sizes.len()) &&
    (forall|p: int, q: int| 0 <= p < q < sizes.len() ==> order[p] != order[q]) &&
    (forall|p: int, q: int| 0 <= p < q < sizes.len() ==>
        sizes[order[p] as int] > sizes[order[q] as int] ||
        (sizes[order[p] as int] == sizes[order[q] as int] && order[p] < order[q]))
}

fn sort_stack_order(sizes: &[usize]) -> (order: Vec<usize>)
    requires
        sizes.len() <= 1024,
    ensures
        is_sorted_stack_order(sizes@, order@),
{
    let n = sizes.len();
    let mut order: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n,
            order.len() == k,
            forall|i: int| 0 <= i < k ==> order@[i] == i as usize,
        decreases n - k,
    {
        order.push(k);
        k = k + 1;
    }
    let mut i: usize = 1;
    while i < n
        invariant
            n == sizes.len(),
            n <= 1024,
            order.len() == n,
            n == 0 ==> i == 1,
            n > 0 ==> 1 <= i <= n,
            forall|p: int| 0 <= p < n ==> (order@[p] as int) < n,
            forall|p: int, q: int| 0 <= p < q < n ==> order@[p] != order@[q],
            forall|p: int, q: int| 0 <= p < q < i ==>
                sizes@[order@[p] as int] > sizes@[order@[q] as int] ||
                (sizes@[order@[p] as int] == sizes@[order@[q] as int] && order@[p] < order@[q]),
        decreases if i < n { n - i } else { 0 },
    {
        let key = order[i];
        let mut j: usize = i;
        while j > 0 && (sizes[order[j - 1]] < sizes[key] || (sizes[order[j - 1]] == sizes[key] && order[j - 1] > key))
            invariant
                0 <= j <= i < n,
                n == sizes.len(),
                order.len() == n,
                order@[j as int] == key,
                forall|p: int| 0 <= p < n ==> (order@[p] as int) < n,
                forall|p: int, q: int| 0 <= p < q < n ==> order@[p] != order@[q],
                forall|p: int, q: int| 0 <= p < q <= i && p != j && q != j ==>
                    sizes@[order@[p] as int] > sizes@[order@[q] as int] ||
                    (sizes@[order@[p] as int] == sizes@[order@[q] as int] && order@[p] < order@[q]),
                forall|q: int| j < q <= i ==>
                    sizes@[key as int] > sizes@[order@[q] as int] ||
                    (sizes@[key as int] == sizes@[order@[q] as int] && key < order@[q]),
            decreases j,
        {
            let prev = order[j - 1];
            order.set(j, prev);
            order.set(j - 1, key);
            j = j - 1;
        }
        i = i + 1;
    }
    proof {
        reveal(is_sorted_stack_order);
    }
    order
}

#[verifier::opaque]
pub open spec fn is_canonical_stack_offsets(
    sizes: Seq<usize>,
    offsets: Seq<u64>,
    total: u64,
    order: Seq<usize>,
) -> bool {
    order.len() == sizes.len() &&
    (forall|p: int| 0 <= p < sizes.len() ==> (order[p] as int) < sizes.len()) &&
    (forall|p: int, q: int| 0 <= p < q < sizes.len() ==> order[p] != order[q]) &&
    (forall|p: int, q: int| 0 <= p < q < sizes.len() ==>
        sizes[order[p] as int] > sizes[order[q] as int] ||
        (sizes[order[p] as int] == sizes[order[q] as int] && order[p] < order[q])) &&
    (total as nat) == sum_block_sizes(sizes, order, sizes.len()) &&
    (forall|p: int| 0 <= p < sizes.len() ==>
        (offsets[order[p] as int] as nat) == sum_block_sizes(sizes, order, p as nat))
}

proof fn lemma_mk_canonical_stack_offsets(
    sizes: Seq<usize>,
    offsets: Seq<u64>,
    total: u64,
    order: Seq<usize>,
)
    requires
        is_sorted_stack_order(sizes, order),
        (total as nat) == sum_block_sizes(sizes, order, sizes.len()),
        forall|p: int| 0 <= p < sizes.len() ==>
            (offsets[order[p] as int] as nat) == sum_block_sizes(sizes, order, p as nat),
    ensures
        is_canonical_stack_offsets(sizes, offsets, total, order),
{
    reveal(is_sorted_stack_order);
    reveal(is_canonical_stack_offsets);
}

#[verifier::opaque]
pub open spec fn blocks_placed_in_order(
    sizes: Seq<usize>,
    order: Seq<usize>,
    offsets: Seq<u64>,
    total: u64,
) -> bool {
    (forall|p: int| 0 <= p < sizes.len() ==>
        (offsets[order[p] as int] as nat) == sum_block_sizes(sizes, order, p as nat) &&
        (offsets[order[p] as int] as nat) % pow2(sizes[order[p] as int] as nat) == 0 &&
        (offsets[order[p] as int] as nat) + pow2(sizes[order[p] as int] as nat) <= (total as nat)) &&
    (forall|p: int, q: int| 0 <= p < q < sizes.len() ==>
        (offsets[order[p] as int] as nat) + pow2(sizes[order[p] as int] as nat) <=
            (offsets[order[q] as int] as nat))
}

fn place_blocks_in_order(sizes: &[usize], order: &[usize]) -> (out: (Vec<u64>, u64))
    requires
        sizes.len() <= 1024,
        forall|i: int| 0 <= i < sizes.len() ==> sizes@[i] <= 50,
        is_sorted_stack_order(sizes@, order@),
    ensures
        out.0.len() == sizes.len(),
        (out.1 as nat) == sum_block_sizes(sizes@, order@, sizes@.len()),
        (out.1 as nat) <= (sizes.len() as nat) * pow2(50),
        (forall|i: int| 0 <= i < sizes.len() ==> sizes@[i] <= 36) ==> (out.1 as nat) <= (sizes.len() as nat) * pow2(36),
        blocks_placed_in_order(sizes@, order@, out.0@, out.1),
        is_canonical_stack_offsets(sizes@, out.0@, out.1, order@),
{
    let n = sizes.len();
    let mut offsets: Vec<u64> = Vec::new();
    let mut z: usize = 0;
    while z < n
        invariant
            0 <= z <= n,
            offsets.len() == z,
        decreases n - z,
    {
        offsets.push(0u64);
        z = z + 1;
    }
    let mut total: u64 = 0;
    let mut pos: usize = 0;
    proof {
        assert(order.len() == n && (n > 0 ==> (order@[0] as int) < n)) by {
            reveal(is_sorted_stack_order);
        };
        lemma_pow2_u64_shift(50);
        assert((1u64 << 50u64) == 1_125_899_906_842_624u64) by (bit_vector);
        if n > 0 {
            lemma_pow2_pos(sizes@[order@[0] as int] as nat);
        }
    }
    while pos < n
        invariant
            0 <= pos <= n <= 1024,
            n == sizes.len(),
            order.len() == n,
            offsets.len() == n,
            is_sorted_stack_order(sizes@, order@),
            pow2(50) == 1_125_899_906_842_624nat,
            forall|p: int| 0 <= p < n ==> sizes@[p] <= 50,
            pos < n ==> (order@[pos as int] as int) < n,
            (total as nat) == sum_block_sizes(sizes@, order@, pos as nat),
            (total as nat) <= (pos as nat) * pow2(50),
            (forall|i: int| 0 <= i < sizes.len() ==> sizes@[i] <= 36) ==> (total as nat) <= (pos as nat) * pow2(36),
            pos < n ==> (total as nat) % pow2(sizes@[order@[pos as int] as int] as nat) == 0,
            forall|p: int| 0 <= p < pos ==>
                (offsets@[order@[p] as int] as nat) == sum_block_sizes(sizes@, order@, p as nat) &&
                (offsets@[order@[p] as int] as nat) % pow2(sizes@[order@[p] as int] as nat) == 0 &&
                (offsets@[order@[p] as int] as nat) + pow2(sizes@[order@[p] as int] as nat) <= (total as nat),
            forall|p: int, q: int| 0 <= p < q < pos ==>
                (offsets@[order@[p] as int] as nat) + pow2(sizes@[order@[p] as int] as nat) <=
                    (offsets@[order@[q] as int] as nat),
        decreases n - pos,
    {
        let idx = order[pos];
        let sz = sizes[idx];
        let block_len: u64 = 1u64 << (sz as u64);
        proof {
            lemma_pow2_u64_shift(sz as nat);
            lemma_pow2_mono(sz as nat, 50);
            assert((total as nat) + (block_len as nat) <= ((pos + 1) as nat) * pow2(50)) by (nonlinear_arith)
                requires (total as nat) <= (pos as nat) * pow2(50), (block_len as nat) <= pow2(50);
            if (forall|i: int| 0 <= i < sizes.len() ==> sizes@[i] <= 36) {
                lemma_pow2_mono(sz as nat, 36);
                assert((total as nat) + (block_len as nat) <= ((pos + 1) as nat) * pow2(36)) by (nonlinear_arith)
                    requires (total as nat) <= (pos as nat) * pow2(36), (block_len as nat) <= pow2(36);
            }
            assert(((pos + 1) as nat) * pow2(50) < 0x1_0000_0000_0000_0000nat) by (nonlinear_arith)
                requires pos < 1024, pow2(50) == 1_125_899_906_842_624nat;
        }
        let ghost old_offsets = offsets@;
        offsets.set(idx, total);
        let new_total = total + block_len;
        proof {
            assert((new_total as nat) == sum_block_sizes(sizes@, order@, (pos + 1) as nat));
            assert forall|p: int| 0 <= p < pos implies offsets@[order@[p] as int] == old_offsets[order@[p] as int] by {
                reveal(is_sorted_stack_order);
                assert(order@[p] != order@[pos as int]);
            };
            assert forall|p: int| 0 <= p < pos + 1 implies
                (offsets@[order@[p] as int] as nat) == sum_block_sizes(sizes@, order@, p as nat) &&
                (offsets@[order@[p] as int] as nat) % pow2(sizes@[order@[p] as int] as nat) == 0 &&
                (offsets@[order@[p] as int] as nat) + pow2(sizes@[order@[p] as int] as nat) <= (new_total as nat)
            by {
                if p < pos {
                    assert(offsets@[order@[p] as int] == old_offsets[order@[p] as int]);
                } else {
                    assert(p == pos as int);
                    assert(offsets@[idx as int] == total);
                }
            };
            assert forall|p: int, q: int| 0 <= p < q < pos + 1 implies
                (offsets@[order@[p] as int] as nat) + pow2(sizes@[order@[p] as int] as nat) <=
                    (offsets@[order@[q] as int] as nat)
            by {
                if q < pos {
                    assert(offsets@[order@[p] as int] == old_offsets[order@[p] as int]);
                    assert(offsets@[order@[q] as int] == old_offsets[order@[q] as int]);
                } else {
                    assert(q == pos as int);
                    assert(offsets@[order@[p] as int] == old_offsets[order@[p] as int]);
                    assert(offsets@[order@[q] as int] == total);
                }
            };
            if pos + 1 < n {
                assert((order@[(pos + 1) as int] as int) < n && sizes@[order@[(pos + 1) as int] as int] <= sz) by {
                    reveal(is_sorted_stack_order);
                };
                let next_sz = sizes@[order@[(pos + 1) as int] as int] as nat;
                lemma_mul_pow2_divisible(total as nat, sz as nat, next_sz);
            }
        }
        total = new_total;
        pos = pos + 1;
    }
    proof {
        assert(blocks_placed_in_order(sizes@, order@, offsets@, total)) by {
            reveal(blocks_placed_in_order);
        };
        assert(is_canonical_stack_offsets(sizes@, offsets@, total, order@)) by {
            lemma_mk_canonical_stack_offsets(sizes@, offsets@, total, order@);
        };
    }
    (offsets, total)
}

/// Same as `stack_offsets`, also returning the exact placed word count `total <= 2^stack_log`.
pub fn stack_offsets_with_total(sizes: &[usize]) -> (out: (Vec<u64>, usize, u64))
    requires
        sizes.len() <= 1024,
        forall|i: int| 0 <= i < sizes.len() ==> sizes@[i] <= 50,
    ensures
        out.0.len() == sizes.len(),
        out.1 <= 60,
        (sizes.len() <= 256 && forall|i: int| 0 <= i < sizes.len() ==> sizes@[i] <= 36) ==> out.1 <= 44,
        (out.2 as nat) <= pow2(out.1 as nat),
        out.2 <= 1u64 ==> out.1 == 0,
        out.2 > 1u64 ==> (1 <= out.1 <= 64 && pow2((out.1 - 1) as nat) < (out.2 as nat) && (out.2 as nat) <= pow2(out.1 as nat)),
        forall|i: int| 0 <= i < sizes.len() ==>
            sizes@[i] <= out.1 &&
            (out.0@[i] as nat) % pow2(sizes@[i] as nat) == 0 &&
            (out.0@[i] as nat) + pow2(sizes@[i] as nat) <= pow2(out.1 as nat),
        forall|i: int, j: int| 0 <= i < sizes.len() && 0 <= j < sizes.len() && i != j ==>
            ((out.0@[i] as nat) + pow2(sizes@[i] as nat) <= (out.0@[j] as nat) ||
             (out.0@[j] as nat) + pow2(sizes@[j] as nat) <= (out.0@[i] as nat)),
        exists|order: Seq<usize>| is_canonical_stack_offsets(sizes@, out.0@, out.2, order),
{
    let n = sizes.len();
    let order = sort_stack_order(sizes);
    let (offsets, total) = place_blocks_in_order(sizes, order.as_slice());
    let stack_log = log2_ceil(total);
    proof {
        let cap36 = forall|i: int| 0 <= i < sizes.len() ==> sizes@[i] <= 36;
        lemma_stack_log_bounds(total, stack_log, n, cap36);
        lemma_stack_offsets_post(sizes@, order@, offsets@, total, stack_log);
    }
    (offsets, stack_log, total)
}

proof fn lemma_stack_offsets_post(
    sizes: Seq<usize>,
    order: Seq<usize>,
    offsets: Seq<u64>,
    total: u64,
    stack_log: usize,
)
    requires
        offsets.len() == sizes.len(),
        (total as nat) <= pow2(stack_log as nat),
        is_sorted_stack_order(sizes, order),
        blocks_placed_in_order(sizes, order, offsets, total),
    ensures
        forall|a: int| 0 <= a < sizes.len() ==>
            sizes[a] <= stack_log &&
            (offsets[a] as nat) % pow2(sizes[a] as nat) == 0 &&
            (offsets[a] as nat) + pow2(sizes[a] as nat) <= pow2(stack_log as nat),
        forall|a: int, b: int| 0 <= a < sizes.len() && 0 <= b < sizes.len() && a != b ==>
            ((offsets[a] as nat) + pow2(sizes[a] as nat) <= (offsets[b] as nat) ||
             (offsets[b] as nat) + pow2(sizes[b] as nat) <= (offsets[a] as nat)),
{
    reveal(is_sorted_stack_order);
    reveal(blocks_placed_in_order);
    let n = sizes.len();
    assert forall|a: int| 0 <= a < n implies
        sizes[a] <= stack_log &&
        (offsets[a] as nat) % pow2(sizes[a] as nat) == 0 &&
        (offsets[a] as nat) + pow2(sizes[a] as nat) <= pow2(stack_log as nat)
    by {
        lemma_inj_fin_surj(order, n, a);
        let p = choose|p: int| 0 <= p < n && order[p] as int == a;
        assert((offsets[order[p] as int] as nat) % pow2(sizes[order[p] as int] as nat) == 0);
        lemma_pow2_le_exp(sizes[a] as nat, stack_log as nat);
    };
    assert forall|a: int, b: int| 0 <= a < n && 0 <= b < n && a != b implies
        ((offsets[a] as nat) + pow2(sizes[a] as nat) <= (offsets[b] as nat) ||
         (offsets[b] as nat) + pow2(sizes[b] as nat) <= (offsets[a] as nat))
    by {
        lemma_inj_fin_surj(order, n, a);
        lemma_inj_fin_surj(order, n, b);
        let pa = choose|p: int| 0 <= p < n && order[p] as int == a;
        let pb = choose|p: int| 0 <= p < n && order[p] as int == b;
        assert(pa != pb);
    };
}

proof fn lemma_pow2_le_exp(a: nat, b: nat)
    requires
        pow2(a) <= pow2(b),
    ensures
        a <= b,
{
    if a > b {
        lemma_pow2_mono(b + 1, a);
        lemma_pow2_pos(b);
        assert(pow2(b + 1) == 2 * pow2(b));
        assert(false);
    }
}

proof fn lemma_stack_log_bounds(total: u64, stack_log: usize, n: usize, cap36: bool)
    requires
        n <= 1024,
        (total as nat) <= (n as nat) * pow2(50),
        cap36 ==> (total as nat) <= (n as nat) * pow2(36),
        total <= 1u64 ==> stack_log == 0,
        total > 1u64 ==> (1 <= stack_log <= 64 && pow2((stack_log - 1) as nat) < (total as nat) && (total as nat) <= pow2(stack_log as nat)),
    ensures
        (total as nat) <= pow2(stack_log as nat),
        stack_log <= 60,
        (n <= 256 && cap36) ==> stack_log <= 44,
{
    if total <= 1 {
        assert(pow2(0) == 1);
    }
    lemma_pow2_add_ml(10, 50);
    lemma_pow2_u64_shift(10);
    assert((1u64 << 10u64) == 1024u64) by (bit_vector);
    assert((total as nat) <= pow2(60)) by (nonlinear_arith)
        requires (total as nat) <= (n as nat) * pow2(50), n <= 1024, pow2(60) == 1024 * pow2(50);
    if stack_log > 60 {
        lemma_pow2_mono(60, (stack_log - 1) as nat);
        assert(false);
    }
    if n <= 256 && cap36 {
        lemma_pow2_add_ml(8, 36);
        lemma_pow2_u64_shift(8);
        assert((1u64 << 8u64) == 256u64) by (bit_vector);
        assert((total as nat) <= pow2(44)) by (nonlinear_arith)
            requires (total as nat) <= (n as nat) * pow2(36), n <= 256, pow2(44) == 256 * pow2(36);
        if stack_log > 44 {
            lemma_pow2_mono(44, (stack_log - 1) as nat);
            assert(false);
        }
    }
}

/// Divisibility step for descending power-of-two block packing.
proof fn lemma_mul_pow2_divisible(total: nat, sz: nat, next_sz: nat)
    requires
        next_sz <= sz,
        total % pow2(sz) == 0,
    ensures
        (total + pow2(sz)) % pow2(next_sz) == 0,
{
    lemma_pow2_add_ml(next_sz, (sz - next_sz) as nat);
    lemma_pow2_pos(sz);
    lemma_pow2_pos(next_sz);
    lemma_pow2_pos((sz - next_sz) as nat);
    let factor = pow2((sz - next_sz) as nat);
    let d_big = pow2(sz);
    let d_small = pow2(next_sz);
    assert(d_big == d_small * factor);
    let q = total / d_big;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(total as int, d_big as int);
    assert(total == q * d_big) by (nonlinear_arith)
        requires total == d_big * q + total % d_big, total % d_big == 0;
    assert(total + d_big == ((q + 1) * factor) * d_small) by (nonlinear_arith)
        requires total == q * d_big, d_big == d_small * factor;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(((q + 1) * factor) as int, d_small as int);
}

/// Pigeonhole surjectivity: any injective map `f: 0..n -> 0..n` hits every `y in 0..n`.
proof fn lemma_inj_fin_surj(f: Seq<usize>, n: nat, y: int)
    requires
        f.len() == n,
        0 <= y < n,
        forall|i: int| 0 <= i < n ==> (f[i] as int) < n,
        forall|i: int, j: int| 0 <= i < j < n ==> f[i] != f[j],
    ensures
        exists|x: int| 0 <= x < n && f[x] as int == y,
    decreases n,
{
    if n > 0 {
        let n1 = (n - 1) as nat;
        if exists|k: int| 0 <= k < n && f[k] as int == n1 as int {
            let k = choose|k: int| 0 <= k < n && f[k] as int == n1 as int;
            if y == n1 as int {
                assert(0 <= k < n && f[k] as int == y);
            } else {
                let g = Seq::new(n1, |i: int| if i == k { f[n1 as int] } else { f[i] });
                assert forall|i: int| 0 <= i < n1 implies (g[i] as int) < n1 by {
                    if i == k {
                        assert(k < n1 as int);
                        assert(f[n1 as int] != f[k]);
                    } else {
                        assert(i != k);
                        assert(f[i] != f[k]);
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
                lemma_inj_fin_surj(g, n1, y);
                let x = choose|x: int| 0 <= x < n1 && g[x] as int == y;
                if x == k {
                    assert(0 <= (n1 as int) && (n1 as int) < n && f[n1 as int] as int == y);
                } else {
                    assert(0 <= x < n && f[x] as int == y);
                }
            }
        } else {
            let g = f.subrange(0, n1 as int);
            assert forall|i: int| 0 <= i < n1 implies (g[i] as int) < n1 by {
                assert(f[i] as int != n1 as int);
            };
            assert(f[n1 as int] as int != n1 as int);
            let target = f[n1 as int] as int;
            lemma_inj_fin_surj(g, n1, target);
            let x = choose|x: int| 0 <= x < n1 && g[x] as int == target;
            assert(f[x] == f[n1 as int]);
        }
    }
}

} // verus!
