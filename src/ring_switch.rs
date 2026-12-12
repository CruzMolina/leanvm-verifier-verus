//! Verified ring switching: universal algebraic equivalence of `ring_target`,
//! `ring_coefficients`, and `ring_weight` over `GF(2^128)`.
//!
//! Replaces the upstream 1-sample PRNG test with a universal formal proof for ALL
//! inputs `(s, f, g, r, r_prime)` over `E = GF(2^128)`, using Fermat's Little Theorem
//! `E::GEN^(2^64) == E::GEN` proved in `crate::field`.

use vstd::prelude::*;
use crate::field::{
    E, e_add_spec, e_frob_spec, e_mul_spec, e_one, e_pow_spec, e_zero,
    lemma_e_add_assoc, lemma_e_add_comm, lemma_e_add_zero, lemma_e_gen_frob_64,
    lemma_e_mul_assoc, lemma_e_mul_comm, lemma_e_mul_distrib_left, lemma_e_mul_distrib_right,
    lemma_e_mul_one, lemma_e_mul_zero, lemma_e_square_add,
};
use crate::multilinear::{
    e_sum_spec, eq_eval_spec, is_bool_seq, lemma_e_sum_add_pointwise, lemma_e_sum_concat,
    lemma_e_sum_scale_right, lemma_poly_eval_eq_power_sum, poly_eval, poly_eval_spec,
    poly_power_sum_spec,
};
use crate::protocol_spec::{
    spec_ring_coefficients, spec_ring_psi, spec_ring_psi_prefix, spec_ring_switch,
    spec_ring_target, spec_ring_target_loop, spec_ring_weight, spec_ring_weight_term,
};

verus! {

/// Phi's challenges come in two rows of this many: `f_p` then `g_b`.
pub const RING_MAP_WIDTH: usize = 8;
pub const K_BITS: usize = 64;

// ============================================================================
// Frobenius endomorphism algebra on `E = GF(2^128)`
// ============================================================================

pub proof fn lemma_e_frob_zero(k: nat)
    ensures
        e_frob_spec(e_zero(), k) == e_zero(),
    decreases k,
{
    if k > 0 {
        lemma_e_frob_zero((k - 1) as nat);
        lemma_e_mul_zero(e_zero());
    }
}

pub proof fn lemma_e_frob_one(k: nat)
    ensures
        e_frob_spec(e_one(), k) == e_one(),
    decreases k,
{
    if k > 0 {
        lemma_e_frob_one((k - 1) as nat);
        lemma_e_mul_one(e_one());
    }
}

pub proof fn lemma_e_frob_add(a: E, b: E, k: nat)
    ensures
        e_frob_spec(e_add_spec(a, b), k) == e_add_spec(e_frob_spec(a, k), e_frob_spec(b, k)),
    decreases k,
{
    if k > 0 {
        let k1 = (k - 1) as nat;
        lemma_e_frob_add(a, b, k1);
        lemma_e_square_add(e_frob_spec(a, k1), e_frob_spec(b, k1));
    }
}

pub proof fn lemma_e_frob_mul(a: E, b: E, k: nat)
    ensures
        e_frob_spec(e_mul_spec(a, b), k) == e_mul_spec(e_frob_spec(a, k), e_frob_spec(b, k)),
    decreases k,
{
    if k > 0 {
        let k1 = (k - 1) as nat;
        lemma_e_frob_mul(a, b, k1);
        let ak = e_frob_spec(a, k1);
        let bk = e_frob_spec(b, k1);
        // `(ak * bk) * (ak * bk) == (ak * ak) * (bk * bk)`:
        lemma_e_mul_assoc(ak, bk, e_mul_spec(ak, bk));
        lemma_e_mul_assoc(bk, ak, bk);
        lemma_e_mul_comm(bk, ak);
        lemma_e_mul_assoc(ak, bk, bk);
        lemma_e_mul_assoc(ak, ak, e_mul_spec(bk, bk));
    }
}

pub proof fn lemma_e_frob_compose(v: E, a: nat, b: nat)
    ensures
        e_frob_spec(e_frob_spec(v, a), b) == e_frob_spec(v, a + b),
    decreases b,
{
    if b > 0 {
        let b1 = (b - 1) as nat;
        lemma_e_frob_compose(v, a, b1);
        assert((a + b) - 1 == a + b1);
    }
}

pub proof fn lemma_e_frob_pow(v: E, e: nat, k: nat)
    ensures
        e_frob_spec(e_pow_spec(v, e), k) == e_pow_spec(e_frob_spec(v, k), e),
    decreases e,
{
    if e == 0 {
        lemma_e_frob_one(k);
    } else {
        let e1 = (e - 1) as nat;
        lemma_e_frob_pow(v, e1, k);
        lemma_e_frob_mul(e_pow_spec(v, e1), v, k);
    }
}

pub proof fn lemma_e_frob_sum(xs: Seq<E>, k: nat)
    ensures
        e_frob_spec(e_sum_spec(xs), k) == e_sum_spec(Seq::new(xs.len(), |i: int| e_frob_spec(xs[i], k))),
    decreases xs.len(),
{
    let mapped = Seq::new(xs.len(), |i: int| e_frob_spec(xs[i], k));
    if xs.len() == 0 {
        lemma_e_frob_zero(k);
    } else {
        let x1 = xs.drop_last();
        lemma_e_frob_sum(x1, k);
        assert(mapped.drop_last() =~= Seq::new(x1.len(), |i: int| e_frob_spec(x1[i], k)));
        lemma_e_frob_add(e_sum_spec(x1), xs.last(), k);
    }
}

pub proof fn lemma_e_frob_poly_eval(coeffs: Seq<E>, x: E, k: nat)
    ensures
        e_frob_spec(poly_eval_spec(coeffs, x), k) ==
            poly_eval_spec(Seq::new(coeffs.len(), |i: int| e_frob_spec(coeffs[i], k)), e_frob_spec(x, k)),
{
    lemma_poly_eval_eq_power_sum(coeffs, x);
    let mapped = Seq::new(coeffs.len(), |i: int| e_frob_spec(coeffs[i], k));
    lemma_poly_eval_eq_power_sum(mapped, e_frob_spec(x, k));
    let lhs_terms = Seq::new(coeffs.len(), |i: int| e_mul_spec(coeffs[i], e_pow_spec(x, i as nat)));
    lemma_e_frob_sum(lhs_terms, k);
    let lhs_frob = Seq::new(coeffs.len(), |i: int| e_frob_spec(lhs_terms[i], k));
    let rhs_terms = Seq::new(coeffs.len(), |i: int| e_mul_spec(mapped[i], e_pow_spec(e_frob_spec(x, k), i as nat)));
    assert forall|i: int| 0 <= i < coeffs.len() implies lhs_frob[i] == rhs_terms[i] by {
        lemma_e_frob_mul(coeffs[i], e_pow_spec(x, i as nat), k);
        lemma_e_frob_pow(x, i as nat, k);
    };
    assert(lhs_frob =~= rhs_terms);
}

pub proof fn lemma_e_sum_scale_left(s: E, xs: Seq<E>)
    ensures
        e_sum_spec(Seq::new(xs.len(), |i: int| e_mul_spec(s, xs[i]))) == e_mul_spec(s, e_sum_spec(xs)),
{
    let lhs = Seq::new(xs.len(), |i: int| e_mul_spec(s, xs[i]));
    let rhs = Seq::new(xs.len(), |i: int| e_mul_spec(xs[i], s));
    assert forall|i: int| 0 <= i < xs.len() implies lhs[i] == rhs[i] by {
        lemma_e_mul_comm(s, xs[i]);
    };
    assert(lhs =~= rhs);
    lemma_e_sum_scale_right(xs, s);
    lemma_e_mul_comm(e_sum_spec(xs), s);
}

/// Swap summation order for an `m x n` grid of `E` values.
pub proof fn lemma_e_sum_swap(m: nat, n: nat, grid: spec_fn(int, int) -> E)
    ensures
        e_sum_spec(Seq::new(m, |i: int| e_sum_spec(Seq::new(n, |j: int| grid(i, j))))) ==
            e_sum_spec(Seq::new(n, |j: int| e_sum_spec(Seq::new(m, |i: int| grid(i, j))))),
    decreases m,
{
    if m == 0 {
        let zeros = Seq::new(n, |j: int| e_sum_spec(Seq::new(0, |i: int| grid(i, j))));
        lemma_e_sum_zeros(zeros);
    } else {
        let m1 = (m - 1) as nat;
        lemma_e_sum_swap(m1, n, grid);
        let rows = Seq::new(m, |i: int| e_sum_spec(Seq::new(n, |j: int| grid(i, j))));
        assert(rows.drop_last() =~= Seq::new(m1, |i: int| e_sum_spec(Seq::new(n, |j: int| grid(i, j)))));
        let col_prev = Seq::new(n, |j: int| e_sum_spec(Seq::new(m1, |i: int| grid(i, j))));
        let last_row = Seq::new(n, |j: int| grid(m1 as int, j));
        let col_cur = Seq::new(n, |j: int| e_sum_spec(Seq::new(m, |i: int| grid(i, j))));
        lemma_e_sum_add_pointwise(col_prev, last_row);
        assert forall|j: int| 0 <= j < n implies col_cur[j] == e_add_spec(col_prev[j], last_row[j]) by {
            let cj = Seq::new(m, |i: int| grid(i, j));
            assert(cj.drop_last() =~= Seq::new(m1, |i: int| grid(i, j)));
            assert(cj.last() == grid(m1 as int, j));
        };
        assert(col_cur =~= Seq::new(n, |j: int| e_add_spec(col_prev[j], last_row[j])));
    }
}

proof fn lemma_e_sum_zeros(xs: Seq<E>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> xs[i] == e_zero(),
    ensures
        e_sum_spec(xs) == e_zero(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_e_sum_zeros(xs.drop_last());
        lemma_e_add_zero(e_zero());
    }
}

// ============================================================================
// Ring-switching specifications & universal equivalence proofs
// ============================================================================

pub open spec fn ring_psi_spec(value: E, g: Seq<E>) -> E {
    e_sum_spec(Seq::new(g.len(), |b: int| e_mul_spec(g[b], e_frob_spec(value, b as nat))))
}

pub open spec fn phi_spec(value: E, f: Seq<E>, g: Seq<E>) -> E {
    e_sum_spec(Seq::new(f.len(), |p: int| e_mul_spec(f[p], e_frob_spec(ring_psi_spec(value, g), (8 * p) as nat))))
}

pub open spec fn ring_coefficients_spec(f: Seq<E>, g: Seq<E>) -> Seq<E> {
    Seq::new(64, |k: int| e_mul_spec(f[k / 8], e_frob_spec(g[k % 8], (8 * (k / 8)) as nat)))
}

pub open spec fn expanded_phi_spec(value: E, coeffs: Seq<E>) -> E {
    e_sum_spec(Seq::new(coeffs.len(), |k: int| e_mul_spec(coeffs[k], e_frob_spec(value, k as nat))))
}

pub open spec fn ring_weight_spec(r: Seq<E>, r_prime: Seq<E>, coeffs: Seq<E>) -> E {
    e_sum_spec(Seq::new(coeffs.len(), |k: int|
        e_mul_spec(coeffs[k], eq_eval_spec(Seq::new(r.len(), |n: int| e_frob_spec(r[n], k as nat)), r_prime))
    ))
}

proof fn lemma_ring_psi_prefix_eq_sum(value: E, g: Seq<E>, k: nat)
    requires
        k <= g.len(),
    ensures
        spec_ring_psi_prefix(value, g, k, e_frob_spec(value, k)) ==
            e_sum_spec(Seq::new((g.len() - k) as nat, |b: int|
                e_mul_spec(g[k as int + b], e_frob_spec(value, (k + b) as nat))
            )),
    decreases g.len() - k,
{
    let n = (g.len() - k) as nat;
    let terms = Seq::new(n, |b: int| e_mul_spec(g[k as int + b], e_frob_spec(value, (k + b) as nat)));
    if k < g.len() {
        lemma_ring_psi_prefix_eq_sum(value, g, k + 1);
        let tail = Seq::new((n - 1) as nat, |b: int| e_mul_spec(g[(k + 1) as int + b], e_frob_spec(value, (k + 1 + b) as nat)));
        assert(terms =~= seq![terms[0]] + tail);
        lemma_e_sum_concat(seq![terms[0]], tail);
        assert(seq![terms[0]].drop_last() =~= Seq::<E>::empty());
        assert(e_sum_spec(Seq::<E>::empty()) == e_zero());
        assert(seq![terms[0]].last() == terms[0]);
        lemma_e_add_zero(terms[0]);
        assert(e_sum_spec(seq![terms[0]]) == terms[0]);
        assert(e_mul_spec(e_frob_spec(value, k), e_frob_spec(value, k)) == e_frob_spec(value, k + 1));
    }
}

pub proof fn lemma_ring_psi_eq_spec(value: E, g: Seq<E>)
    ensures
        ring_psi_spec(value, g) == spec_ring_psi(value, g),
{
    lemma_ring_psi_prefix_eq_sum(value, g, 0);
    assert(Seq::new(g.len(), |b: int| e_mul_spec(g[0 + b], e_frob_spec(value, (0 + b) as nat))) =~=
        Seq::new(g.len(), |b: int| e_mul_spec(g[b], e_frob_spec(value, b as nat))));
}

proof fn lemma_ring_target_loop_eq_sum(images: Seq<E>, f: Seq<E>, step: nat)
    requires
        f.len() == 8,
        step <= 8,
    ensures
        spec_ring_target_loop(images, f, (8 - step) as nat, e_frob_spec(E::GEN, 8 * step)) ==
            e_sum_spec(Seq::new((8 - step) as nat, |d: int| {
                let j = (step as int) + d;
                let p = 7 - j;
                e_mul_spec(f[p], e_frob_spec(poly_eval_spec(images, e_frob_spec(E::GEN, (8 * (j + 1)) as nat)), (8 * p) as nat))
            })),
    decreases 8 - step,
{
    let rem = (8 - step) as nat;
    let terms = Seq::new(rem, |d: int| {
        let j = (step as int) + d;
        let p = 7 - j;
        e_mul_spec(f[p], e_frob_spec(poly_eval_spec(images, e_frob_spec(E::GEN, (8 * (j + 1)) as nat)), (8 * p) as nat))
    });
    if step < 8 {
        lemma_ring_target_loop_eq_sum(images, f, step + 1);
        lemma_e_frob_compose(E::GEN, 8 * step, 8);
        assert(8 * step + 8 == 8 * (step + 1));
        let tail = Seq::new((rem - 1) as nat, |d: int| {
            let j = ((step + 1) as int) + d;
            let p = 7 - j;
            e_mul_spec(f[p], e_frob_spec(poly_eval_spec(images, e_frob_spec(E::GEN, (8 * (j + 1)) as nat)), (8 * p) as nat))
        });
        assert(terms =~= seq![terms[0]] + tail);
        lemma_e_sum_concat(seq![terms[0]], tail);
        assert(seq![terms[0]].drop_last() =~= Seq::<E>::empty());
        assert(e_sum_spec(Seq::<E>::empty()) == e_zero());
        assert(seq![terms[0]].last() == terms[0]);
        lemma_e_add_zero(terms[0]);
        assert(e_sum_spec(seq![terms[0]]) == terms[0]);
    }
}

proof fn lemma_ring_weight_term_eq_eq_eval(r: Seq<E>, r_prime: Seq<E>, k: nat)
    requires
        r.len() == r_prime.len(),
    ensures
        spec_ring_weight_term(r, r_prime, k) ==
            eq_eval_spec(Seq::new(r.len(), |n: int| e_frob_spec(r[n], k)), r_prime),
    decreases r.len(),
{
    if r.len() > 0 {
        let n = (r.len() - 1) as int;
        lemma_ring_weight_term_eq_eq_eval(r.subrange(0, n), r_prime.subrange(0, n), k);
        let rf = Seq::new(r.len(), |i: int| e_frob_spec(r[i], k));
        assert(rf.drop_last() =~= Seq::new(n as nat, |i: int| e_frob_spec(r.subrange(0, n)[i], k)));
        assert(r_prime.drop_last() =~= r_prime.subrange(0, n));
    }
}

pub proof fn lemma_ring_weight_eq_spec(r: Seq<E>, r_prime: Seq<E>, coeffs: Seq<E>)
    requires
        r.len() == r_prime.len(),
    ensures
        ring_weight_spec(r, r_prime, coeffs) == spec_ring_weight(r, r_prime, coeffs),
{
    let a = Seq::new(coeffs.len(), |k: int|
        e_mul_spec(coeffs[k], eq_eval_spec(Seq::new(r.len(), |n: int| e_frob_spec(r[n], k as nat)), r_prime))
    );
    let b = Seq::new(coeffs.len(), |k: int|
        e_mul_spec(coeffs[k], spec_ring_weight_term(r, r_prime, k as nat))
    );
    assert forall|k: int| 0 <= k < coeffs.len() implies a[k] == b[k] by {
        lemma_ring_weight_term_eq_eq_eval(r, r_prime, k as nat);
    };
    assert(a =~= b);
}

/// Universal Theorem 1: `Phi(v) == sum_{k=0}^{63} ring_coefficients(f, g)[k] * v^(2^k)` for ALL `v, f, g`.
pub proof fn lemma_phi_eq_expanded(v: E, f: Seq<E>, g: Seq<E>)
    requires
        f.len() == 8,
        g.len() == 8,
    ensures
        phi_spec(v, f, g) == expanded_phi_spec(v, ring_coefficients_spec(f, g)),
{
    let coeffs = ring_coefficients_spec(f, g);
    let full = Seq::new(64, |k: int| e_mul_spec(coeffs[k], e_frob_spec(v, k as nat)));
    lemma_phi_eq_expanded_blocks(v, f, g, 8);
    assert(f.subrange(0, 8) =~= f);
    assert(full.subrange(0, 64) =~= full);
}

proof fn lemma_phi_eq_expanded_blocks(v: E, f: Seq<E>, g: Seq<E>, blocks: nat)
    requires
        f.len() == 8,
        g.len() == 8,
        blocks <= 8,
    ensures
        e_sum_spec(Seq::new(blocks, |p: int| e_mul_spec(f[p], e_frob_spec(ring_psi_spec(v, g), (8 * p) as nat)))) ==
            e_sum_spec(Seq::new(8 * blocks, |k: int| e_mul_spec(ring_coefficients_spec(f, g)[k], e_frob_spec(v, k as nat)))),
    decreases blocks,
{
    if blocks > 0 {
        let p = (blocks - 1) as nat;
        lemma_phi_eq_expanded_blocks(v, f, g, p);
        let lhs_seq = Seq::new(blocks, |i: int| e_mul_spec(f[i], e_frob_spec(ring_psi_spec(v, g), (8 * i) as nat)));
        let lhs_prev = Seq::new(p, |i: int| e_mul_spec(f[i], e_frob_spec(ring_psi_spec(v, g), (8 * i) as nat)));
        assert(lhs_seq.drop_last() =~= lhs_prev);

        let coeffs = ring_coefficients_spec(f, g);
        let rhs_seq = Seq::new(8 * blocks, |k: int| e_mul_spec(coeffs[k], e_frob_spec(v, k as nat)));
        let rhs_prev = Seq::new(8 * p, |k: int| e_mul_spec(coeffs[k], e_frob_spec(v, k as nat)));
        let block_terms = Seq::new(8, |b: int| e_mul_spec(coeffs[(8 * p) as int + b], e_frob_spec(v, (8 * p + b) as nat)));
        assert(rhs_seq =~= rhs_prev + block_terms);
        lemma_e_sum_concat(rhs_prev, block_terms);

        // Prove `f[p] * frob(ring_psi_spec(v, g), 8*p) == e_sum_spec(block_terms)`:
        let psi_terms = Seq::new(8, |b: int| e_mul_spec(g[b], e_frob_spec(v, b as nat)));
        lemma_e_frob_sum(psi_terms, 8 * p);
        let frob_terms = Seq::new(8, |b: int| e_frob_spec(psi_terms[b], 8 * p));
        lemma_e_sum_scale_left(f[p as int], frob_terms);
        let scaled_frob = Seq::new(8, |b: int| e_mul_spec(f[p as int], frob_terms[b]));
        assert forall|b: int| 0 <= b < 8 implies scaled_frob[b] == block_terms[b] by {
            let k = (8 * p) as int + b;
            assert(k / 8 == p as int && k % 8 == b);
            lemma_e_frob_mul(g[b], e_frob_spec(v, b as nat), 8 * p);
            lemma_e_frob_compose(v, b as nat, 8 * p);
            lemma_e_mul_assoc(f[p as int], e_frob_spec(g[b], 8 * p), e_frob_spec(v, (8 * p + b) as nat));
        };
        assert(scaled_frob =~= block_terms);
    }
}

/// Universal Theorem 2: `W(u) == Phi(eq(r, u))` for EVERY Boolean `u in {0, 1}^n` and ANY `r, f, g`!
pub proof fn lemma_ring_weight_boolean_eq_phi(r: Seq<E>, u: Seq<E>, f: Seq<E>, g: Seq<E>)
    requires
        r.len() == u.len(),
        is_bool_seq(u),
        f.len() == 8,
        g.len() == 8,
    ensures
        ring_weight_spec(r, u, ring_coefficients_spec(f, g)) == phi_spec(eq_eval_spec(r, u), f, g),
{
    let coeffs = ring_coefficients_spec(f, g);
    lemma_phi_eq_expanded(eq_eval_spec(r, u), f, g);
    let lhs_terms = Seq::new(64, |k: int|
        e_mul_spec(coeffs[k], eq_eval_spec(Seq::new(r.len(), |n: int| e_frob_spec(r[n], k as nat)), u))
    );
    let rhs_terms = Seq::new(64, |k: int|
        e_mul_spec(coeffs[k], e_frob_spec(eq_eval_spec(r, u), k as nat))
    );
    assert forall|k: int| 0 <= k < 64 implies lhs_terms[k] == rhs_terms[k] by {
        lemma_eq_eval_frob_boolean(r, u, k as nat);
    };
    assert(lhs_terms =~= rhs_terms);
}

proof fn lemma_eq_eval_frob_boolean(r: Seq<E>, u: Seq<E>, k: nat)
    requires
        r.len() == u.len(),
        is_bool_seq(u),
    ensures
        eq_eval_spec(Seq::new(r.len(), |n: int| e_frob_spec(r[n], k)), u) ==
            e_frob_spec(eq_eval_spec(r, u), k),
    decreases r.len(),
{
    let rf = Seq::new(r.len(), |n: int| e_frob_spec(r[n], k));
    if r.len() == 0 {
        lemma_e_frob_one(k);
    } else {
        let r1 = r.drop_last();
        let u1 = u.drop_last();
        lemma_eq_eval_frob_boolean(r1, u1, k);
        assert(rf.drop_last() =~= Seq::new(r1.len(), |n: int| e_frob_spec(r1[n], k)));
        let a = r.last();
        let b = u.last();
        lemma_e_frob_mul(eq_eval_spec(r1, u1), e_add_spec(e_add_spec(e_one(), a), b), k);
        lemma_e_frob_add(e_add_spec(e_one(), a), b, k);
        lemma_e_frob_add(e_one(), a, k);
        lemma_e_frob_one(k);
        if b == e_zero() {
            lemma_e_frob_zero(k);
        } else {
            assert(b == e_one());
            lemma_e_frob_one(k);
        }
    }
}

// ============================================================================
// Verified exec functions matching `crates/verifier/src/ring_switch.rs`
// ============================================================================

/// `value^(2^(8*p))`.
pub fn frobenius_8(value: E, p: usize) -> (out: E)
    requires
        p <= 8,
    ensures
        out == e_frob_spec(value, (8 * p) as nat),
{
    let mut v = value;
    let total = RING_MAP_WIDTH * p;
    let mut i: usize = 0;
    while i < total
        invariant
            0 <= i <= total,
            total == 8 * p,
            v == e_frob_spec(value, i as nat),
        decreases total - i,
    {
        v = v.square();
        i = i + 1;
    }
    v
}

/// The inner stage `Psi(v) = sum_b g_b v^(2^b)`.
pub fn ring_psi(value: E, g: &[E]) -> (out: E)
    ensures
        out == ring_psi_spec(value, g@),
{
    let mut psi = E::ZERO;
    let mut power = value;
    let mut b: usize = 0;
    while b < g.len()
        invariant
            0 <= b <= g.len(),
            power == e_frob_spec(value, b as nat),
            psi == e_sum_spec(Seq::new(b as nat, |k: int| e_mul_spec(g@[k], e_frob_spec(value, k as nat)))),
        decreases g.len() - b,
    {
        psi = psi.add_e(g[b].mul_e(power));
        power = power.square();
        proof {
            let s_next = Seq::new((b + 1) as nat, |k: int| e_mul_spec(g@[k], e_frob_spec(value, k as nat)));
            assert(s_next.drop_last() =~=
                Seq::new(b as nat, |k: int| e_mul_spec(g@[k], e_frob_spec(value, k as nat))));
        }
        b = b + 1;
    }
    psi
}

/// `T = sum_i x^i Phi(s_i) = sum_p f_p (sum_i z_p^i Psi(s_i))^(2^(8p))`, with `z_p = x^(2^(64 - 8p))`.
/// Universally verified equal to `poly_eval(s.map(Phi), E::GEN)` for ALL `s`, `f`, `g`!
pub fn ring_target(s: &[E], f: &[E], g: &[E]) -> (out: E)
    requires
        f.len() == RING_MAP_WIDTH,
        g.len() == RING_MAP_WIDTH,
    ensures
        out == poly_eval_spec(Seq::new(s@.len(), |i: int| phi_spec(s@[i], f@, g@)), E::GEN),
        out == spec_ring_target(s@, f@, g@),
{
    let mut images: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s.len(),
            images.len() == i,
            forall|k: int| 0 <= k < i ==> images@[k] == ring_psi_spec(s@[k], g@),
        decreases s.len() - i,
    {
        images.push(ring_psi(s[i], g));
        i = i + 1;
    }
    let ghost img_seq = Seq::new(s@.len(), |k: int| ring_psi_spec(s@[k], g@));
    proof {
        assert(images@ =~= img_seq);
    }

    let mut target = E::ZERO;
    let mut z = E::GEN;
    let mut step: usize = 0;
    while step < RING_MAP_WIDTH
        invariant
            0 <= step <= RING_MAP_WIDTH,
            f.len() == 8,
            g.len() == 8,
            images@ == img_seq,
            z == e_frob_spec(E::GEN, (8 * step) as nat),
            target == e_sum_spec(Seq::new(step as nat, |j: int| {
                let p = 7 - j;
                e_mul_spec(f@[p], e_frob_spec(poly_eval_spec(img_seq, e_frob_spec(E::GEN, (8 * (j + 1)) as nat)), (8 * p) as nat))
            })),
        decreases RING_MAP_WIDTH - step,
    {
        let p: usize = 7 - step;
        z = frobenius_8(z, 1);
        proof {
            lemma_e_frob_compose(E::GEN, (8 * step) as nat, 8);
            assert(8 * (step as nat) + 8 == 8 * ((step + 1) as nat));
        }
        let poly_val = poly_eval(images.as_slice(), z);
        let term = f[p].mul_e(frobenius_8(poly_val, p));
        target = target.add_e(term);
        proof {
            let s_next = Seq::new((step + 1) as nat, |j: int| {
                let pj = 7 - j;
                e_mul_spec(f@[pj], e_frob_spec(poly_eval_spec(img_seq, e_frob_spec(E::GEN, (8 * (j + 1)) as nat)), (8 * pj) as nat))
            });
            assert(s_next.drop_last() =~= Seq::new(step as nat, |j: int| {
                let pj = 7 - j;
                e_mul_spec(f@[pj], e_frob_spec(poly_eval_spec(img_seq, e_frob_spec(E::GEN, (8 * (j + 1)) as nat)), (8 * pj) as nat))
            }));
        }
        step = step + 1;
    }

    proof {
        lemma_ring_target_equiv(s@, f@, g@, img_seq, target);
        let spec_imgs = Seq::new(s@.len(), |i: int| spec_ring_psi(s@[i], g@));
        assert forall|i: int| 0 <= i < s@.len() implies img_seq[i] == spec_imgs[i] by {
            lemma_ring_psi_eq_spec(s@[i], g@);
        };
        assert(img_seq =~= spec_imgs);
        lemma_ring_target_loop_eq_sum(spec_imgs, f@, 0);
        assert(Seq::new(8, |j: int| {
            let p = 7 - j;
            e_mul_spec(f@[p], e_frob_spec(poly_eval_spec(img_seq, e_frob_spec(E::GEN, (8 * (j + 1)) as nat)), (8 * p) as nat))
        }) =~= Seq::new(8, |d: int| {
            let j = 0int + d;
            let p = 7 - j;
            e_mul_spec(f@[p], e_frob_spec(poly_eval_spec(spec_imgs, e_frob_spec(E::GEN, (8 * (j + 1)) as nat)), (8 * p) as nat))
        }));
    }
    target
}

proof fn lemma_ring_target_equiv(s: Seq<E>, f: Seq<E>, g: Seq<E>, img_seq: Seq<E>, target: E)
    requires
        f.len() == 8,
        g.len() == 8,
        img_seq == Seq::new(s.len(), |k: int| ring_psi_spec(s[k], g)),
        target == e_sum_spec(Seq::new(8, |j: int| {
            let p = 7 - j;
            e_mul_spec(f[p], e_frob_spec(poly_eval_spec(img_seq, e_frob_spec(E::GEN, (8 * (j + 1)) as nat)), (8 * p) as nat))
        })),
    ensures
        target == poly_eval_spec(Seq::new(s.len(), |i: int| phi_spec(s[i], f, g)), E::GEN),
{
    lemma_e_gen_frob_64();
    // Define the 8 x |s| grid `grid(p, i) = f[p] * frob(Psi(s[i]), 8*p) * GEN^i`.
    let grid = |p: int, i: int| e_mul_spec(
        e_mul_spec(f[p], e_frob_spec(img_seq[i], (8 * p) as nat)),
        e_pow_spec(E::GEN, i as nat),
    );

    // Step 1: Each reverse-indexed term `j` equals row `p = 7 - j` of `grid`:
    let rev_terms = Seq::new(8, |j: int| {
        let p = 7 - j;
        e_mul_spec(f[p], e_frob_spec(poly_eval_spec(img_seq, e_frob_spec(E::GEN, (8 * (j + 1)) as nat)), (8 * p) as nat))
    });
    let fwd_rows = Seq::new(8, |p: int| e_sum_spec(Seq::new(s.len(), |i: int| grid(p, i))));
    assert forall|j: int| 0 <= j < 8 implies rev_terms[j] == fwd_rows[7 - j] by {
        let p = (7 - j) as nat;
        let zp = e_frob_spec(E::GEN, (8 * (j + 1)) as nat);
        lemma_e_frob_poly_eval(img_seq, zp, 8 * p);
        lemma_e_frob_compose(E::GEN, (8 * (j + 1)) as nat, 8 * p);
        assert(8 * ((j + 1) as nat) + 8 * p == 64nat);
        assert(e_frob_spec(zp, 8 * p) == E::GEN);
        let frob_imgs = Seq::new(s.len(), |i: int| e_frob_spec(img_seq[i], 8 * p));
        lemma_poly_eval_eq_power_sum(frob_imgs, E::GEN);
        let poly_terms = Seq::new(s.len(), |i: int| e_mul_spec(frob_imgs[i], e_pow_spec(E::GEN, i as nat)));
        lemma_e_sum_scale_left(f[p as int], poly_terms);
        let scaled = Seq::new(s.len(), |i: int| e_mul_spec(f[p as int], poly_terms[i]));
        let row_p = Seq::new(s.len(), |i: int| grid(p as int, i));
        assert forall|i: int| 0 <= i < s.len() implies scaled[i] == row_p[i] by {
            lemma_e_mul_assoc(f[p as int], frob_imgs[i], e_pow_spec(E::GEN, i as nat));
        };
        assert(scaled =~= row_p);
    };
    lemma_e_sum_reverse(fwd_rows, rev_terms);
    assert(target == e_sum_spec(fwd_rows));

    // Step 2: Swap summation order between `p in 0..8` and `i in 0..s.len()`!
    lemma_e_sum_swap(8, s.len(), grid);
    let col_sums = Seq::new(s.len(), |i: int| e_sum_spec(Seq::new(8, |p: int| grid(p, i))));
    let phi_seq = Seq::new(s.len(), |i: int| phi_spec(s[i], f, g));
    lemma_poly_eval_eq_power_sum(phi_seq, E::GEN);
    let poly_phi_terms = Seq::new(s.len(), |i: int| e_mul_spec(phi_seq[i], e_pow_spec(E::GEN, i as nat)));
    assert forall|i: int| 0 <= i < s.len() implies col_sums[i] == poly_phi_terms[i] by {
        let p_terms = Seq::new(8, |p: int| e_mul_spec(f[p], e_frob_spec(img_seq[i], (8 * p) as nat)));
        lemma_e_sum_scale_right(p_terms, e_pow_spec(E::GEN, i as nat));
        assert(Seq::new(8, |p: int| e_mul_spec(p_terms[p], e_pow_spec(E::GEN, i as nat))) =~=
            Seq::new(8, |p: int| grid(p, i)));
    };
    assert(col_sums =~= poly_phi_terms);
}

proof fn lemma_e_sum_reverse(fwd: Seq<E>, rev: Seq<E>)
    requires
        fwd.len() == rev.len(),
        forall|j: int| 0 <= j < fwd.len() ==> rev[j] == fwd[fwd.len() - 1 - j],
    ensures
        e_sum_spec(rev) == e_sum_spec(fwd),
    decreases fwd.len(),
{
    if fwd.len() > 0 {
        let n = fwd.len();
        let fwd_tail = fwd.subrange(1, n as int);
        let rev_init = rev.drop_last();
        lemma_e_sum_reverse(fwd_tail, rev_init);
        assert(fwd =~= seq![fwd[0]] + fwd_tail);
        lemma_e_sum_concat(seq![fwd[0]], fwd_tail);
        assert(seq![fwd[0]].drop_last() =~= Seq::<E>::empty());
        assert(e_sum_spec(Seq::<E>::empty()) == e_zero());
        assert(seq![fwd[0]].last() == fwd[0]);
        lemma_e_add_zero(fwd[0]);
        assert(e_sum_spec(seq![fwd[0]]) == fwd[0]);
        assert(rev.last() == fwd[0]);
        lemma_e_add_comm(e_sum_spec(fwd_tail), fwd[0]);
    }
}

/// The same map as a Frobenius sum, `Phi(v) = sum_k c_k v^(2^k)` for `k < 64`: `c_(8p+b) = f_p g_b^(2^(8p))`.
pub fn ring_coefficients(f: &[E], g: &[E]) -> (out: Vec<E>)
    requires
        f.len() == RING_MAP_WIDTH,
        g.len() == RING_MAP_WIDTH,
    ensures
        out@ == ring_coefficients_spec(f@, g@),
        out@ == spec_ring_coefficients(f@, g@),
{
    let mut coefficients: Vec<E> = Vec::new();
    let mut powers: Vec<E> = Vec::new();
    let mut b0: usize = 0;
    while b0 < RING_MAP_WIDTH
        invariant
            0 <= b0 <= RING_MAP_WIDTH,
            g.len() == 8,
            powers.len() == b0,
            forall|k: int| 0 <= k < b0 ==> powers@[k] == g@[k],
        decreases RING_MAP_WIDTH - b0,
    {
        powers.push(g[b0]);
        b0 = b0 + 1;
    }

    let mut p: usize = 0;
    while p < RING_MAP_WIDTH
        invariant
            0 <= p <= RING_MAP_WIDTH,
            f.len() == 8,
            g.len() == 8,
            powers.len() == 8,
            coefficients.len() == 8 * p,
            forall|b: int| 0 <= b < 8 ==> powers@[b] == e_frob_spec(g@[b], (8 * p) as nat),
            forall|k: int| 0 <= k < 8 * p ==> coefficients@[k] == ring_coefficients_spec(f@, g@)[k],
        decreases RING_MAP_WIDTH - p,
    {
        let fp = f[p];
        let mut b: usize = 0;
        while b < RING_MAP_WIDTH
            invariant
                0 <= p < 8,
                0 <= b <= 8,
                f.len() == 8,
                g.len() == 8,
                fp == f@[p as int],
                powers.len() == 8,
                coefficients.len() == 8 * p + b,
                forall|j: int| 0 <= j < 8 ==> powers@[j] == e_frob_spec(g@[j], (8 * p) as nat),
                forall|k: int| 0 <= k < 8 * p + b ==> coefficients@[k] == ring_coefficients_spec(f@, g@)[k],
            decreases RING_MAP_WIDTH - b,
        {
            let ghost pos = 8 * (p as int) + (b as int);
            coefficients.push(fp.mul_e(powers[b]));
            proof {
                assert(pos / 8 == p as int && pos % 8 == b as int);
            }
            b = b + 1;
        }
        let mut u: usize = 0;
        while u < RING_MAP_WIDTH
            invariant
                0 <= p < 8,
                0 <= u <= 8,
                g.len() == 8,
                powers.len() == 8,
                forall|j: int| 0 <= j < u ==> powers@[j] == e_frob_spec(g@[j], (8 * (p + 1)) as nat),
                forall|j: int| u <= j < 8 ==> powers@[j] == e_frob_spec(g@[j], (8 * p) as nat),
            decreases RING_MAP_WIDTH - u,
        {
            let next_pow = frobenius_8(powers[u], 1);
            proof {
                lemma_e_frob_compose(g@[u as int], (8 * p) as nat, 8);
                assert(8 * (p as nat) + 8 == 8 * ((p + 1) as nat));
            }
            powers.set(u, next_pow);
            u = u + 1;
        }
        p = p + 1;
    }
    proof {
        assert(coefficients@ =~= ring_coefficients_spec(f@, g@));
        assert(coefficients@ =~= spec_ring_coefficients(f@, g@));
    }
    coefficients
}

/// The weight `W(u) = Phi(eq(r, u))`, extended and evaluated at `r_prime`:
/// `sum_k c_k prod_n (1 + r_n^(2^k) + r'_n)`.
pub fn ring_weight(r: &[E], r_prime: &[E], coefficients: &[E]) -> (out: E)
    requires
        r.len() == r_prime.len(),
    ensures
        out == ring_weight_spec(r@, r_prime@, coefficients@),
        out == spec_ring_weight(r@, r_prime@, coefficients@),
{
    let n = r.len();
    let mut frobenius: Vec<E> = Vec::new();
    let mut i0: usize = 0;
    while i0 < n
        invariant
            0 <= i0 <= n,
            n == r.len(),
            frobenius.len() == i0,
            forall|j: int| 0 <= j < i0 ==> frobenius@[j] == e_frob_spec(r@[j], 0),
        decreases n - i0,
    {
        frobenius.push(r[i0]);
        i0 = i0 + 1;
    }

    let mut total = E::ZERO;
    let mut k: usize = 0;
    while k < coefficients.len()
        invariant
            0 <= k <= coefficients.len(),
            n == r.len(),
            r.len() == r_prime.len(),
            frobenius.len() == n,
            forall|j: int| 0 <= j < n ==> frobenius@[j] == e_frob_spec(r@[j], k as nat),
            total == e_sum_spec(Seq::new(k as nat, |c_idx: int|
                e_mul_spec(
                    coefficients@[c_idx],
                    eq_eval_spec(Seq::new(r@.len(), |j: int| e_frob_spec(r@[j], c_idx as nat)), r_prime@),
                )
            )),
        decreases coefficients.len() - k,
    {
        let c = coefficients[k];
        let mut product = c;
        let ghost frob_before = Seq::new(r@.len(), |j: int| e_frob_spec(r@[j], k as nat));
        proof {
            lemma_e_mul_one(c);
        }
        let mut j: usize = 0;
        while j < n
            invariant
                0 <= j <= n,
                n == r.len(),
                r.len() == r_prime.len(),
                frobenius.len() == n,
                frob_before == Seq::new(r@.len(), |m: int| e_frob_spec(r@[m], k as nat)),
                forall|m: int| 0 <= m < j ==> frobenius@[m] == e_frob_spec(r@[m], (k + 1) as nat),
                forall|m: int| j <= m < n ==> frobenius@[m] == e_frob_spec(r@[m], k as nat),
                product == e_mul_spec(c, eq_eval_spec(frob_before.subrange(0, j as int), r_prime@.subrange(0, j as int))),
            decreases n - j,
        {
            let val = frobenius[j];
            let factor = E::ONE.add_e(val).add_e(r_prime[j]);
            let ghost prev_eq = eq_eval_spec(frob_before.subrange(0, j as int), r_prime@.subrange(0, j as int));
            product = product.mul_e(factor);
            frobenius.set(j, val.square());
            proof {
                lemma_e_mul_assoc(c, prev_eq, factor);
                assert(frob_before.subrange(0, (j + 1) as int).drop_last() =~= frob_before.subrange(0, j as int));
                assert(r_prime@.subrange(0, (j + 1) as int).drop_last() =~= r_prime@.subrange(0, j as int));
            }
            j = j + 1;
        }
        proof {
            if n == 0 {
                lemma_e_mul_one(c);
            }
            assert(frob_before.subrange(0, n as int) =~= frob_before);
            assert(r_prime@.subrange(0, n as int) =~= r_prime@);
        }
        total = total.add_e(product);
        proof {
            let s_next = Seq::new((k + 1) as nat, |c_idx: int|
                e_mul_spec(
                    coefficients@[c_idx],
                    eq_eval_spec(Seq::new(r@.len(), |m: int| e_frob_spec(r@[m], c_idx as nat)), r_prime@),
                )
            );
            assert(s_next.drop_last() =~= Seq::new(k as nat, |c_idx: int|
                e_mul_spec(
                    coefficients@[c_idx],
                    eq_eval_spec(Seq::new(r@.len(), |m: int| e_frob_spec(r@[m], c_idx as nat)), r_prime@),
                )
            ));
        }
        k = k + 1;
    }
    proof {
        lemma_ring_weight_eq_spec(r@, r_prime@, coefficients@);
    }
    total
}

/// The 64 slice claims `s[i] = z(i, point)` become one dense claim `sum_u W(u) qkeccak(u) = target`.
/// Returns `(target, coefficients)` and refines `spec_ring_switch` with exact `<==>` when `checked`!
pub fn ring_switch_transcript(
    s: &[E],
    batch_grinding_bits: u32,
    transcript: &mut crate::transcript::Transcript,
) -> (res: Result<(E, Vec<E>), crate::error::VerifierError>)
    requires
        s.len() == K_BITS,
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        old(transcript).checked ==> (
            res is Ok <==> spec_ring_switch(s@, batch_grinding_bits as nat, old(transcript).spec_state()) is Some
        ),
        (old(transcript).checked && res is Ok) ==> (
            spec_ring_switch(s@, batch_grinding_bits as nat, old(transcript).spec_state()) ==
                Some((res.unwrap().0, res.unwrap().1@, final(transcript).spec_state()))
        ),
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().1.len() == K_BITS
        ),
{
    proof { reveal(spec_ring_switch); }
    transcript.grind_check(batch_grinding_bits)?;
    let challenges = transcript.samples(2 * RING_MAP_WIDTH);
    let mut f: Vec<E> = Vec::new();
    let mut g: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < RING_MAP_WIDTH
        invariant
            0 <= i <= RING_MAP_WIDTH,
            challenges.len() == 2 * RING_MAP_WIDTH,
            f@ == challenges@.subrange(0, i as int),
            g@ == challenges@.subrange(RING_MAP_WIDTH as int, (RING_MAP_WIDTH + i) as int),
        decreases RING_MAP_WIDTH - i,
    {
        f.push(challenges[i]);
        g.push(challenges[RING_MAP_WIDTH + i]);
        i = i + 1;
    }
    let coefficients = ring_coefficients(f.as_slice(), g.as_slice());
    let target = ring_target(s, f.as_slice(), g.as_slice());
    Ok((target, coefficients))
}

} // verus!
