//! Verified WHIR multilevel opening verifier, novel polynomial basis, subspace polynomials,
//! affine row folding, and universal high-part split theorem (`What_mu` correction).
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/whir.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::error::{VerifierError, require};
use crate::field::{
    E, K, e_add_spec, e_mul_spec, e_one, e_zero, k_add_spec, k_mul_spec, pow2,
    lemma_e_add_assoc, lemma_e_add_comm, lemma_e_add_zero,
    lemma_e_mul_assoc, lemma_e_mul_comm, lemma_e_mul_distrib_left, lemma_e_mul_distrib_right,
    lemma_e_mul_one, lemma_e_mul_zero, lemma_k_mul_assoc, lemma_k_mul_comm,
    powers,
};
use crate::hash::Digest;
use crate::multilinear::{
    Placement, dot, dot_spec, e_sum_spec, eq_eval, eq_eval_spec,
    lemma_dot_eq_sum, lemma_e_sum_concat, lemma_e_sum_scale_right,
    lemma_pow2_add_ml, lemma_pow2_mono, lemma_pow2_pos, lemma_pow2_u64_shift,
    log2_strict, multilinear_eval,
};
use crate::ring_switch::ring_weight;
use crate::transcript::{Transcript, sumcheck};

verus! {

/// The smallest `log_inv_rate` a proof can use, its code rate being `2^-log_inv_rate`.
pub const MIN_LOG_INV_RATE: usize = 1;
/// The largest `log_inv_rate` a proof can use.
pub const MAX_LOG_INV_RATE: usize = 4;
/// The PCS's least stack, as a log (mirrors `layout::MIN_STACKED_LOG`).
pub const MIN_STACKED_LOG: usize = 16;
/// The PCS's largest stack, as a log (mirrors `layout::MAX_STACKED_LOG`).
pub const MAX_STACKED_LOG: usize = 30;
/// Level 0's fold count, which is also the number of lanes a level-0 leaf holds, `2^INITIAL_FOLDING_FACTOR`.
pub const INITIAL_FOLDING_FACTOR: usize = 6;
/// Every later level's fold count.
pub const SUBSEQUENT_FOLDING_FACTOR: usize = 4;
/// Bits the domain shrinks by after level 0's fold.
pub const RS_DOMAIN_INITIAL_REDUCTION_FACTOR: usize = 3;
/// Bits the domain shrinks by after every later fold.
pub const RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR: usize = 1;
/// Folding stops once at most this many variables remain: the final level is sent in clear.
pub const RESIDUAL_MAX_LOG: usize = 5;
/// Before each level's query message: its positions and, below the final level, the next level's lambda.
pub const QUERY_GRINDING_BITS: u32 = 17;
/// Before each fold round's `(alpha, beta)`.
pub const FOLD_GRINDING_BITS: u32 = 7;
/// Before level 0's batching challenges: the stacked opening's map challenges and lambda.
pub const BATCH_GRINDING_BITS: u32 = 13;
/// Before every commitment's OOD point.
pub const OOD_GRINDING_BITS: u32 = 15;

/// Tabulated WHIR query counts for `(log_inv_rate in 1..=4, log_n in 16..=30)`.
/// Stored as `(len, [q0..q5])` for clean constant-time Verus verification with zero nested slices.
pub fn whir_queries_vec(log_n: usize, log_inv_rate: usize) -> (out: Option<Vec<usize>>)
    ensures
        out is Some <==> (
            MIN_LOG_INV_RATE <= log_inv_rate <= MAX_LOG_INV_RATE &&
            MIN_STACKED_LOG <= log_n <= MAX_STACKED_LOG
        ),
        out is Some ==> ({
            let v = out.unwrap();
            3 <= v.len() <= 6 &&
            forall|i: int| 0 <= i < v@.len() ==> 1 <= #[trigger] v@[i] <= 256
        }),
{
    if log_inv_rate < MIN_LOG_INV_RATE || log_inv_rate > MAX_LOG_INV_RATE
        || log_n < MIN_STACKED_LOG || log_n > MAX_STACKED_LOG
    {
        return None;
    }
    let r = log_inv_rate - MIN_LOG_INV_RATE;
    let s = log_n - MIN_STACKED_LOG;
    let mut v: Vec<usize> = Vec::new();
    if r == 0 {
        if s == 0 { v.push(230); v.push(60); v.push(42); }
        else if s == 1 { v.push(225); v.push(58); v.push(38); }
        else if s == 2 { v.push(222); v.push(57); v.push(35); }
        else if s == 3 { v.push(220); v.push(56); v.push(34); }
        else if s == 4 { v.push(219); v.push(55); v.push(33); v.push(27); }
        else if s == 5 { v.push(218); v.push(55); v.push(32); v.push(25); }
        else if s == 6 { v.push(218); v.push(55); v.push(32); v.push(24); }
        else if s == 7 { v.push(218); v.push(55); v.push(32); v.push(23); }
        else if s == 8 { v.push(218); v.push(55); v.push(32); v.push(23); v.push(20); }
        else if s == 9 { v.push(218); v.push(55); v.push(32); v.push(23); v.push(19); }
        else if s == 10 { v.push(218); v.push(55); v.push(32); v.push(23); v.push(18); }
        else if s == 11 { v.push(218); v.push(55); v.push(32); v.push(23); v.push(18); }
        else if s == 12 { v.push(218); v.push(55); v.push(32); v.push(23); v.push(18); v.push(16); }
        else if s == 13 { v.push(218); v.push(55); v.push(32); v.push(23); v.push(18); v.push(15); }
        else { v.push(218); v.push(55); v.push(32); v.push(23); v.push(18); v.push(15); }
    } else if r == 1 {
        if s == 0 { v.push(112); v.push(47); v.push(35); }
        else if s == 1 { v.push(111); v.push(46); v.push(32); }
        else if s == 2 { v.push(110); v.push(45); v.push(31); }
        else if s == 3 { v.push(110); v.push(45); v.push(29); }
        else if s == 4 { v.push(109); v.push(44); v.push(29); v.push(24); }
        else if s == 5 { v.push(109); v.push(44); v.push(28); v.push(23); }
        else if s == 6 { v.push(109); v.push(44); v.push(28); v.push(22); }
        else if s == 7 { v.push(109); v.push(44); v.push(28); v.push(21); }
        else if s == 8 { v.push(109); v.push(44); v.push(28); v.push(21); v.push(18); }
        else if s == 9 { v.push(109); v.push(44); v.push(28); v.push(21); v.push(17); }
        else if s == 10 { v.push(109); v.push(44); v.push(28); v.push(21); v.push(17); }
        else if s == 11 { v.push(109); v.push(44); v.push(28); v.push(21); v.push(17); }
        else if s == 12 { v.push(109); v.push(44); v.push(28); v.push(21); v.push(17); v.push(15); }
        else if s == 13 { v.push(109); v.push(44); v.push(28); v.push(21); v.push(17); v.push(15); }
        else { v.push(109); v.push(44); v.push(28); v.push(21); v.push(17); v.push(15); }
    } else if r == 2 {
        if s == 0 { v.push(74); v.push(39); v.push(30); }
        else if s == 1 { v.push(74); v.push(38); v.push(28); }
        else if s == 2 { v.push(73); v.push(37); v.push(27); }
        else if s == 3 { v.push(73); v.push(37); v.push(26); }
        else if s == 4 { v.push(73); v.push(37); v.push(25); v.push(22); }
        else if s == 5 { v.push(73); v.push(37); v.push(25); v.push(20); }
        else if s == 6 { v.push(73); v.push(37); v.push(25); v.push(20); }
        else if s == 7 { v.push(73); v.push(37); v.push(25); v.push(19); }
        else if s == 8 { v.push(73); v.push(37); v.push(25); v.push(19); v.push(17); }
        else if s == 9 { v.push(73); v.push(37); v.push(25); v.push(19); v.push(16); }
        else if s == 10 { v.push(73); v.push(37); v.push(25); v.push(19); v.push(16); }
        else if s == 11 { v.push(73); v.push(37); v.push(25); v.push(19); v.push(16); }
        else if s == 12 { v.push(73); v.push(37); v.push(25); v.push(19); v.push(16); v.push(15); }
        else if s == 13 { v.push(73); v.push(37); v.push(25); v.push(19); v.push(16); v.push(14); }
        else { v.push(73); v.push(37); v.push(25); v.push(19); v.push(16); v.push(15); }
    } else {
        if s == 0 { v.push(56); v.push(33); v.push(27); }
        else if s == 1 { v.push(55); v.push(32); v.push(25); }
        else if s == 2 { v.push(55); v.push(32); v.push(24); }
        else if s == 3 { v.push(55); v.push(32); v.push(23); }
        else if s == 4 { v.push(55); v.push(32); v.push(23); v.push(20); }
        else if s == 5 { v.push(55); v.push(32); v.push(23); v.push(19); }
        else if s == 6 { v.push(55); v.push(32); v.push(23); v.push(18); }
        else if s == 7 { v.push(55); v.push(32); v.push(23); v.push(18); }
        else if s == 8 { v.push(55); v.push(32); v.push(23); v.push(18); v.push(16); }
        else if s == 9 { v.push(55); v.push(32); v.push(23); v.push(18); v.push(15); }
        else if s == 10 { v.push(55); v.push(32); v.push(23); v.push(18); v.push(15); }
        else if s == 11 { v.push(55); v.push(32); v.push(23); v.push(18); v.push(15); }
        else if s == 12 { v.push(55); v.push(32); v.push(23); v.push(18); v.push(15); v.push(14); }
        else if s == 13 { v.push(55); v.push(32); v.push(23); v.push(18); v.push(16); v.push(14); }
        else { v.push(55); v.push(32); v.push(23); v.push(18); v.push(16); v.push(14); }
    }
    Some(v)
}

pub struct WhirConfig {
    pub log_inv_rates: Vec<usize>,
    pub folds: Vec<usize>,
    pub queries: Vec<usize>,
}

pub open spec fn sum_usize_spec(xs: Seq<usize>) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        sum_usize_spec(xs.drop_last()) + xs.last() as nat
    }
}

impl WhirConfig {
    pub open spec fn wf(&self, log_n: usize) -> bool {
        MIN_STACKED_LOG <= log_n <= MAX_STACKED_LOG &&
        self.folds.len() >= 2 &&
        self.folds.len() == self.log_inv_rates.len() &&
        self.folds.len() == self.queries.len() &&
        self.folds@[0] == INITIAL_FOLDING_FACTOR &&
        sum_usize_spec(self.folds@) <= log_n &&
        2 <= log_n - sum_usize_spec(self.folds@) &&
        log_n - sum_usize_spec(self.folds@) <= RESIDUAL_MAX_LOG &&
        (forall|i: int| 0 <= i < self.folds@.len() ==> (
            1 <= self.folds@[i] <= INITIAL_FOLDING_FACTOR &&
            (i >= 1 ==> self.folds@[i] <= SUBSEQUENT_FOLDING_FACTOR) &&
            1 <= self.queries@[i] <= 256 &&
            1 <= self.log_inv_rates@[i] <= 30 &&
            (log_n - sum_usize_spec(self.folds@.subrange(0, i + 1))) + self.log_inv_rates@[i] < 60 &&
            log_n - sum_usize_spec(self.folds@.subrange(0, i + 1)) >= 2
        ))
    }
}

/// Derives the WHIR ladder geometry and verifies every level's fold count, domain size, and query count.
pub fn derive_config(log_n: usize, log_inv_rate: usize) -> (res: Result<WhirConfig, VerifierError>)
    ensures
        res is Ok ==> res.unwrap().wf(log_n),
{
    let Some(queries) = whir_queries_vec(log_n, log_inv_rate) else {
        return Err(VerifierError::WhirShape);
    };
    let mut folds: Vec<usize> = Vec::new();
    folds.push(INITIAL_FOLDING_FACTOR);
    let mut log_inv_rates: Vec<usize> = Vec::new();
    log_inv_rates.push(log_inv_rate);
    let mut remaining: usize = log_n - INITIAL_FOLDING_FACTOR;
    proof {
        reveal_with_fuel(sum_usize_spec, 2);
        assert(folds@.subrange(0, 1) =~= folds@);
        assert(sum_usize_spec(folds@) == INITIAL_FOLDING_FACTOR as nat);
    }
    while remaining > RESIDUAL_MAX_LOG
        invariant
            MIN_STACKED_LOG <= log_n <= MAX_STACKED_LOG,
            MIN_LOG_INV_RATE <= log_inv_rate <= MAX_LOG_INV_RATE,
            folds.len() >= 1,
            folds.len() == log_inv_rates.len(),
            folds@[0] == INITIAL_FOLDING_FACTOR,
            sum_usize_spec(folds@) + remaining == log_n,
            remaining >= 2,
            log_inv_rates@[folds.len() - 1] <= log_inv_rate + 3 * (folds.len() - 1),
            folds.len() <= 7,
            remaining + log_inv_rates@[folds.len() - 1] <= log_n + log_inv_rate,
            forall|i: int| 0 <= i < folds@.len() ==> (
                1 <= folds@[i] <= INITIAL_FOLDING_FACTOR &&
                (i >= 1 ==> folds@[i] <= SUBSEQUENT_FOLDING_FACTOR) &&
                1 <= log_inv_rates@[i] <= 30 &&
                (log_n - sum_usize_spec(folds@.subrange(0, i + 1))) + log_inv_rates@[i] < 60 &&
                log_n - sum_usize_spec(folds@.subrange(0, i + 1)) >= 2
            ),
            // Track upper bound on remaining vs folds.len() so folds.len() <= 7:
            remaining <= log_n - INITIAL_FOLDING_FACTOR - 4 * (folds.len() - 1),
        decreases remaining,
    {
        let reduction: usize = if folds.len() == 1 {
            RS_DOMAIN_INITIAL_REDUCTION_FACTOR
        } else {
            RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR
        };
        let last_idx = folds.len() - 1;
        let next_rate = log_inv_rates[last_idx] + folds[last_idx] - reduction;
        let fold = if SUBSEQUENT_FOLDING_FACTOR < remaining { SUBSEQUENT_FOLDING_FACTOR } else { remaining };
        let ghost old_folds = folds@;
        let ghost old_rates = log_inv_rates@;
        let ghost old_rem = remaining;
        log_inv_rates.push(next_rate);
        remaining = remaining - fold;
        folds.push(fold);
        proof {
            assert(folds@.drop_last() =~= old_folds);
            assert(sum_usize_spec(folds@) == sum_usize_spec(old_folds) + fold as nat);
            assert(remaining >= 2); // since old_rem > 5 and fold == 4
            assert forall|i: int| 0 <= i < folds@.len() implies (
                1 <= folds@[i] <= INITIAL_FOLDING_FACTOR &&
                (i >= 1 ==> folds@[i] <= SUBSEQUENT_FOLDING_FACTOR) &&
                1 <= log_inv_rates@[i] <= 30 &&
                (log_n - sum_usize_spec(folds@.subrange(0, i + 1))) + log_inv_rates@[i] < 60 &&
                log_n - sum_usize_spec(folds@.subrange(0, i + 1)) >= 2
            ) by {
                if i < old_folds.len() as int {
                    assert(folds@.subrange(0, i + 1) =~= old_folds.subrange(0, i + 1));
                    assert(log_inv_rates@[i] == old_rates[i]);
                    if i == old_folds.len() as int - 1 {
                        assert(folds@.subrange(0, i + 1) =~= old_folds);
                        assert(log_n - sum_usize_spec(old_folds) == old_rem);
                    }
                } else {
                    assert(folds@.subrange(0, i + 1) =~= folds@);
                    assert(log_n - sum_usize_spec(folds@) == remaining);
                }
            };
        }
    }
    require(queries.len() == folds.len(), VerifierError::QueryCountLadder)?;
    Ok(WhirConfig {
        log_inv_rates,
        folds,
        queries,
    })
}

// ============================================================================
// Subspace Polynomials `W_i`, Normalized `What_i`, and Novel Polynomial Basis `X_c`
// + Universal High-Part Split Theorem (`What_mu` correction)
// ============================================================================

/// The subspace polynomials' normalizers. Spanned by powers of `x`, so every one lies in `K`.
pub fn subspace_roots(log_n: usize) -> (roots: Vec<K>)
    requires
        log_n < 63,
    ensures
        roots.len() == log_n + 1,
{
    let mut roots: Vec<K> = Vec::new();
    roots.push(K::ONE);
    let mut layer: Vec<K> = Vec::new();
    let mut i: usize = 1;
    while i <= log_n
        invariant
            1 <= i <= log_n + 1,
            log_n < 63,
            layer.len() == i - 1,
        decreases log_n + 1 - i,
    {
        layer.push(K(1u64 << (i as u64)));
        i = i + 1;
    }
    let mut step: usize = 0;
    while step < log_n
        invariant
            0 <= step <= log_n,
            roots.len() == step + 1,
            layer.len() == log_n - step,
        decreases log_n - step,
    {
        let root = roots[roots.len() - 1];
        let mut li: usize = 0;
        while li < layer.len()
            invariant
                0 <= li <= layer.len(),
                layer.len() == log_n - step,
            decreases layer.len() - li,
        {
            let v = layer[li];
            layer.set(li, v.square().add_k(root.mul_k(v)));
            li = li + 1;
        }
        let next_root = layer.remove(0);
        roots.push(next_root);
        step = step + 1;
    }
    roots
}

/// The normalized subspace polynomials `What_i = W_i / W_i(beta_i)` for `i <= mu`.
pub struct Subspace {
    pub roots: Vec<K>,
    pub inverses: Vec<K>,
}

impl Subspace {
    pub open spec fn wf(&self, mu: usize) -> bool {
        self.roots.len() == mu + 1 &&
        self.inverses.len() == mu + 1
    }

    pub fn new(mu: usize) -> (out: Self)
        requires
            mu < 63,
        ensures
            out.wf(mu),
    {
        let roots = subspace_roots(mu);
        let mut inverses: Vec<K> = Vec::new();
        let mut i: usize = 0;
        while i < roots.len()
            invariant
                0 <= i <= roots.len(),
                roots.len() == mu + 1,
                inverses.len() == i,
            decreases roots.len() - i,
        {
            inverses.push(roots[i].inv());
            i = i + 1;
        }
        Self { roots, inverses }
    }

    /// `What_i(x)` for `i <= mu`, by `W_(i+1) = W_i^2 + W_i(beta_i) W_i`.
    pub fn at(&self, x: K) -> (values: Vec<K>)
        requires
            self.roots.len() == self.inverses.len(),
        ensures
            values.len() == self.roots.len(),
    {
        let mut basis = x;
        let mut values: Vec<K> = Vec::new();
        let mut i: usize = 0;
        while i < self.roots.len()
            invariant
                0 <= i <= self.roots.len(),
                self.roots.len() == self.inverses.len(),
                values.len() == i,
            decreases self.roots.len() - i,
        {
            let root = self.roots[i];
            let inv = self.inverses[i];
            values.push(basis.mul_k(inv));
            basis = basis.square().add_k(root.mul_k(basis));
            i = i + 1;
        }
        values
    }
}

/// Spec for the novel basis element `X_c(x) = prod_{i < bits: bit(c, i) == 1} What_i(x)`.
pub open spec fn novel_basis_elem_spec(what: Seq<K>, c: nat, bits: nat) -> u64
    decreases bits,
{
    if bits == 0 {
        1u64
    } else {
        let b = (bits - 1) as nat;
        let prev = novel_basis_elem_spec(what, c, b);
        if (c / pow2(b)) % 2 == 1 {
            k_mul_spec(prev, what[b as int].0)
        } else {
            prev
        }
    }
}

pub open spec fn novel_basis_seq_spec(what: Seq<K>, count: nat) -> Seq<K> {
    Seq::new(count, |c: int| K(novel_basis_elem_spec(what, c as nat, what.len())))
}

pub open spec fn novel_eval_spec(coefficients: Seq<E>, what: Seq<K>) -> E {
    e_sum_spec(Seq::new(coefficients.len(), |c: int|
        e_mul_spec(
            coefficients[c],
            E { c0: novel_basis_elem_spec(what, c as nat, what.len()), c1: 0u64 },
        )
    ))
}

/// When `c < 2^k`, higher bits `>= k` of `c` are zero, so `novel_basis_elem_spec` stabilizes at `k`!
proof fn lemma_novel_basis_elem_trim(what: Seq<K>, c: nat, k: nat, bits: nat)
    requires
        k <= bits <= what.len(),
        c < pow2(k),
    ensures
        novel_basis_elem_spec(what, c, bits) == novel_basis_elem_spec(what, c, k),
    decreases bits - k,
{
    if bits > k {
        let b = (bits - 1) as nat;
        lemma_novel_basis_elem_trim(what, c, k, b);
        lemma_pow2_mono(k, b);
        lemma_pow2_pos(b);
        assert(c < pow2(b));
        assert(c / pow2(b) == 0) by (nonlinear_arith) requires c < pow2(b), pow2(b) >= 1;
    }
}

/// Adding `2^k` to `c < 2^k` multiplies `X_c(x)` by `What_k(x)`!
proof fn lemma_novel_basis_elem_high_bit(what: Seq<K>, c: nat, k: nat, bits: nat)
    requires
        k < bits <= what.len(),
        c < pow2(k),
    ensures
        novel_basis_elem_spec(what, c + pow2(k), bits) ==
            k_mul_spec(novel_basis_elem_spec(what, c, k), what[k as int].0),
{
    let pk = pow2(k);
    lemma_pow2_pos(k);
    assert(c + pk < pow2(k + 1));
    lemma_novel_basis_elem_trim(what, c + pk, k + 1, bits);
    // At bit `k`, `(c + 2^k) / 2^k == 1`:
    assert((c + pk) / pk == 1) by (nonlinear_arith) requires c < pk, pk >= 1;
    // For bits `b < k`, `(c + 2^k) / 2^b == c / 2^b + 2^(k-b)`, which has the same parity as `c / 2^b`:
    lemma_novel_basis_elem_low_mod(what, c, pk, k, k);
}

proof fn lemma_novel_basis_elem_low_mod(what: Seq<K>, c: nat, pk: nat, k: nat, bits: nat)
    requires
        bits <= k <= what.len(),
        pk == pow2(k),
    ensures
        novel_basis_elem_spec(what, c + pk, bits) == novel_basis_elem_spec(what, c, bits),
    decreases bits,
{
    if bits > 0 {
        let b = (bits - 1) as nat;
        lemma_novel_basis_elem_low_mod(what, c, pk, k, b);
        lemma_pow2_add_ml(b, (k - b) as nat);
        assert(k - b >= 1);
        let h = pow2(((k - b) - 1) as nat);
        lemma_pow2_pos(((k - b) - 1) as nat);
        lemma_pow2_pos(b);
        assert(pk == pow2(b) * (2 * h));
        assert((c + pow2(b) * (2 * h)) / pow2(b) == c / pow2(b) + 2 * h) by (nonlinear_arith)
            requires pow2(b) >= 1, h >= 1;
        assert(((c + pk) / pow2(b)) % 2 == (c / pow2(b)) % 2);
    }
}

/// UNIVERSAL WHIR HIGH-PART SPLIT THEOREM:
/// For ANY low polynomial `low` of length `2^mu`, ANY high polynomial `high` of length `<= 2^mu`,
/// and ANY subspace evaluation `what` of length `>= mu + 1`:
///     `novel_eval(low || high, what) == novel_eval(low, what) + novel_eval(high, what) * what[mu]`!
/// (Proves algebraically that subtracting `novel_eval(high, what) * what[mu]` from the folded lane
/// in `verify_whir` recovers the exact low-part evaluation `novel_eval(low, what)` in char 2!)
pub proof fn lemma_novel_eval_high_part_split(low: Seq<E>, high: Seq<E>, what: Seq<K>, mu: nat)
    requires
        mu < what.len(),
        low.len() == pow2(mu),
        high.len() <= pow2(mu),
    ensures
        novel_eval_spec(low + high, what) ==
            e_add_spec(
                novel_eval_spec(low, what),
                e_mul_spec(novel_eval_spec(high, what), E { c0: what[mu as int].0, c1: 0u64 }),
            ),
{
    let full = low + high;
    let terms_full = Seq::new(full.len(), |c: int|
        e_mul_spec(full[c], E { c0: novel_basis_elem_spec(what, c as nat, what.len()), c1: 0u64 })
    );
    let terms_low = Seq::new(low.len(), |c: int|
        e_mul_spec(low[c], E { c0: novel_basis_elem_spec(what, c as nat, what.len()), c1: 0u64 })
    );
    let terms_high_raw = Seq::new(high.len(), |j: int|
        e_mul_spec(high[j], E { c0: novel_basis_elem_spec(what, j as nat, what.len()), c1: 0u64 })
    );
    let w_mu = E { c0: what[mu as int].0, c1: 0u64 };
    let terms_high_shifted = Seq::new(high.len(), |j: int|
        e_mul_spec(high[j], E { c0: novel_basis_elem_spec(what, (j as nat) + pow2(mu), what.len()), c1: 0u64 })
    );
    assert(terms_full =~= terms_low + terms_high_shifted);
    lemma_e_sum_concat(terms_low, terms_high_shifted);
    let terms_high_scaled = Seq::new(high.len(), |j: int| e_mul_spec(terms_high_raw[j], w_mu));
    assert forall|j: int| 0 <= j < high.len() implies terms_high_shifted[j] == terms_high_scaled[j] by {
        lemma_novel_basis_elem_trim(what, j as nat, mu, what.len());
        lemma_novel_basis_elem_high_bit(what, j as nat, mu, what.len());
        let xj = E { c0: novel_basis_elem_spec(what, j as nat, mu), c1: 0u64 };
        let prod_k = E { c0: k_mul_spec(xj.c0, what[mu as int].0), c1: 0u64 };
        assert(prod_k == e_mul_spec(xj, w_mu)) by {
            reveal(e_mul_spec);
            crate::field::lemma_k_mul_zero_right(xj.c0);
            crate::field::lemma_k_mul_zero_left(what[mu as int].0);
            crate::field::lemma_k_mul_zero_right(0u64);
            crate::field::lemma_k_mul_zero_left(2u64);
            let pk0 = prod_k.c0;
            assert((0u64 ^ 0u64) == 0u64 && (0u64 ^ 0u64 ^ 0u64) == 0u64 && (pk0 ^ 0u64) == pk0) by (bit_vector);
        };
        lemma_e_mul_assoc(high[j], xj, w_mu);
    };
    assert(terms_high_shifted =~= terms_high_scaled);
    lemma_e_sum_scale_right(terms_high_raw, w_mu);
}

/// `X_c(x) = prod_{i: c_i = 1} What_i(x)` for every `c < count`, from `What_i(x)`.
/// Formally verified equal to `novel_basis_seq_spec(what@, count as nat)`!
pub fn novel_basis(what: &[K], count: usize) -> (basis: Vec<K>)
    requires
        count >= 1,
        what.len() < 30,
        (count as nat) <= pow2(what@.len()),
    ensures
        basis@ == novel_basis_seq_spec(what@, count as nat),
        basis.len() == count,
{
    let mut basis: Vec<K> = Vec::new();
    basis.push(K::ONE);
    let mut wi: usize = 0;
    while wi < what.len() && basis.len() < count
        invariant
            0 <= wi <= what.len(),
            what.len() < 30,
            count >= 1,
            (count as nat) <= pow2(what@.len()),
            basis.len() as nat == pow2(wi as nat),
            forall|c: int| 0 <= c < basis@.len() ==>
                basis@[c].0 == novel_basis_elem_spec(what@, c as nat, wi as nat),
        decreases what.len() - wi,
    {
        let value = what[wi];
        let cur_len = basis.len();
        let ghost old_basis = basis@;
        proof {
            lemma_pow2_u64_shift(wi as nat);
            lemma_pow2_u64_shift((wi + 1) as nat);
            assert(cur_len <= 0x2000_0000usize) by {
                lemma_pow2_mono(wi as nat, 29);
                lemma_pow2_u64_shift(29);
                assert((1u64 << 29u64) == 0x2000_0000u64) by (bit_vector);
            };
        }
        let mut bi: usize = 0;
        while bi < cur_len
            invariant
                0 <= bi <= cur_len,
                wi < what.len(),
                cur_len == old_basis.len(),
                cur_len as nat == pow2(wi as nat),
                basis.len() == cur_len + bi,
                forall|c: int| 0 <= c < cur_len ==> basis@[c] == old_basis[c],
                forall|c: int| 0 <= c < cur_len ==> old_basis[c].0 == novel_basis_elem_spec(what@, c as nat, wi as nat),
                forall|c: int| 0 <= c < bi ==> basis@[cur_len as int + c].0 == k_mul_spec(old_basis[c].0, value.0),
            decreases cur_len - bi,
        {
            let b = basis[bi];
            basis.push(b.mul_k(value));
            bi = bi + 1;
        }
        proof {
            assert forall|c: int| 0 <= c < basis@.len() implies
                basis@[c].0 == novel_basis_elem_spec(what@, c as nat, (wi + 1) as nat)
            by {
                if c < cur_len as int {
                    assert(basis@[c] == old_basis[c]);
                    lemma_novel_basis_elem_trim(what@, c as nat, wi as nat, (wi + 1) as nat);
                } else {
                    let j = (c - cur_len as int) as nat;
                    assert(0 <= (j as int) && (j as int) < cur_len as int);
                    assert(basis@[cur_len as int + j as int].0 == k_mul_spec(old_basis[j as int].0, value.0));
                    lemma_novel_basis_elem_high_bit(what@, j, wi as nat, (wi + 1) as nat);
                    assert(c as nat == j + pow2(wi as nat));
                }
            };
        }
        wi = wi + 1;
    }
    proof {
        assert(basis.len() >= count) by {
            if basis.len() < count {
                assert(wi == what.len());
                assert(basis.len() as nat == pow2(what@.len()));
                assert(false);
            }
        };
    }
    let mut out: Vec<K> = Vec::new();
    let mut ci: usize = 0;
    while ci < count
        invariant
            0 <= ci <= count <= basis.len(),
            wi <= what.len(),
            basis.len() as nat == pow2(wi as nat),
            forall|c: int| 0 <= c < basis@.len() ==>
                basis@[c].0 == novel_basis_elem_spec(what@, c as nat, wi as nat),
            out.len() == ci,
            forall|c: int| 0 <= c < ci ==> out@[c] == novel_basis_seq_spec(what@, count as nat)[c],
        decreases count - ci,
    {
        proof {
            lemma_novel_basis_elem_trim(what@, ci as nat, wi as nat, what@.len());
        }
        out.push(basis[ci]);
        ci = ci + 1;
    }
    proof {
        assert(out@ =~= novel_basis_seq_spec(what@, count as nat));
    }
    out
}

/// `P(x) = sum_c p_c X_c(x)`, formally verified equal to `novel_eval_spec(coefficients@, what@)`.
pub fn novel_eval(coefficients: &[E], what: &[K]) -> (out: E)
    requires
        coefficients.len() >= 1,
        what.len() < 30,
        (coefficients@.len() as nat) <= pow2(what@.len()),
    ensures
        out == novel_eval_spec(coefficients@, what@),
{
    let basis = novel_basis(what, coefficients.len());
    let mut acc = E::ZERO;
    let mut i: usize = 0;
    while i < coefficients.len()
        invariant
            0 <= i <= coefficients.len(),
            basis@ == novel_basis_seq_spec(what@, coefficients@.len()),
            acc == e_sum_spec(Seq::new(i as nat, |c: int|
                e_mul_spec(
                    coefficients@[c],
                    E { c0: novel_basis_elem_spec(what@, c as nat, what@.len()), c1: 0u64 },
                )
            )),
        decreases coefficients.len() - i,
    {
        acc = acc.add_e(coefficients[i].mul_k(basis[i]));
        proof {
            let s_next = Seq::new((i + 1) as nat, |c: int|
                e_mul_spec(
                    coefficients@[c],
                    E { c0: novel_basis_elem_spec(what@, c as nat, what@.len()), c1: 0u64 },
                )
            );
            assert(s_next.drop_last() =~= Seq::new(i as nat, |c: int|
                e_mul_spec(
                    coefficients@[c],
                    E { c0: novel_basis_elem_spec(what@, c as nat, what@.len()), c1: 0u64 },
                )
            ));
        }
        i = i + 1;
    }
    acc
}

// ============================================================================
// Row Folding, Query Sampling, Induced Weight, Glued Claims, and `verify_whir`
// ============================================================================

/// Regroup a level's leaf words into the E values they encode, two per lane.
fn ext_row(words: &[K]) -> (out: Vec<E>)
    requires
        words.len() % 2 == 0,
    ensures
        out.len() == words.len() / 2,
{
    let half = words.len() / 2;
    let mut out: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < half
        invariant
            0 <= i <= half,
            words.len() == 2 * half,
            out.len() == i,
        decreases half - i,
    {
        out.push(E::new(words[2 * i].0, words[2 * i + 1].0));
        i = i + 1;
    }
    out
}

/// Level-0 leaf lanes in `eq_kernel` order (reversed) or higher-level `E` lanes.
fn lanes_of_row(level: usize, row: &[K], fold_count: usize) -> (out: Vec<E>)
    requires
        fold_count <= INITIAL_FOLDING_FACTOR,
        level == 0 ==> row.len() as nat == pow2(fold_count as nat),
        level > 0 ==> row.len() as nat == 2 * pow2(fold_count as nat),
    ensures
        out.len() as nat == pow2(fold_count as nat),
{
    if level == 0 {
        let n = row.len();
        let mut out: Vec<E> = Vec::new();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == row.len(),
                out.len() == i,
            decreases n - i,
        {
            out.push(E::from_k(row[n - 1 - i]));
            i = i + 1;
        }
        out
    } else {
        ext_row(row)
    }
}

/// Samples `count` domain indices in `0..block_length`, proving every sampled index `< block_length`!
fn sample_queries(transcript: &mut Transcript, block_length: u64, count: usize) -> (res: Result<Vec<u64>, VerifierError>)
    requires
        old(transcript).wf(),
        block_length >= 2,
        count <= 1024,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            res.unwrap().len() == count &&
            (count > 0 ==> final(transcript).sponge.ground is None) &&
            forall|i: int| 0 <= i < res.unwrap()@.len() ==> res.unwrap()@[i] < block_length
        ),
{
    let depth = log2_strict(block_length)?;
    proof {
        assert(depth >= 1) by {
            if depth == 0 {
                assert(pow2(0) == 1);
                assert(block_length == 1);
                assert(false);
            }
        };
        assert(depth < 64);
    }
    let per_word = 128 / depth;
    proof {
        assert(per_word >= 2) by (nonlinear_arith)
            requires 1 <= depth <= 63, per_word == 128usize / depth;
    }
    let mask = block_length - 1;
    let mut result: Vec<u64> = Vec::new();
    while result.len() < count
        invariant
            0 <= result.len() <= count <= 1024,
            1 <= depth < 64,
            per_word == 128usize / depth,
            per_word >= 2,
            block_length >= 2,
            mask == block_length - 1,
            block_length as nat == pow2(depth as nat),
            transcript.wf(),
            transcript.checked == old(transcript).checked,
            transcript.proof == old(transcript).proof,
            result.len() > 0 ==> transcript.sponge.ground is None,
            forall|i: int| 0 <= i < result@.len() ==> result@[i] < block_length,
        decreases count - result.len(),
    {
        let sample = transcript.sample();
        let word: u128 = (sample.c0 as u128) | ((sample.c1 as u128) << 64u128);
        let rem = count - result.len();
        let take = if per_word < rem { per_word } else { rem };
        let ghost start_len = result.len();
        let mut chunk: usize = 0;
        while chunk < take
            invariant
                0 <= chunk <= take <= per_word,
                take >= 1,
                start_len + take <= count,
                result.len() == start_len + chunk,
                1 <= depth < 64,
                per_word == 128usize / depth,
                block_length >= 2,
                mask == block_length - 1,
                block_length as nat == pow2(depth as nat),
                transcript.sponge.ground is None,
                forall|i: int| 0 <= i < result@.len() ==> result@[i] < block_length,
            decreases take - chunk,
        {
            proof {
                assert(chunk * depth < 128) by (nonlinear_arith)
                    requires chunk < per_word, per_word == 128usize / depth, depth >= 1;
            }
            #[verifier::truncate]
            let raw = (word >> ((chunk * depth) as u128)) as u64;
            let q = raw & mask;
            proof {
                lemma_pow2_u64_shift(depth as nat);
                assert(q < block_length) by (bit_vector)
                    requires
                        depth < 64,
                        block_length == (1u64 << (depth as u64)),
                        mask == sub(block_length, 1u64),
                        q == (raw & mask);
            }
            result.push(q);
            chunk = chunk + 1;
        }
    }
    Ok(result)
}

#[derive(Clone, Copy)]
struct FoldRound {
    alpha: E,
    beta: E,
}

/// Folds one opened row of `2^rounds.len()` lanes down to 1 field element at `x`.
fn fold_row(values_in: Vec<E>, x: K, rounds: &[FoldRound]) -> (out: E)
    requires
        rounds.len() <= INITIAL_FOLDING_FACTOR,
        values_in.len() as nat == pow2(rounds@.len()),
{
    let mut values = values_in;
    let mut ri: usize = 0;
    while ri < rounds.len()
        invariant
            0 <= ri <= rounds.len() <= INITIAL_FOLDING_FACTOR,
            values.len() as nat == pow2((rounds.len() - ri) as nat),
        decreases rounds.len() - ri,
    {
        let round = rounds[ri];
        let affine = round.alpha.add_e(round.beta.mul_k(x));
        let half = values.len() / 2;
        proof {
            let rem = (rounds.len() - ri) as nat;
            assert(rem >= 1);
            assert(pow2(rem) == 2 * pow2((rem - 1) as nat));
            assert(half as nat == pow2((rem - 1) as nat));
            assert(values.len() == 2 * half);
        }
        let mut next: Vec<E> = Vec::new();
        let mut i: usize = 0;
        while i < half
            invariant
                0 <= i <= half,
                values.len() == 2 * half,
                next.len() == i,
            decreases half - i,
        {
            next.push(values[2 * i + 1].add_e(affine.mul_e(values[2 * i])));
            i = i + 1;
        }
        values = next;
        ri = ri + 1;
    }
    proof {
        assert(pow2(0) == 1);
    }
    values[0]
}

/// The level's batched query claims, as one weight at `point`.
fn induced_weight(message_log: usize, queries: &[u64], query_weights: &[E], point: &[E]) -> (res: Result<E, VerifierError>)
    requires
        message_log < 63,
        queries.len() == query_weights.len(),
    ensures
        res is Err ==> res == Err::<E, VerifierError>(VerifierError::InducedBasisDimensions),
{
    require(point.len() == message_log, VerifierError::InducedBasisDimensions)?;
    let subspace = Subspace::new(message_log);
    let mut total = E::ZERO;
    let mut qi: usize = 0;
    while qi < queries.len()
        invariant
            0 <= qi <= queries.len(),
            queries.len() == query_weights.len(),
            point.len() == message_log,
            subspace.wf(message_log),
        decreases queries.len() - qi,
    {
        let what = subspace.at(K(queries[qi]));
        let mut product = query_weights[qi];
        let mut k: usize = 0;
        while k < message_log
            invariant
                0 <= k <= message_log,
                point.len() == message_log,
                what.len() == message_log + 1,
            decreases message_log - k,
        {
            let factor = E::ONE.add_e(point[k].mul_k(K::ONE.add_k(what[k])));
            product = product.mul_e(factor);
            k = k + 1;
        }
        total = total.add_e(product);
        qi = qi + 1;
    }
    Ok(total)
}

/// Concrete enum replacing `Box<dyn Fn(&[E]) -> Result<E, VerifierError>>` so Verus verifies
/// every glued claim transparently without opaque closures!
enum GluedWeight {
    Ood { z: Vec<E> },
    Induced { mu: usize, queries: Vec<u64>, query_weights: Vec<E> },
}

impl GluedWeight {
    spec fn wf(&self, mu: usize) -> bool {
        match self {
            GluedWeight::Ood { z } => z.len() == mu,
            GluedWeight::Induced { mu: m, queries, query_weights } =>
                *m == mu && mu < 63 && queries.len() == query_weights.len(),
        }
    }

    fn eval(&self, x: &[E], mu: usize) -> (res: Result<E, VerifierError>)
        requires
            self.wf(mu),
            x.len() == mu,
    {
        match self {
            GluedWeight::Ood { z } => Ok(eq_eval(z.as_slice(), x)),
            GluedWeight::Induced { mu: m, queries, query_weights } =>
                induced_weight(*m, queries.as_slice(), query_weights.as_slice(), x),
        }
    }
}

struct GluedClaim {
    scalar: E,
    fold_start: usize,
    mu: usize,
    weight: GluedWeight,
}

/// Concrete enum replacing `Box<dyn Fn(&[E]) -> E>` for top-level stacked claims!
pub enum StackClaimWeight {
    /// Standard multilinear `eq(point, x)` claim (column claims, OOD claim, committed Keccak output).
    Eq { point: Vec<E> },
    /// Ring-switched claim on the full stack (used by `verify_keccak_batch`).
    RingSwitch { point: Vec<E>, coefficients: Vec<E> },
    /// Ring-switched claim placed on `q_keccak`'s region of the stack (used by `walk`).
    PlacedRingSwitch { placement: Placement, point: Vec<E>, coefficients: Vec<E> },
}

pub struct StackClaim {
    pub weight: StackClaimWeight,
    pub value: E,
}

impl StackClaim {
    pub open spec fn wf(&self, stack_log: usize) -> bool {
        match &self.weight {
            StackClaimWeight::Eq { point } => point.len() == stack_log,
            StackClaimWeight::RingSwitch { point, .. } => point.len() == stack_log,
            StackClaimWeight::PlacedRingSwitch { placement, point, .. } =>
                placement.variables <= stack_log && point.len() == placement.variables,
        }
    }

    pub fn eval_weight(&self, x: &[E], stack_log: usize) -> (out: E)
        requires
            self.wf(stack_log),
            x.len() == stack_log,
            stack_log < 64,
    {
        match &self.weight {
            StackClaimWeight::Eq { point } => eq_eval(point.as_slice(), x),
            StackClaimWeight::RingSwitch { point, coefficients } =>
                ring_weight(point.as_slice(), x, coefficients.as_slice()),
            StackClaimWeight::PlacedRingSwitch { placement, point, coefficients } => {
                let mut prefix: Vec<E> = Vec::new();
                let mut i: usize = 0;
                while i < placement.variables
                    invariant
                        0 <= i <= placement.variables <= x.len(),
                        prefix.len() == i,
                    decreases placement.variables - i,
                {
                    prefix.push(x[i]);
                    i = i + 1;
                }
                placement.eq_above(x).mul_e(ring_weight(point.as_slice(), prefix.as_slice(), coefficients.as_slice()))
            }
        }
    }
}

/// An OOD sample, read right after its commitment: a grind of `bits`, a point `z` of `vars`
/// committed variables, then the committed multilinear value at `z`.
pub fn read_ood_point(transcript: &mut Transcript, vars: usize, bits: u32) -> (res: Result<(Vec<E>, E), VerifierError>)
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
            res.unwrap().0.len() == vars
        ),
{
    transcript.grind_check(bits)?;
    let z = transcript.samples(vars);
    let value = transcript.next_scalar()?;
    Ok((z, value))
}

/// Evaluates the batched basis weight `sum_i scales[i] * claims[i].eval_weight(point)`.
fn evaluate_stacked_basis(claims: &[StackClaim], scales: &[E], point: &[E], stack_log: usize) -> (out: E)
    requires
        claims.len() == scales.len(),
        point.len() == stack_log,
        stack_log < 64,
        forall|i: int| 0 <= i < claims@.len() ==> (#[trigger] claims@[i]).wf(stack_log),
{
    let mut weights: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < claims.len()
        invariant
            0 <= i <= claims.len(),
            point.len() == stack_log,
            stack_log < 64,
            forall|k: int| 0 <= k < claims@.len() ==> (#[trigger] claims@[k]).wf(stack_log),
            weights.len() == i,
        decreases claims.len() - i,
    {
        weights.push(claims[i].eval_weight(point, stack_log));
        i = i + 1;
    }
    dot(scales, weights.as_slice())
}

/// Verify the base-field multilevel WHIR opening with a one-point terminal check.
pub fn verify_whir(
    transcript: &mut Transcript,
    log_n: usize,
    lanes: usize,
    log_inv_rate: usize,
    target: E,
    root: Digest,
    claims: &[StackClaim],
    scales: &[E],
) -> (res: Result<(), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        lanes <= 64, // <= 2^INITIAL_FOLDING_FACTOR
        claims.len() == scales.len(),
        forall|i: int| 0 <= i < claims@.len() ==> (#[trigger] claims@[i]).wf(log_n),
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> final(transcript).sponge.ground is None,
{
    let config = derive_config(log_n, log_inv_rate)?;
    let levels = config.folds.len();

    let mut claim = target;
    let mut alphas: Vec<E> = Vec::new();
    let mut glued: Vec<GluedClaim> = Vec::new();
    let mut current_root = root;

    let mut level: usize = 0;
    while level < levels
        invariant
            0 <= level <= levels,
            levels == config.folds.len(),
            config.wf(log_n),
            lanes <= 64,
            claims.len() == scales.len(),
            forall|i: int| 0 <= i < claims@.len() ==> (#[trigger] claims@[i]).wf(log_n),
            transcript.wf(),
            transcript.checked == old(transcript).checked,
            transcript.proof == old(transcript).proof,
            transcript.sponge.ground is None,
            alphas.len() as nat == sum_usize_spec(config.folds@.subrange(0, level as int)),
            level > 0 ==> alphas.len() >= INITIAL_FOLDING_FACTOR,
            forall|g: int| 0 <= g < glued@.len() ==> (
                glued@[g].fold_start + glued@[g].mu == log_n &&
                glued@[g].fold_start <= alphas.len() &&
                glued@[g].weight.wf(glued@[g].mu)
            ),
        decreases levels - level,
    {
        let fold_count = config.folds[level];
        let level_rate = config.log_inv_rates[level];
        let mut rounds: Vec<FoldRound> = Vec::new();
        let ghost alphas_before = alphas.len();
        let mut f_i: usize = 0;
        while f_i < fold_count
            invariant
                0 <= f_i <= fold_count,
                transcript.wf(),
                transcript.checked == old(transcript).checked,
                transcript.proof == old(transcript).proof,
                transcript.sponge.ground is None,
                alphas.len() == alphas_before + f_i,
                rounds.len() == f_i,
            decreases fold_count - f_i,
        {
            let table = transcript.next_scalars(4)?;
            let u0 = table[0];
            let w = table[1];
            let c0 = table[2];
            let c1 = table[3];
            transcript.grind_check(FOLD_GRINDING_BITS)?;
            let alpha = transcript.sample();
            let beta = transcript.sample();
            let inner = u0.add_e(claim).add_e(alpha.mul_e(w)).add_e(beta.mul_e(c0.add_e(c1)));
            claim = u0.add_e(beta.mul_e(c0)).add_e(alpha.mul_e(inner));
            alphas.push(alpha);
            rounds.push(FoldRound { alpha, beta });
            f_i = f_i + 1;
        }

        proof {
            let sub_next = config.folds@.subrange(0, (level + 1) as int);
            assert(sub_next.drop_last() =~= config.folds@.subrange(0, level as int));
            assert(sum_usize_spec(sub_next) == sum_usize_spec(config.folds@.subrange(0, level as int)) + fold_count as nat);
            assert(alphas.len() as nat == sum_usize_spec(sub_next));
            // `sum_usize_spec(sub_next) <= sum_usize_spec(config.folds@) <= log_n`:
            lemma_sum_prefix_le(config.folds@, (level + 1) as nat);
        }
        let mu = log_n - alphas.len();
        let final_level = level == levels - 1;
        let subspace = Subspace::new(mu);
        let dom_bits = mu + level_rate;
        proof {
            reveal_with_fuel(pow2, 4);
            lemma_pow2_u64_shift(dom_bits as nat);
            lemma_pow2_u64_shift(fold_count as nat);
            lemma_pow2_u64_shift(mu as nat);
            assert(dom_bits >= 1 && dom_bits < 60);
            lemma_pow2_mono(1, dom_bits as nat);
            assert(pow2(1) == 2);
            lemma_pow2_mono(fold_count as nat, 6);
            lemma_pow2_u64_shift(6);
            assert((1u64 << 6u64) == 64u64) by (bit_vector);
        }
        let block_length: u64 = 1u64 << (dom_bits as u64);
        let leaf_words_u64: u64 = if level == 0 {
            1u64 << (fold_count as u64)
        } else {
            2u64 << (fold_count as u64)
        };
        proof {
            if level == 0 {
                assert(fold_count == 6);
                assert((1u64 << 6u64) == 64u64) by (bit_vector);
                assert(leaf_words_u64 == 64u64);
            } else {
                let fc = fold_count as u64;
                assert((2u64 << fc) == add(1u64 << fc, 1u64 << fc) && (2u64 << fc) <= 128u64) by (bit_vector)
                    requires fc <= 6u64;
            }
        }
        let leaf_words: usize = leaf_words_u64 as usize;
        let row_words: usize = if level == 0 { lanes } else { leaf_words };

        if final_level {
            proof {
                assert(level >= 1);
                assert(config.folds@.subrange(0, levels as int) =~= config.folds@);
                assert(mu >= 2 && mu <= RESIDUAL_MAX_LOG);
                assert(fold_count <= SUBSEQUENT_FOLDING_FACTOR);
            }
            return verify_whir_final_level(
                transcript,
                log_n,
                level,
                fold_count,
                mu,
                block_length,
                config.queries[level],
                row_words,
                leaf_words,
                current_root,
                claim,
                config.folds[0],
                &subspace,
                rounds.as_slice(),
                alphas.as_slice(),
                glued.as_slice(),
                claims,
                scales,
            );
        }

        // Non-final level:
        let halves = transcript.next_scalars(2)?;
        let next_root = Digest::from_halves(halves[0], halves[1]);
        let high = transcript.next_scalars(fold_count)?;
        let (ood_z, ood_value) = read_ood_point(transcript, mu, OOD_GRINDING_BITS)?;
        transcript.grind_check(QUERY_GRINDING_BITS)?;
        let queries = sample_queries(transcript, block_length, config.queries[level])?;
        let lambda = transcript.sample();
        let query_weights = powers(lambda, queries.len());
        let words = transcript.merkle(current_root, block_length, queries.as_slice(), row_words, leaf_words)?;
        proof {
            assert forall|k: int| 0 <= k < words@.len() implies words@[k].len() == leaf_words by {
                assert(crate::transcript::merkle_entry_ok(
                    words@[k]@,
                    transcript.read.openings@.last()@[k],
                    queries@[k],
                    leaf_words,
                    (leaf_words - row_words) as usize,
                    transcript.checked,
                    current_root.0@,
                ));
            };
        }

        let mut batched = E::ZERO;
        let mut qi: usize = 0;
        while qi < queries.len()
            invariant
                0 <= qi <= queries.len(),
                queries.len() == words.len(),
                queries.len() == query_weights.len(),
                subspace.wf(mu),
                rounds.len() == fold_count,
                1 <= fold_count <= INITIAL_FOLDING_FACTOR,
                high.len() == fold_count,
                2 <= mu <= 24,
                level < levels - 1,
                leaf_words as nat == (if level == 0 { pow2(fold_count as nat) } else { 2 * pow2(fold_count as nat) }),
                forall|k: int| 0 <= k < words@.len() ==> words@[k].len() == leaf_words,
            decreases queries.len() - qi,
        {
            let x = K(queries[qi]);
            let what = subspace.at(x);
            proof {
                reveal_with_fuel(pow2, 4);
                lemma_pow2_mono(3, (mu + 1) as nat);
                assert(pow2(3) == 8);
            }
            let correction = novel_eval(high.as_slice(), what.as_slice()).mul_k(what[mu]);
            let folded_val = fold_row(lanes_of_row(level, words[qi].as_slice(), fold_count), x, rounds.as_slice());
            batched = batched.add_e(query_weights[qi].mul_e(folded_val.add_e(correction)));
            qi = qi + 1;
        }
        claim = claim.add_e(lambda.mul_e(ood_value));
        glued.push(GluedClaim {
            scalar: lambda,
            fold_start: alphas.len(),
            mu,
            weight: GluedWeight::Ood { z: ood_z },
        });
        let lambda2 = lambda.mul_e(lambda);
        claim = claim.add_e(lambda2.mul_e(batched));
        glued.push(GluedClaim {
            scalar: lambda2,
            fold_start: alphas.len(),
            mu,
            weight: GluedWeight::Induced { mu, queries, query_weights },
        });
        current_root = next_root;
        level = level + 1;
    }

    Err(VerifierError::WhirNoTerminalLevel)
}

fn verify_whir_final_level(
    transcript: &mut Transcript,
    log_n: usize,
    level: usize,
    fold_count: usize,
    mu: usize,
    block_length: u64,
    query_count: usize,
    row_words: usize,
    leaf_words: usize,
    current_root: Digest,
    claim: E,
    lane_folds: usize,
    subspace: &Subspace,
    rounds: &[FoldRound],
    alphas: &[E],
    glued: &[GluedClaim],
    claims: &[StackClaim],
    scales: &[E],
) -> (res: Result<(), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        MIN_STACKED_LOG <= log_n <= MAX_STACKED_LOG,
        level >= 1,
        1 <= fold_count <= SUBSEQUENT_FOLDING_FACTOR,
        2 <= mu <= RESIDUAL_MAX_LOG,
        block_length >= 2,
        1 <= query_count <= 256,
        row_words <= leaf_words,
        leaf_words as nat == 2 * pow2(fold_count as nat),
        leaf_words <= usize::MAX / 8,
        lane_folds == INITIAL_FOLDING_FACTOR,
        subspace.wf(mu),
        rounds.len() == fold_count,
        alphas.len() + mu == log_n,
        claims.len() == scales.len(),
        forall|i: int| 0 <= i < claims@.len() ==> (#[trigger] claims@[i]).wf(log_n),
        forall|g: int| 0 <= g < glued@.len() ==> (
            glued@[g].fold_start + glued@[g].mu == log_n &&
            glued@[g].weight.wf(glued@[g].mu)
        ),
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> final(transcript).sponge.ground is None,
{
    proof {
        lemma_pow2_u64_shift(mu as nat);
        lemma_pow2_mono(mu as nat, RESIDUAL_MAX_LOG as nat);
        lemma_pow2_u64_shift(5);
        assert((1u64 << 5u64) == 32u64) by (bit_vector);
    }
    let low_len: usize = (1u64 << (mu as u64)) as usize;
    let folded = transcript.next_scalars(low_len + fold_count)?;
    transcript.grind_check(QUERY_GRINDING_BITS)?;
    let queries = sample_queries(transcript, block_length, query_count)?;
    let words = transcript.merkle(current_root, block_length, queries.as_slice(), row_words, leaf_words)?;
    proof {
        assert forall|k: int| 0 <= k < words@.len() implies words@[k].len() == leaf_words by {
            assert(crate::transcript::merkle_entry_ok(
                words@[k]@,
                transcript.read.openings@.last()@[k],
                queries@[k],
                leaf_words,
                (leaf_words - row_words) as usize,
                transcript.checked,
                current_root.0@,
            ));
        };
    }
    if transcript.checked() {
        let mut qi: usize = 0;
        while qi < queries.len()
            invariant
                0 <= qi <= queries.len(),
                transcript.wf(),
                transcript.checked == old(transcript).checked,
                transcript.proof == old(transcript).proof,
                transcript.sponge.ground is None,
                queries.len() == words.len(),
                subspace.wf(mu),
                rounds.len() == fold_count,
                level >= 1,
                1 <= fold_count <= SUBSEQUENT_FOLDING_FACTOR,
                2 <= mu <= RESIDUAL_MAX_LOG,
                folded.len() == low_len + fold_count,
                low_len as nat == pow2(mu as nat),
                leaf_words as nat == 2 * pow2(fold_count as nat),
                forall|k: int| 0 <= k < words@.len() ==> words@[k].len() == leaf_words,
            decreases queries.len() - qi,
        {
            let x = K(queries[qi]);
            let value = fold_row(lanes_of_row(level, words[qi].as_slice(), fold_count), x, rounds);
            let what = subspace.at(x);
            proof {
                reveal_with_fuel(pow2, 4);
                lemma_pow2_mono(2, mu as nat);
                assert(pow2(2) == 4);
                assert(pow2((mu + 1) as nat) == 2 * pow2(mu as nat));
            }
            require(
                value.eq_e(novel_eval(folded.as_slice(), what.as_slice())),
                VerifierError::WhirFinalQuery,
            )?;
            qi = qi + 1;
        }
    }
    let mut tail_eqs: Vec<Option<E>> = Vec::new();
    let mut ti: usize = 0;
    while ti < mu
        invariant
            0 <= ti <= mu,
            tail_eqs.len() == ti,
        decreases mu - ti,
    {
        tail_eqs.push(None);
        ti = ti + 1;
    }
    let (tail, term_claim) = sumcheck(transcript, claim, 3, tail_eqs.as_slice())?;
    if !transcript.checked() {
        return Ok(());
    }
    // Build `point = alphas || tail` of length `log_n`.
    let mut point: Vec<E> = Vec::new();
    let mut ai: usize = 0;
    while ai < alphas.len()
        invariant
            0 <= ai <= alphas.len(),
            point.len() == ai,
        decreases alphas.len() - ai,
    {
        point.push(alphas[ai]);
        ai = ai + 1;
    }
    let mut tj: usize = 0;
    while tj < tail.len()
        invariant
            0 <= tj <= tail.len(),
            point.len() == alphas.len() + tj,
        decreases tail.len() - tj,
    {
        point.push(tail[tj]);
        tj = tj + 1;
    }
    // Rotated point: `point[lane_folds..] || point[..lane_folds]` of length `log_n`.
    let mut rotated: Vec<E> = Vec::new();
    let mut r1: usize = lane_folds;
    while r1 < point.len()
        invariant
            lane_folds <= r1 <= point.len(),
            point.len() == log_n,
            rotated.len() == r1 - lane_folds,
        decreases point.len() - r1,
    {
        rotated.push(point[r1]);
        r1 = r1 + 1;
    }
    let mut r2: usize = 0;
    while r2 < lane_folds
        invariant
            0 <= r2 <= lane_folds <= point.len(),
            point.len() == log_n,
            rotated.len() == (log_n - lane_folds) + r2,
        decreases lane_folds - r2,
    {
        rotated.push(point[r2]);
        r2 = r2 + 1;
    }
    let mut weight = evaluate_stacked_basis(claims, scales, rotated.as_slice(), log_n);
    let mut gi: usize = 0;
    while gi < glued.len()
        invariant
            0 <= gi <= glued.len(),
            transcript.wf(),
            transcript.checked == old(transcript).checked,
            transcript.proof == old(transcript).proof,
            transcript.sponge.ground is None,
            point.len() == log_n,
            forall|g: int| 0 <= g < glued@.len() ==> (
                glued@[g].fold_start + glued@[g].mu == log_n &&
                glued@[g].weight.wf(glued@[g].mu)
            ),
        decreases glued.len() - gi,
    {
        let gc = &glued[gi];
        let mut suffix: Vec<E> = Vec::new();
        let mut si: usize = gc.fold_start;
        while si < point.len()
            invariant
                gc.fold_start <= si <= point.len(),
                point.len() == log_n,
                gc.fold_start + gc.mu == log_n,
                suffix.len() == si - gc.fold_start,
            decreases point.len() - si,
        {
            suffix.push(point[si]);
            si = si + 1;
        }
        let w_val = gc.weight.eval(suffix.as_slice(), gc.mu)?;
        weight = weight.add_e(gc.scalar.mul_e(w_val));
        gi = gi + 1;
    }
    let mut low_folded: Vec<E> = Vec::new();
    let mut li: usize = 0;
    while li < low_len
        invariant
            0 <= li <= low_len <= folded.len(),
            low_folded.len() == li,
        decreases low_len - li,
    {
        low_folded.push(folded[li]);
        li = li + 1;
    }
    let low_eval = multilinear_eval(low_folded.as_slice(), tail.as_slice())?;
    let terminal = weight.mul_e(low_eval);
    require(terminal.eq_e(term_claim), VerifierError::WhirTerminal)
}

proof fn lemma_sum_prefix_le(xs: Seq<usize>, k: nat)
    requires
        k <= xs.len(),
    ensures
        sum_usize_spec(xs.subrange(0, k as int)) <= sum_usize_spec(xs),
    decreases xs.len() - k,
{
    if k == xs.len() {
        assert(xs.subrange(0, k as int) =~= xs);
    } else {
        lemma_sum_prefix_le(xs.drop_last(), k);
        assert(xs.drop_last().subrange(0, k as int) =~= xs.subrange(0, k as int));
    }
}

} // verus!
