//! Verified WHIR multilevel opening verifier, novel polynomial basis, subspace polynomials,
//! affine row folding, and universal high-part split theorem (`What_mu` correction).
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/whir.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::error::{VerifierError, require};
use crate::field::{
    E, K, e_add_spec, e_mul_spec, e_one, e_pow_spec, e_zero, k_add_spec, k_mul_spec, pow2,
    lemma_e_add_assoc, lemma_e_add_comm, lemma_e_add_zero,
    lemma_e_mul_assoc, lemma_e_mul_comm, lemma_e_mul_distrib_left, lemma_e_mul_distrib_right,
    lemma_e_mul_one, lemma_e_mul_zero, lemma_k_mul_assoc, lemma_k_mul_comm,
    powers,
};
use crate::hash::Digest;
use crate::multilinear::{
    Placement, bits_e_spec, dot, dot_spec, e_sum_spec, eq_eval, eq_eval_spec,
    lemma_dot_eq_sum, lemma_e_sum_concat, lemma_e_sum_scale_right,
    lemma_pow2_64, lemma_pow2_add_ml, lemma_pow2_mono, lemma_pow2_pos, lemma_pow2_u64_shift,
    log2_strict, mle_eval_spec, multilinear_eval,
};
use crate::protocol_spec::{
    SPEC_WHIR_INITIAL_REDUCTION, SPEC_WHIR_SUBSEQUENT_REDUCTION, SpecFoldRound, SpecGluedClaim,
    SpecGluedWeight, SpecPlacement, SpecStackClaim, SpecStackWeight, SpecState, SpecWhirLevel,
    SpecWhirState, lemma_spec_powers_eq, lemma_u64_shr_eq_div_pow2, spec_digest_from_halves,
    spec_eval_basis, spec_eval_glued_weight, spec_eval_stack_weight, spec_ext_row,
    spec_fold_lanes, spec_fold_round, spec_fold_rounds, spec_fold_row, spec_induced_term,
    spec_induced_weight, spec_k_inv, spec_ladder_shape, spec_lanes_of, spec_levels_from,
    spec_merkle_open, spec_novel_basis_elem, spec_novel_eval, spec_placement_eq_above,
    spec_powers, spec_read_ood, spec_ring_weight, spec_sample, spec_sample_queries,
    spec_sample_queries_aux, spec_selector_point, spec_subspace_at, spec_subspace_at_aux,
    spec_subspace_roots, spec_subspace_roots_aux, spec_sumcheck, spec_verify_whir,
    spec_whir_final_queries_ok, spec_whir_ladder, spec_whir_levels, spec_whir_query_table,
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

fn whir_queries_r1(s: usize) -> (v: Vec<usize>)
    requires
        s <= 14,
    ensures
        3 <= v.len() <= 6,
        spec_whir_query_table(1, (MIN_STACKED_LOG + s) as nat) is Some,
        Seq::new(v@.len(), |i: int| v@[i] as nat) == spec_whir_query_table(1, (MIN_STACKED_LOG + s) as nat).unwrap(),
        forall|i: int| 0 <= i < v@.len() ==> 1 <= #[trigger] v@[i] <= 256,
{
    proof { reveal(spec_whir_query_table); }
    let mut v: Vec<usize> = Vec::new();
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
    proof {
        assert(Seq::new(v@.len(), |i: int| v@[i] as nat) =~= spec_whir_query_table(1, (MIN_STACKED_LOG + s) as nat).unwrap());
    }
    v
}

fn whir_queries_r2(s: usize) -> (v: Vec<usize>)
    requires
        s <= 14,
    ensures
        3 <= v.len() <= 6,
        spec_whir_query_table(2, (MIN_STACKED_LOG + s) as nat) is Some,
        Seq::new(v@.len(), |i: int| v@[i] as nat) == spec_whir_query_table(2, (MIN_STACKED_LOG + s) as nat).unwrap(),
        forall|i: int| 0 <= i < v@.len() ==> 1 <= #[trigger] v@[i] <= 256,
{
    proof { reveal(spec_whir_query_table); }
    let mut v: Vec<usize> = Vec::new();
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
    proof {
        assert(Seq::new(v@.len(), |i: int| v@[i] as nat) =~= spec_whir_query_table(2, (MIN_STACKED_LOG + s) as nat).unwrap());
    }
    v
}

fn whir_queries_r3(s: usize) -> (v: Vec<usize>)
    requires
        s <= 14,
    ensures
        3 <= v.len() <= 6,
        spec_whir_query_table(3, (MIN_STACKED_LOG + s) as nat) is Some,
        Seq::new(v@.len(), |i: int| v@[i] as nat) == spec_whir_query_table(3, (MIN_STACKED_LOG + s) as nat).unwrap(),
        forall|i: int| 0 <= i < v@.len() ==> 1 <= #[trigger] v@[i] <= 256,
{
    proof { reveal(spec_whir_query_table); }
    let mut v: Vec<usize> = Vec::new();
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
    proof {
        assert(Seq::new(v@.len(), |i: int| v@[i] as nat) =~= spec_whir_query_table(3, (MIN_STACKED_LOG + s) as nat).unwrap());
    }
    v
}

fn whir_queries_r4(s: usize) -> (v: Vec<usize>)
    requires
        s <= 14,
    ensures
        3 <= v.len() <= 6,
        spec_whir_query_table(4, (MIN_STACKED_LOG + s) as nat) is Some,
        Seq::new(v@.len(), |i: int| v@[i] as nat) == spec_whir_query_table(4, (MIN_STACKED_LOG + s) as nat).unwrap(),
        forall|i: int| 0 <= i < v@.len() ==> 1 <= #[trigger] v@[i] <= 256,
{
    proof { reveal(spec_whir_query_table); }
    let mut v: Vec<usize> = Vec::new();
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
    proof {
        assert(Seq::new(v@.len(), |i: int| v@[i] as nat) =~= spec_whir_query_table(4, (MIN_STACKED_LOG + s) as nat).unwrap());
    }
    v
}

/// Tabulated WHIR query counts for `(log_inv_rate in 1..=4, log_n in 16..=30)`.
pub fn whir_queries_vec(log_n: usize, log_inv_rate: usize) -> (out: Option<Vec<usize>>)
    ensures
        out is Some <==> (
            MIN_LOG_INV_RATE <= log_inv_rate <= MAX_LOG_INV_RATE &&
            MIN_STACKED_LOG <= log_n <= MAX_STACKED_LOG
        ),
        out is Some <==> spec_whir_query_table(log_inv_rate as nat, log_n as nat) is Some,
        out is Some ==> ({
            let v = out.unwrap();
            3 <= v.len() <= 6 &&
            Seq::new(v@.len(), |i: int| v@[i] as nat) == spec_whir_query_table(log_inv_rate as nat, log_n as nat).unwrap() &&
            forall|i: int| 0 <= i < v@.len() ==> 1 <= #[trigger] v@[i] <= 256
        }),
{
    if log_inv_rate < MIN_LOG_INV_RATE || log_inv_rate > MAX_LOG_INV_RATE
        || log_n < MIN_STACKED_LOG || log_n > MAX_STACKED_LOG
    {
        proof { reveal(spec_whir_query_table); }
        return None;
    }
    let s = log_n - MIN_STACKED_LOG;
    let v = if log_inv_rate == 1 {
        whir_queries_r1(s)
    } else if log_inv_rate == 2 {
        whir_queries_r2(s)
    } else if log_inv_rate == 3 {
        whir_queries_r3(s)
    } else {
        whir_queries_r4(s)
    };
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
    pub open spec fn spec_view(&self) -> Seq<SpecWhirLevel> {
        Seq::new(self.folds@.len(), |i: int| SpecWhirLevel {
            fold: self.folds@[i] as nat,
            log_inv_rate: self.log_inv_rates@[i] as nat,
            queries: self.queries@[i] as nat,
        })
    }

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
/// Exact `<==>` refinement of `spec_whir_ladder(log_n, log_inv_rate)`!
pub fn derive_config(log_n: usize, log_inv_rate: usize) -> (res: Result<WhirConfig, VerifierError>)
    ensures
        res is Ok <==> spec_whir_ladder(log_n as nat, log_inv_rate as nat) is Some,
        res is Ok ==> (
            res.unwrap().wf(log_n) &&
            res.unwrap().spec_view() == spec_whir_ladder(log_n as nat, log_inv_rate as nat).unwrap()
        ),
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
        let cur_geom = Seq::new(folds@.len(), |i: int| (folds@[i] as nat, log_inv_rates@[i] as nat));
        assert(cur_geom =~= seq![(INITIAL_FOLDING_FACTOR as nat, log_inv_rate as nat)]);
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
            ({
                let cur_geom = Seq::new(folds@.len(), |i: int| (folds@[i] as nat, log_inv_rates@[i] as nat));
                let fuel: nat = (log_n + 1 - folds.len()) as nat;
                let red: nat = if folds.len() == 1 {
                    SPEC_WHIR_INITIAL_REDUCTION as nat
                } else {
                    SPEC_WHIR_SUBSEQUENT_REDUCTION as nat
                };
                spec_ladder_shape(log_n as nat, log_inv_rate as nat) ==
                    cur_geom + spec_levels_from(
                        fuel,
                        remaining as nat,
                        folds@[folds.len() - 1] as nat,
                        log_inv_rates@[folds.len() - 1] as nat,
                        red,
                    )
            }),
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
        let ghost old_geom = Seq::new(old_folds.len(), |i: int| (old_folds[i] as nat, old_rates[i] as nat));
        let ghost old_fuel: nat = (log_n + 1 - old_folds.len()) as nat;
        let ghost old_red: nat = reduction as nat;
        log_inv_rates.push(next_rate);
        remaining = remaining - fold;
        folds.push(fold);
        proof {
            assert(folds@.drop_last() =~= old_folds);
            assert(sum_usize_spec(folds@) == sum_usize_spec(old_folds) + fold as nat);
            assert(remaining >= 2); // since old_rem > 5 and fold == 4
            let new_geom = Seq::new(folds@.len(), |i: int| (folds@[i] as nat, log_inv_rates@[i] as nat));
            assert(new_geom =~= old_geom.push((fold as nat, next_rate as nat)));
            let tail_levels = spec_levels_from(
                (old_fuel - 1) as nat,
                remaining as nat,
                fold as nat,
                next_rate as nat,
                SPEC_WHIR_SUBSEQUENT_REDUCTION as nat,
            );
            assert(old_fuel > 0);
            assert(spec_levels_from(
                old_fuel,
                old_rem as nat,
                old_folds[old_folds.len() - 1] as nat,
                old_rates[old_folds.len() - 1] as nat,
                old_red,
            ) == seq![(fold as nat, next_rate as nat)] + tail_levels);
            assert(new_geom + tail_levels =~= old_geom + (seq![(fold as nat, next_rate as nat)] + tail_levels));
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
    proof {
        let cur_geom = Seq::new(folds@.len(), |i: int| (folds@[i] as nat, log_inv_rates@[i] as nat));
        assert(cur_geom + Seq::<(nat, nat)>::empty() =~= cur_geom);
        assert(spec_ladder_shape(log_n as nat, log_inv_rate as nat) == cur_geom);
    }
    require(queries.len() == folds.len(), VerifierError::QueryCountLadder)?;
    let cfg = WhirConfig {
        log_inv_rates,
        folds,
        queries,
    };
    proof {
        assert(cfg.spec_view() =~= spec_whir_ladder(log_n as nat, log_inv_rate as nat).unwrap());
    }
    Ok(cfg)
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
        Seq::new(roots@.len(), |i: int| roots@[i].0) == spec_subspace_roots(log_n as nat),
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
            forall|k: int| 0 <= k < i - 1 ==> layer@[k].0 == pow2((k + 1) as nat) as u64,
        decreases log_n + 1 - i,
    {
        proof {
            lemma_pow2_u64_shift(i as nat);
        }
        layer.push(K(1u64 << (i as u64)));
        i = i + 1;
    }
    proof {
        let rv = Seq::new(roots@.len(), |k: int| roots@[k].0);
        let lv = Seq::new(layer@.len(), |k: int| layer@[k].0);
        assert(rv =~= seq![1u64]);
        assert(lv =~= Seq::new(log_n as nat, |k: int| pow2((k + 1) as nat) as u64));
    }
    let mut step: usize = 0;
    while step < log_n
        invariant
            0 <= step <= log_n,
            roots.len() == step + 1,
            layer.len() == log_n - step,
            ({
                let rv = Seq::new(roots@.len(), |k: int| roots@[k].0);
                let lv = Seq::new(layer@.len(), |k: int| layer@[k].0);
                spec_subspace_roots(log_n as nat) ==
                    rv + spec_subspace_roots_aux((log_n - step) as nat, roots@[roots.len() - 1].0, lv)
            }),
        decreases log_n - step,
    {
        let root = roots[roots.len() - 1];
        let ghost old_rv = Seq::new(roots@.len(), |k: int| roots@[k].0);
        let ghost old_lv = Seq::new(layer@.len(), |k: int| layer@[k].0);
        let mut li: usize = 0;
        while li < layer.len()
            invariant
                0 <= li <= layer.len(),
                layer.len() == log_n - step,
                old_lv.len() == layer.len(),
                forall|k: int| 0 <= k < li ==>
                    layer@[k].0 == k_add_spec(k_mul_spec(old_lv[k], old_lv[k]), k_mul_spec(root.0, old_lv[k])),
                forall|k: int| li <= k < layer.len() ==> layer@[k].0 == old_lv[k],
            decreases layer.len() - li,
        {
            let v = layer[li];
            layer.set(li, v.square().add_k(root.mul_k(v)));
            li = li + 1;
        }
        let ghost next_lv = Seq::new(layer@.len(), |k: int| layer@[k].0);
        let next_root = layer.remove(0);
        roots.push(next_root);
        proof {
            let new_rv = Seq::new(roots@.len(), |k: int| roots@[k].0);
            let rem_lv = Seq::new(layer@.len(), |k: int| layer@[k].0);
            assert(next_lv =~= Seq::new(old_lv.len(), |k: int|
                k_add_spec(k_mul_spec(old_lv[k], old_lv[k]), k_mul_spec(root.0, old_lv[k]))));
            assert(next_root.0 == next_lv[0]);
            assert(rem_lv =~= next_lv.subrange(1, next_lv.len() as int));
            assert(new_rv =~= old_rv.push(next_root.0));
            let tail = spec_subspace_roots_aux((log_n - step - 1) as nat, next_root.0, rem_lv);
            assert(spec_subspace_roots_aux((log_n - step) as nat, root.0, old_lv) == seq![next_root.0] + tail);
            assert(new_rv + tail =~= old_rv + (seq![next_root.0] + tail));
        }
        step = step + 1;
    }
    proof {
        let rv = Seq::new(roots@.len(), |k: int| roots@[k].0);
        assert(rv + Seq::<u64>::empty() =~= rv);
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
        self.inverses.len() == mu + 1 &&
        Seq::new(self.roots@.len(), |i: int| self.roots@[i].0) == spec_subspace_roots(mu as nat) &&
        forall|i: int| 0 <= i < self.roots@.len() ==> self.inverses@[i].0 == spec_k_inv(self.roots@[i].0)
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
        proof {
            lemma_pow2_64();
        }
        while i < roots.len()
            invariant
                0 <= i <= roots.len(),
                roots.len() == mu + 1,
                inverses.len() == i,
                pow2(64) == 0x1_0000_0000_0000_0000nat,
                forall|k: int| 0 <= k < i ==> inverses@[k].0 == spec_k_inv(roots@[k].0),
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
            self.roots.len() >= 1,
            self.wf((self.roots.len() - 1) as usize),
        ensures
            values.len() == self.roots.len(),
            values@ == spec_subspace_at((self.roots.len() - 1) as nat, x.0),
    {
        let ghost mu: usize = (self.roots.len() - 1) as usize;
        let mut basis = x;
        let mut values: Vec<K> = Vec::new();
        let ghost rv = Seq::new(self.roots@.len(), |k: int| self.roots@[k].0);
        proof {
            reveal(spec_subspace_at);
            assert(rv.subrange(0, rv.len() as int) =~= rv);
            assert(Seq::<K>::empty() + spec_subspace_at_aux(rv, x.0) =~= spec_subspace_at_aux(rv, x.0));
        }
        let mut i: usize = 0;
        while i < self.roots.len()
            invariant
                0 <= i <= self.roots.len(),
                self.wf(mu),
                rv == spec_subspace_roots(mu as nat),
                rv == Seq::new(self.roots@.len(), |k: int| self.roots@[k].0),
                values.len() == i,
                spec_subspace_at(mu as nat, x.0) ==
                    values@ + spec_subspace_at_aux(rv.subrange(i as int, rv.len() as int), basis.0),
            decreases self.roots.len() - i,
        {
            let root = self.roots[i];
            let inv = self.inverses[i];
            let ghost old_vals = values@;
            let ghost b_before = basis.0;
            let val = basis.mul_k(inv);
            values.push(val);
            basis = basis.square().add_k(root.mul_k(basis));
            proof {
                let r_sub = rv.subrange(i as int, rv.len() as int);
                let r_next = rv.subrange((i + 1) as int, rv.len() as int);
                assert(r_sub[0] == root.0);
                assert(r_sub.subrange(1, r_sub.len() as int) =~= r_next);
                let tail = spec_subspace_at_aux(r_next, basis.0);
                assert(spec_subspace_at_aux(r_sub, b_before) == seq![val] + tail);
                assert((old_vals.push(val)) + tail =~= old_vals + (seq![val] + tail));
            }
            i = i + 1;
        }
        proof {
            assert(rv.subrange(rv.len() as int, rv.len() as int) =~= Seq::<u64>::empty());
            assert(values@ + Seq::<K>::empty() =~= values@);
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

proof fn lemma_novel_basis_elem_eq_spec(what: Seq<K>, c: nat, bits: nat)
    requires
        bits <= what.len(),
    ensures
        novel_basis_elem_spec(what, c, bits) == spec_novel_basis_elem(what, c, bits),
    decreases bits,
{
    if bits > 0 {
        lemma_novel_basis_elem_eq_spec(what, c, (bits - 1) as nat);
    }
}

/// `P(x) = sum_c p_c X_c(x)`, formally verified equal to `novel_eval_spec(coefficients@, what@)`
/// and `spec_novel_eval(coefficients@, what@)`.
pub fn novel_eval(coefficients: &[E], what: &[K]) -> (out: E)
    requires
        coefficients.len() >= 1,
        what.len() < 30,
        (coefficients@.len() as nat) <= pow2(what@.len()),
    ensures
        out == novel_eval_spec(coefficients@, what@),
        out == spec_novel_eval(coefficients@, what@),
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
    proof {
        reveal(spec_novel_eval);
        let a = Seq::new(coefficients@.len(), |c: int|
            e_mul_spec(
                coefficients@[c],
                E { c0: novel_basis_elem_spec(what@, c as nat, what@.len()), c1: 0u64 },
            )
        );
        let b = Seq::new(coefficients@.len(), |c: int|
            e_mul_spec(
                coefficients@[c],
                E { c0: spec_novel_basis_elem(what@, c as nat, what@.len()), c1: 0u64 },
            )
        );
        assert forall|c: int| 0 <= c < coefficients@.len() implies a[c] == b[c] by {
            lemma_novel_basis_elem_eq_spec(what@, c as nat, what@.len());
        };
        assert(a =~= b);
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
        out@ == spec_ext_row(words@),
{
    let half = words.len() / 2;
    let mut out: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < half
        invariant
            0 <= i <= half,
            words.len() == 2 * half,
            out.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == (E { c0: words@[2 * k].0, c1: words@[2 * k + 1].0 }),
        decreases half - i,
    {
        out.push(E::new(words[2 * i].0, words[2 * i + 1].0));
        i = i + 1;
    }
    proof {
        assert(out@ =~= spec_ext_row(words@));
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
        out@ == spec_lanes_of(level as nat, row@),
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
                forall|k: int| 0 <= k < i ==> out@[k] == (E { c0: row@[n - 1 - k].0, c1: 0u64 }),
            decreases n - i,
        {
            out.push(E::from_k(row[n - 1 - i]));
            i = i + 1;
        }
        proof {
            assert(out@ =~= spec_lanes_of(0, row@));
        }
        out
    } else {
        ext_row(row)
    }
}

proof fn lemma_u128_pack_nat(c0: u64, c1: u64)
    ensures
        (((c0 as u128) | ((c1 as u128) << 64u128)) as nat) == (c0 as nat) + pow2(64) * (c1 as nat),
{
    lemma_pow2_64();
    let lo: u128 = c0 as u128;
    let hi: u128 = c1 as u128;
    let sh: u128 = hi << 64u128;
    assert((lo | sh) == add(lo, sh) && sh / 0x1_0000_0000_0000_0000u128 == hi && sh % 0x1_0000_0000_0000_0000u128 == 0u128)
        by (bit_vector)
        requires lo == (c0 as u128), hi == (c1 as u128), sh == (hi << 64u128);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(sh as int, 0x1_0000_0000_0000_0000int);
}

proof fn lemma_u128_shr_eq_div_pow2(w: u128, shift: nat)
    requires
        shift < 128,
    ensures
        (w >> (shift as u128)) as nat == (w as nat) / pow2(shift),
    decreases shift,
{
    if shift == 0 {
        assert((w >> 0u128) == w) by (bit_vector);
        assert(pow2(0) == 1);
    } else {
        let s1 = (shift - 1) as nat;
        let w1: u128 = w >> 1u128;
        lemma_u128_shr_eq_div_pow2(w1, s1);
        let s1u = s1 as u128;
        let su = shift as u128;
        assert(((w >> 1u128) >> s1u) == (w >> su)) by (bit_vector)
            requires s1u < 127u128, su == add(s1u, 1u128);
        assert((w >> 1u128) == w / 2u128) by (bit_vector);
        lemma_pow2_pos(s1);
        vstd::arithmetic::div_mod::lemma_div_denominator(w as int, 2, pow2(s1) as int);
        assert(pow2(shift) == 2 * pow2(s1));
    }
}

proof fn lemma_u128_low_bits_mod(x: u128, depth: nat)
    requires
        depth < 64,
    ensures
        (((x as u64) & sub(1u64 << (depth as u64), 1u64)) as nat) == (x as nat) % pow2(depth),
    decreases depth,
{
    if depth == 0 {
        assert((1u64 << 0u64) == 1u64 && sub(1u64, 1u64) == 0u64) by (bit_vector);
        assert(((x as u64) & 0u64) == 0u64) by (bit_vector);
        assert(pow2(0) == 1);
    } else {
        let d1 = (depth - 1) as nat;
        let xh: u128 = x >> 1u128;
        lemma_u128_low_bits_mod(xh, d1);
        let du = depth as u64;
        let d1u = d1 as u64;
        #[verifier::truncate]
        let x_u64 = x as u64;
        #[verifier::truncate]
        let xh_u64 = xh as u64;
        let low: u64 = x_u64 & 1u64;
        let hi_masked: u64 = xh_u64 & sub(1u64 << d1u, 1u64);
        assert(
            (x_u64 & sub(1u64 << du, 1u64)) == add(low, add(hi_masked, hi_masked)) &&
            hi_masked < (1u64 << 63u64) &&
            low <= 1u64 &&
            ((low as u128) == (x % 2u128)) &&
            (xh == x / 2u128)
        ) by (bit_vector)
            requires d1u < 63u64, du == add(d1u, 1u64),
                xh == (x >> 1u128),
                x_u64 == (x as u64),
                xh_u64 == (xh as u64),
                low == (x_u64 & 1u64),
                hi_masked == (xh_u64 & sub(1u64 << d1u, 1u64));
        lemma_pow2_pos(d1);
        let p = pow2(d1);
        let xn = x as nat;
        let q = (xn / 2) / p;
        let r = (xn / 2) % p;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(xn as int, 2);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((xn / 2) as int, p as int);
        let two_p: int = (2 * p) as int;
        let rem_i: int = (xn % 2 + 2 * r) as int;
        assert((xn as int) == two_p * (q as int) + rem_i) by (nonlinear_arith)
            requires xn == 2 * (xn / 2) + xn % 2, xn / 2 == p * q + r, two_p == (2 * p) as int, rem_i == (xn % 2 + 2 * r) as int;
        assert(0 <= rem_i && rem_i < two_p) by (nonlinear_arith)
            requires xn % 2 <= 1, r < p, two_p == (2 * p) as int, rem_i == (xn % 2 + 2 * r) as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(xn as int, two_p, q as int, rem_i);
        assert(pow2(depth) == 2 * p);
        assert(add(low, add(hi_masked, hi_masked)) as nat == (low as nat) + 2 * (hi_masked as nat)) by {
            lemma_pow2_u64_shift(63);
            assert((1u64 << 63u64) == 0x8000_0000_0000_0000u64) by (bit_vector);
        };
    }
}

/// Samples `count` domain indices in `0..block_length`, proving every sampled index `< block_length`
/// AND exact refinement of `spec_sample_queries`!
fn sample_queries(transcript: &mut Transcript, block_length: u64, count: usize) -> (res: Result<Vec<u64>, VerifierError>)
    requires
        old(transcript).wf(),
        block_length >= 2,
        count <= 1024,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        (exists|d: nat| pow2(d) == block_length as nat) ==> res is Ok,
        res is Ok ==> (
            res.unwrap().len() == count &&
            (count > 0 ==> final(transcript).sponge.ground is None) &&
            (forall|i: int| 0 <= i < res.unwrap()@.len() ==> res.unwrap()@[i] < block_length) &&
            (forall|d: nat| pow2(d) == block_length as nat ==>
                spec_sample_queries(d, count as nat, old(transcript).spec_state()) ==
                    (res.unwrap()@, final(transcript).spec_state()))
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
    let ghost init_st = transcript.spec_state();
    proof {
        let (qs, _st) = spec_sample_queries_aux(depth as nat, count as nat, init_st);
        assert(Seq::<u64>::empty() + qs =~= qs);
    }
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
            init_st == old(transcript).spec_state(),
            result.len() > 0 ==> transcript.sponge.ground is None,
            forall|i: int| 0 <= i < result@.len() ==> result@[i] < block_length,
            ({
                let (tail, st_end) = spec_sample_queries_aux(depth as nat, (count - result.len()) as nat, transcript.spec_state());
                spec_sample_queries_aux(depth as nat, count as nat, init_st) == (result@ + tail, st_end)
            }),
        decreases count - result.len(),
    {
        let ghost st_before = transcript.spec_state();
        let ghost res_before = result@;
        let sample = transcript.sample();
        let word: u128 = (sample.c0 as u128) | ((sample.c1 as u128) << 64u128);
        let rem = count - result.len();
        let take = if per_word < rem { per_word } else { rem };
        let ghost start_len = result.len();
        let ghost bits_nat: nat = (sample.c0 as nat) + pow2(64) * (sample.c1 as nat);
        proof {
            lemma_u128_pack_nat(sample.c0, sample.c1);
        }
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
                word as nat == bits_nat,
                result@.subrange(0, start_len as int) == res_before,
                result@.subrange(start_len as int, (start_len + chunk) as int) ==
                    Seq::new(chunk as nat, |c: int| ((bits_nat / pow2((c as nat) * (depth as nat))) % pow2(depth as nat)) as u64),
                transcript.sponge.ground is None,
                forall|i: int| 0 <= i < result@.len() ==> result@[i] < block_length,
            decreases take - chunk,
        {
            proof {
                assert(chunk * depth < 128) by (nonlinear_arith)
                    requires chunk < per_word, per_word == 128usize / depth, depth >= 1;
            }
            let shifted: u128 = word >> ((chunk * depth) as u128);
            #[verifier::truncate]
            let raw = shifted as u64;
            let q = raw & mask;
            let ghost old_res = result@;
            result.push(q);
            proof {
                lemma_pow2_u64_shift(depth as nat);
                lemma_u128_shr_eq_div_pow2(word, (chunk * depth) as nat);
                lemma_u128_low_bits_mod(shifted, depth as nat);
                assert(q < block_length) by (bit_vector)
                    requires
                        depth < 64,
                        block_length == (1u64 << (depth as u64)),
                        mask == sub(block_length, 1u64),
                        q == (raw & mask);
                let sub_new = result@.subrange(start_len as int, (start_len + chunk + 1) as int);
                let spec_new = Seq::new((chunk + 1) as nat, |c: int| ((bits_nat / pow2((c as nat) * (depth as nat))) % pow2(depth as nat)) as u64);
                assert forall|c: int| 0 <= c < chunk + 1 implies sub_new[c] == spec_new[c] by {
                    if c < chunk as int {
                        assert(sub_new[c] == old_res[start_len as int + c]);
                        assert(old_res.subrange(start_len as int, (start_len + chunk) as int)[c] == spec_new[c]);
                    } else {
                        assert(sub_new[c] == q);
                    }
                };
                assert(sub_new =~= spec_new);
            }
            chunk = chunk + 1;
        }
        proof {
            let spec_chunk = Seq::new(take as nat, |c: int|
                ((bits_nat / pow2((c as nat) * (depth as nat))) % pow2(depth as nat)) as u64
            );
            assert(result@ =~= res_before + spec_chunk);
            let (tail1, st_end) = spec_sample_queries_aux(depth as nat, (rem - take) as nat, transcript.spec_state());
            assert(spec_sample_queries_aux(depth as nat, rem as nat, st_before) == (spec_chunk + tail1, st_end));
            assert((res_before + spec_chunk) + tail1 =~= res_before + (spec_chunk + tail1));
        }
    }
    proof {
        reveal(spec_sample_queries);
        assert(result@ + Seq::<u64>::empty() =~= result@);
        assert forall|d: nat| pow2(d) == block_length as nat implies
            spec_sample_queries(d, count as nat, old(transcript).spec_state()) == (result@, transcript.spec_state())
        by {
            if d < depth as nat {
                lemma_pow2_mono(d, (depth - 1) as nat);
                lemma_pow2_pos((depth - 1) as nat);
                assert(pow2(depth as nat) == 2 * pow2((depth - 1) as nat));
                assert(false);
            } else if d > depth as nat {
                lemma_pow2_mono(depth as nat + 1, d);
                lemma_pow2_pos(depth as nat);
                assert(pow2(depth as nat + 1) == 2 * pow2(depth as nat));
                assert(false);
            }
        };
    }
    Ok(result)
}

#[derive(Clone, Copy)]
struct FoldRound {
    alpha: E,
    beta: E,
}

spec fn rounds_spec_view(rounds: Seq<FoldRound>) -> Seq<SpecFoldRound> {
    Seq::new(rounds.len(), |i: int| SpecFoldRound { alpha: rounds[i].alpha, beta: rounds[i].beta })
}

/// Folds one opened row of `2^rounds.len()` lanes down to 1 field element at `x`.
fn fold_row(values_in: Vec<E>, x: K, rounds: &[FoldRound]) -> (out: E)
    requires
        rounds.len() <= INITIAL_FOLDING_FACTOR,
        values_in.len() as nat == pow2(rounds@.len()),
    ensures
        out == spec_fold_row(values_in@, x.0, rounds_spec_view(rounds@)),
{
    let mut values = values_in;
    let ghost rv = rounds_spec_view(rounds@);
    proof {
        assert(rv.subrange(0, rounds.len() as int) =~= rv);
    }
    let mut ri: usize = 0;
    while ri < rounds.len()
        invariant
            0 <= ri <= rounds.len() <= INITIAL_FOLDING_FACTOR,
            rv == rounds_spec_view(rounds@),
            values.len() as nat == pow2((rounds.len() - ri) as nat),
            spec_fold_row(values_in@, x.0, rv) ==
                spec_fold_row(values@, x.0, rv.subrange(ri as int, rounds.len() as int)),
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
                forall|k: int| 0 <= k < i ==> next@[k] == e_add_spec(values@[2 * k + 1], e_mul_spec(affine, values@[2 * k])),
            decreases half - i,
        {
            next.push(values[2 * i + 1].add_e(affine.mul_e(values[2 * i])));
            i = i + 1;
        }
        proof {
            reveal(spec_fold_row);
            let r_sub = rv.subrange(ri as int, rounds.len() as int);
            let r_next = rv.subrange((ri + 1) as int, rounds.len() as int);
            assert(r_sub[0] == rv[ri as int]);
            assert(r_sub.subrange(1, r_sub.len() as int) =~= r_next);
            assert(next@ =~= spec_fold_lanes(x.0, rv[ri as int], values@));
        }
        values = next;
        ri = ri + 1;
    }
    proof {
        reveal(spec_fold_row);
        assert(pow2(0) == 1);
        assert(rv.subrange(rounds.len() as int, rounds.len() as int) =~= Seq::<SpecFoldRound>::empty());
    }
    values[0]
}

/// The level's batched query claims, as one weight at `point`.
fn induced_weight(message_log: usize, queries: &[u64], query_weights: &[E], point: &[E]) -> (res: Result<E, VerifierError>)
    requires
        message_log < 63,
        queries.len() == query_weights.len(),
    ensures
        res is Ok <==> point.len() == message_log,
        res is Ok ==> res.unwrap() == spec_induced_weight(message_log as nat, queries@, query_weights@, point@),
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
            total == e_sum_spec(Seq::new(qi as nat, |i: int|
                e_mul_spec(query_weights@[i], spec_induced_term(point@, spec_subspace_at(message_log as nat, queries@[i])))
            )),
        decreases queries.len() - qi,
    {
        let what = subspace.at(K(queries[qi]));
        let mut product = query_weights[qi];
        proof {
            lemma_e_mul_one(query_weights@[qi as int]);
            assert(point@.subrange(0, 0) =~= Seq::<E>::empty());
        }
        let mut k: usize = 0;
        while k < message_log
            invariant
                0 <= k <= message_log,
                point.len() == message_log,
                what.len() == message_log + 1,
                what@ == spec_subspace_at(message_log as nat, queries@[qi as int]),
                product == e_mul_spec(query_weights@[qi as int], spec_induced_term(point@.subrange(0, k as int), what@)),
            decreases message_log - k,
        {
            let factor = E::ONE.add_e(point[k].mul_k(K::ONE.add_k(what[k])));
            let ghost prev_t = spec_induced_term(point@.subrange(0, k as int), what@);
            product = product.mul_e(factor);
            proof {
                lemma_e_mul_assoc(query_weights@[qi as int], prev_t, factor);
                let sub_next = point@.subrange(0, (k + 1) as int);
                assert(sub_next.subrange(0, k as int) =~= point@.subrange(0, k as int));
            }
            k = k + 1;
        }
        proof {
            assert(point@.subrange(0, message_log as int) =~= point@);
        }
        total = total.add_e(product);
        proof {
            let s_next = Seq::new((qi + 1) as nat, |i: int|
                e_mul_spec(query_weights@[i], spec_induced_term(point@, spec_subspace_at(message_log as nat, queries@[i])))
            );
            assert(s_next.drop_last() =~= Seq::new(qi as nat, |i: int|
                e_mul_spec(query_weights@[i], spec_induced_term(point@, spec_subspace_at(message_log as nat, queries@[i])))
            ));
        }
        qi = qi + 1;
    }
    proof { reveal(spec_induced_weight); }
    Ok(total)
}

/// Concrete enum replacing `Box<dyn Fn(&[E]) -> Result<E, VerifierError>>` so Verus verifies
/// every glued claim transparently without opaque closures!
enum GluedWeight {
    Ood { z: Vec<E> },
    Induced { mu: usize, queries: Vec<u64>, query_weights: Vec<E> },
}

impl GluedWeight {
    spec fn spec_view(&self) -> SpecGluedWeight {
        match self {
            GluedWeight::Ood { z } => SpecGluedWeight::Eq { point: z@ },
            GluedWeight::Induced { mu, queries, query_weights } =>
                SpecGluedWeight::Induced {
                    message_log: *mu as nat,
                    queries: queries@,
                    query_weights: query_weights@,
                },
        }
    }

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
        ensures
            res is Ok,
            res.unwrap() == spec_eval_glued_weight(self.spec_view(), x@),
    {
        proof { reveal(spec_eval_glued_weight); }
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

impl GluedClaim {
    spec fn spec_view(&self) -> SpecGluedClaim {
        SpecGluedClaim {
            scalar: self.scalar,
            fold_start: self.fold_start as nat,
            weight: self.weight.spec_view(),
        }
    }
}

spec fn glued_spec_view(glued: Seq<GluedClaim>) -> Seq<SpecGluedClaim> {
    Seq::new(glued.len(), |i: int| glued[i].spec_view())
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

impl StackClaimWeight {
    pub open spec fn spec_view(&self) -> SpecStackWeight {
        match self {
            StackClaimWeight::Eq { point } => SpecStackWeight::Eq { point: point@ },
            StackClaimWeight::RingSwitch { point, coefficients } =>
                SpecStackWeight::RingSwitch { point: point@, coefficients: coefficients@ },
            StackClaimWeight::PlacedRingSwitch { placement, point, coefficients } =>
                SpecStackWeight::PlacedRingSwitch {
                    placement: SpecPlacement {
                        variables: placement.variables as nat,
                        index: placement.index as nat,
                    },
                    point: point@,
                    coefficients: coefficients@,
                },
        }
    }
}

impl StackClaim {
    pub open spec fn spec_view(&self) -> SpecStackClaim {
        SpecStackClaim {
            weight: self.weight.spec_view(),
            value: self.value,
        }
    }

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
        ensures
            out == spec_eval_stack_weight(self.spec_view().weight, x@),
    {
        proof { reveal(spec_eval_stack_weight); }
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
                        prefix@ == x@.subrange(0, i as int),
                    decreases placement.variables - i,
                {
                    prefix.push(x[i]);
                    i = i + 1;
                }
                let above = placement.eq_above(x);
                let rw = ring_weight(point.as_slice(), prefix.as_slice(), coefficients.as_slice());
                proof {
                    lemma_u64_shr_eq_div_pow2(placement.index, placement.variables as nat);
                    assert(bits_e_spec((placement.index >> (placement.variables as u64)) as nat, (x.len() - placement.variables) as nat) =~=
                        spec_selector_point((placement.index as nat) / pow2(placement.variables as nat), (x.len() - placement.variables) as nat));
                    assert(above == spec_placement_eq_above(
                        SpecPlacement { variables: placement.variables as nat, index: placement.index as nat },
                        x@,
                    ));
                    assert(rw == spec_ring_weight(point@, x@.subrange(0, placement.variables as int), coefficients@));
                }
                above.mul_e(rw)
            }
        }
    }
}

pub open spec fn stack_claims_spec_view(claims: Seq<StackClaim>) -> Seq<SpecStackClaim> {
    Seq::new(claims.len(), |i: int| claims[i].spec_view())
}

/// An OOD sample, read right after its commitment: a grind of `bits`, a point `z` of `vars`
/// committed variables, then the committed multilinear value at `z`.
/// Refines `spec_read_ood` with exact `<==>` when `checked`!
pub fn read_ood_point(transcript: &mut Transcript, vars: usize, bits: u32) -> (res: Result<(Vec<E>, E), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        vars >= 1,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        old(transcript).checked ==> (
            res is Ok <==> spec_read_ood(vars as nat, bits as nat, old(transcript).spec_state()) is Some
        ),
        (old(transcript).checked && res is Ok) ==> (
            spec_read_ood(vars as nat, bits as nat, old(transcript).spec_state()) ==
                Some((res.unwrap().0@, res.unwrap().1, final(transcript).spec_state()))
        ),
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().0.len() == vars
        ),
{
    proof { reveal(spec_read_ood); }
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
    ensures
        out == spec_eval_basis(stack_claims_spec_view(claims@), scales@, point@),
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
            forall|k: int| 0 <= k < i ==> weights@[k] == spec_eval_stack_weight(claims@[k].spec_view().weight, point@),
        decreases claims.len() - i,
    {
        weights.push(claims[i].eval_weight(point, stack_log));
        i = i + 1;
    }
    let out = dot(scales, weights.as_slice());
    proof {
        reveal(spec_eval_basis);
        lemma_dot_eq_sum(scales@, weights@);
        let cv = stack_claims_spec_view(claims@);
        assert(Seq::new(scales@.len(), |k: int| e_mul_spec(scales@[k], weights@[k])) =~=
            Seq::new(cv.len(), |k: int| e_mul_spec(scales@[k], spec_eval_stack_weight(cv[k].weight, point@))));
    }
    out
}

proof fn lemma_whir_fold_claim_eq(u0: E, claim: E, w: E, c0: E, c1: E, alpha: E, beta: E)
    ensures
        ({
            let inner = e_add_spec(
                e_add_spec(e_add_spec(u0, claim), e_mul_spec(alpha, w)),
                e_mul_spec(beta, e_add_spec(c0, c1)),
            );
            let exec_val = e_add_spec(e_add_spec(u0, e_mul_spec(beta, c0)), e_mul_spec(alpha, inner));
            let spec_val = e_add_spec(
                e_add_spec(
                    e_add_spec(
                        e_add_spec(u0, e_mul_spec(alpha, e_add_spec(u0, claim))),
                        e_mul_spec(e_mul_spec(alpha, alpha), w),
                    ),
                    e_mul_spec(beta, c0),
                ),
                e_mul_spec(e_mul_spec(alpha, beta), e_add_spec(c0, c1)),
            );
            exec_val == spec_val
        }),
{
    let a = e_add_spec(u0, claim);
    let b = e_mul_spec(alpha, w);
    let c01 = e_add_spec(c0, c1);
    let d = e_mul_spec(beta, c01);
    let bc0 = e_mul_spec(beta, c0);
    let aa = e_mul_spec(alpha, a);
    let aaw = e_mul_spec(e_mul_spec(alpha, alpha), w);
    let abc = e_mul_spec(e_mul_spec(alpha, beta), c01);
    lemma_e_mul_distrib_right(alpha, e_add_spec(a, b), d);
    lemma_e_mul_distrib_right(alpha, a, b);
    lemma_e_mul_assoc(alpha, alpha, w);
    lemma_e_mul_assoc(alpha, beta, c01);
    let ab = e_add_spec(aa, aaw);
    // `(u0 + bc0) + (ab + abc) == ((u0 + bc0) + ab) + abc`
    lemma_e_add_assoc(e_add_spec(u0, bc0), ab, abc);
    // `(u0 + bc0) + ab == u0 + (bc0 + ab) == u0 + (ab + bc0) == (u0 + ab) + bc0`
    lemma_e_add_assoc(u0, bc0, ab);
    lemma_e_add_comm(bc0, ab);
    lemma_e_add_assoc(u0, ab, bc0);
    // `u0 + (aa + aaw) == (u0 + aa) + aaw`
    lemma_e_add_assoc(u0, aa, aaw);
}

fn run_fold_rounds(
    transcript: &mut Transcript,
    fold_count: usize,
    claim_in: E,
    alphas: &mut Vec<E>,
    Ghost(glued_v): Ghost<Seq<SpecGluedClaim>>,
) -> (res: Result<(E, Vec<FoldRound>), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        old(transcript).checked ==> (
            res is Ok <==> spec_fold_rounds(
                fold_count as nat,
                SpecWhirState { claim: claim_in, alphas: old(alphas)@, glued: glued_v },
                old(transcript).spec_state(),
            ) is Some
        ),
        (old(transcript).checked && res is Ok) ==> ({
            let (ws_end, r_end, st_end) = spec_fold_rounds(
                fold_count as nat,
                SpecWhirState { claim: claim_in, alphas: old(alphas)@, glued: glued_v },
                old(transcript).spec_state(),
            ).unwrap();
            ws_end == SpecWhirState { claim: res.unwrap().0, alphas: final(alphas)@, glued: glued_v } &&
            r_end == rounds_spec_view(res.unwrap().1@) &&
            st_end == final(transcript).spec_state()
        }),
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            final(alphas).len() == old(alphas).len() + fold_count &&
            res.unwrap().1.len() == fold_count
        ),
{
    let mut claim = claim_in;
    let mut rounds: Vec<FoldRound> = Vec::new();
    let ghost init_st = transcript.spec_state();
    let ghost init_ws = SpecWhirState { claim: claim_in, alphas: alphas@, glued: glued_v };
    let ghost alphas_before = alphas.len();
    proof {
        match spec_fold_rounds(fold_count as nat, init_ws, init_st) {
            None => {}
            Some((_ws, rs, _st)) => {
                assert(Seq::<SpecFoldRound>::empty() + rs =~= rs);
            }
        }
    }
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
            init_st == old(transcript).spec_state(),
            init_ws == (SpecWhirState { claim: claim_in, alphas: old(alphas)@, glued: glued_v }),
            transcript.checked ==> (
                spec_fold_rounds(fold_count as nat, init_ws, init_st) ==
                    match spec_fold_rounds(
                        (fold_count - f_i) as nat,
                        SpecWhirState { claim, alphas: alphas@, glued: glued_v },
                        transcript.spec_state(),
                    ) {
                        None => None,
                        Some((ws_end, tail_r, st_end)) => Some((ws_end, rounds_spec_view(rounds@) + tail_r, st_end)),
                    }
            ),
        decreases fold_count - f_i,
    {
        let ghost st_before = transcript.spec_state();
        let ghost ws_before = SpecWhirState { claim, alphas: alphas@, glued: glued_v };
        let ghost rv_before = rounds_spec_view(rounds@);
        let table = match transcript.next_scalars(4) {
            Ok(t) => t,
            Err(e) => {
                proof {
                    if transcript.checked {
                        reveal(spec_fold_round);
                        assert(spec_fold_round(ws_before, st_before) is None);
                        assert(spec_fold_rounds((fold_count - f_i) as nat, ws_before, st_before) is None);
                    }
                }
                return Err(e);
            }
        };
        let u0 = table[0];
        let w = table[1];
        let c0 = table[2];
        let c1 = table[3];
        match transcript.grind_check(FOLD_GRINDING_BITS) {
            Ok(()) => {}
            Err(e) => {
                proof {
                    if transcript.checked {
                        reveal(spec_fold_round);
                        assert(spec_fold_round(ws_before, st_before) is None);
                        assert(spec_fold_rounds((fold_count - f_i) as nat, ws_before, st_before) is None);
                    }
                }
                return Err(e);
            }
        }
        let alpha = transcript.sample();
        let beta = transcript.sample();
        let ghost claim_before = claim;
        let inner = u0.add_e(claim).add_e(alpha.mul_e(w)).add_e(beta.mul_e(c0.add_e(c1)));
        claim = u0.add_e(beta.mul_e(c0)).add_e(alpha.mul_e(inner));
        alphas.push(alpha);
        rounds.push(FoldRound { alpha, beta });
        proof {
            if transcript.checked {
                reveal(spec_fold_round);
                lemma_whir_fold_claim_eq(u0, claim_before, w, c0, c1, alpha, beta);
                let ws_after = SpecWhirState { claim, alphas: alphas@, glued: glued_v };
                let r_step = SpecFoldRound { alpha, beta };
                assert(spec_fold_round(ws_before, st_before) == Some((ws_after, r_step, transcript.spec_state())));
                assert(rounds_spec_view(rounds@) =~= rv_before.push(r_step));
                match spec_fold_rounds((fold_count - f_i - 1) as nat, ws_after, transcript.spec_state()) {
                    None => {
                        assert(spec_fold_rounds((fold_count - f_i) as nat, ws_before, st_before) is None);
                    }
                    Some((ws_end, tail1, st_end)) => {
                        assert(spec_fold_rounds((fold_count - f_i) as nat, ws_before, st_before) ==
                            Some((ws_end, seq![r_step] + tail1, st_end)));
                        assert((rv_before.push(r_step)) + tail1 =~= rv_before + (seq![r_step] + tail1));
                    }
                }
            }
        }
        f_i = f_i + 1;
    }
    proof {
        if transcript.checked {
            assert(rounds_spec_view(rounds@) + Seq::<SpecFoldRound>::empty() =~= rounds_spec_view(rounds@));
        }
    }
    Ok((claim, rounds))
}

/// Verify the base-field multilevel WHIR opening with a one-point terminal check.
/// When `old(transcript).checked`, refines `spec_verify_whir` with exact `<==>`!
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
        old(transcript).checked ==> (
            res is Ok <==> spec_verify_whir(
                log_n as nat,
                lanes as nat,
                log_inv_rate as nat,
                target,
                root.0@,
                stack_claims_spec_view(claims@),
                scales@,
                old(transcript).spec_state(),
            ) is Some
        ),
        (old(transcript).checked && res is Ok) ==> (
            spec_verify_whir(
                log_n as nat,
                lanes as nat,
                log_inv_rate as nat,
                target,
                root.0@,
                stack_claims_spec_view(claims@),
                scales@,
                old(transcript).spec_state(),
            ) == Some(final(transcript).spec_state())
        ),
        res is Ok ==> final(transcript).sponge.ground is None,
{
    proof { reveal(spec_verify_whir); }
    let config = derive_config(log_n, log_inv_rate)?;
    let levels = config.folds.len();
    let ghost cfg_v = config.spec_view();
    let ghost claims_v = stack_claims_spec_view(claims@);
    let ghost init_st = transcript.spec_state();
    let ghost ws0 = SpecWhirState { claim: target, alphas: Seq::empty(), glued: Seq::empty() };

    let mut claim = target;
    let mut alphas: Vec<E> = Vec::new();
    let mut glued: Vec<GluedClaim> = Vec::new();
    let mut current_root = root;

    proof {
        assert(cfg_v.subrange(0, levels as int) =~= cfg_v);
        assert(glued_spec_view(glued@) =~= Seq::<SpecGluedClaim>::empty());
    }

    let mut level: usize = 0;
    while level < levels
        invariant
            0 <= level < levels,
            levels == config.folds.len(),
            config.wf(log_n),
            cfg_v == config.spec_view(),
            spec_whir_ladder(log_n as nat, log_inv_rate as nat) == Some(cfg_v),
            claims_v == stack_claims_spec_view(claims@),
            init_st == old(transcript).spec_state(),
            ws0 == (SpecWhirState { claim: target, alphas: Seq::empty(), glued: Seq::empty() }),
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
            transcript.checked ==> (
                spec_whir_levels(
                    log_n as nat,
                    cfg_v[0].fold,
                    lanes as nat,
                    claims_v,
                    scales@,
                    0,
                    cfg_v,
                    root.0@,
                    ws0,
                    init_st,
                ) == spec_whir_levels(
                    log_n as nat,
                    cfg_v[0].fold,
                    lanes as nat,
                    claims_v,
                    scales@,
                    level as nat,
                    cfg_v.subrange(level as int, levels as int),
                    current_root.0@,
                    SpecWhirState { claim, alphas: alphas@, glued: glued_spec_view(glued@) },
                    transcript.spec_state(),
                )
            ),
        decreases levels - level,
    {
        let fold_count = config.folds[level];
        let level_rate = config.log_inv_rates[level];
        let ghost lvl_sub = cfg_v.subrange(level as int, levels as int);
        let ghost rest_sub = cfg_v.subrange((level + 1) as int, levels as int);
        let ghost st_level_start = transcript.spec_state();
        let ghost ws_level_start = SpecWhirState { claim, alphas: alphas@, glued: glued_spec_view(glued@) };
        proof {
            assert(lvl_sub[0] == cfg_v[level as int]);
            assert(lvl_sub.subrange(1, lvl_sub.len() as int) =~= rest_sub);
        }
        let (next_claim, rounds) = match run_fold_rounds(
            transcript,
            fold_count,
            claim,
            &mut alphas,
            Ghost(glued_spec_view(glued@)),
        ) {
            Ok(pair) => pair,
            Err(e) => {
                proof {
                    if transcript.checked {
                        reveal(spec_verify_whir);
                        assert(spec_fold_rounds(lvl_sub[0].fold, ws_level_start, st_level_start) is None);
                        assert(spec_whir_levels(log_n as nat, cfg_v[0].fold, lanes as nat, claims_v, scales@, level as nat, lvl_sub, current_root.0@, ws_level_start, st_level_start) is None);
                    }
                }
                return Err(e);
            }
        };
        claim = next_claim;
        let ghost ws1 = SpecWhirState { claim, alphas: alphas@, glued: glued_spec_view(glued@) };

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
                assert(rest_sub.len() == 0);
            }
            let final_res = verify_whir_final_level(
                transcript,
                log_n,
                level,
                fold_count,
                mu,
                level_rate,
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
                Ghost(ws_level_start),
                Ghost(st_level_start),
                Ghost(lvl_sub),
                Ghost(lanes as nat),
            );
            proof {
                if transcript.checked {
                    reveal(spec_verify_whir);
                }
            }
            return final_res;
        }

        // Non-final level:
        let (next_root, next_claim2) = match verify_whir_nonfinal_step(
            transcript,
            log_n,
            level,
            fold_count,
            mu,
            level_rate,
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
            &mut glued,
            claims,
            scales,
            Ghost(ws_level_start),
            Ghost(st_level_start),
            Ghost(lvl_sub),
            Ghost(lanes as nat),
        ) {
            Ok(pair) => pair,
            Err(e) => {
                proof {
                    if transcript.checked {
                        reveal(spec_verify_whir);
                    }
                }
                return Err(e);
            }
        };
        claim = next_claim2;
        current_root = next_root;
        level = level + 1;
    }

    proof {
        // Loop always returns on `level == levels - 1` because `levels >= 2`.
        assert(false);
    }
    Err(VerifierError::WhirNoTerminalLevel)
}

fn verify_whir_nonfinal_step(
    transcript: &mut Transcript,
    log_n: usize,
    level: usize,
    fold_count: usize,
    mu: usize,
    level_rate: usize,
    block_length: u64,
    query_count: usize,
    row_words: usize,
    leaf_words: usize,
    current_root: Digest,
    claim_in: E,
    lane_folds: usize,
    subspace: &Subspace,
    rounds: &[FoldRound],
    alphas: &[E],
    glued: &mut Vec<GluedClaim>,
    claims: &[StackClaim],
    scales: &[E],
    Ghost(ws_level_start): Ghost<SpecWhirState>,
    Ghost(st_level_start): Ghost<SpecState>,
    Ghost(lvl_sub): Ghost<Seq<SpecWhirLevel>>,
    Ghost(lanes_nat): Ghost<nat>,
) -> (res: Result<(Digest, E), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        MIN_STACKED_LOG <= log_n <= MAX_STACKED_LOG,
        1 <= fold_count <= INITIAL_FOLDING_FACTOR,
        2 <= mu <= 24,
        block_length >= 2,
        block_length as nat == pow2((mu + level_rate) as nat),
        1 <= query_count <= 256,
        row_words <= leaf_words,
        leaf_words as nat == (if level == 0 { pow2(fold_count as nat) } else { 2 * pow2(fold_count as nat) }),
        row_words as nat == (if level == 0 { lanes_nat } else { leaf_words as nat }),
        leaf_words <= usize::MAX / 8,
        subspace.wf(mu),
        rounds.len() == fold_count,
        alphas.len() + mu == log_n,
        forall|g: int| 0 <= g < old(glued)@.len() ==> (
            old(glued)@[g].fold_start + old(glued)@[g].mu == log_n &&
            old(glued)@[g].fold_start <= alphas.len() &&
            old(glued)@[g].weight.wf(old(glued)@[g].mu)
        ),
        lvl_sub.len() >= 2,
        lvl_sub[0] == (SpecWhirLevel { fold: fold_count as nat, log_inv_rate: level_rate as nat, queries: query_count as nat }),
        old(transcript).checked ==> (
            spec_fold_rounds(fold_count as nat, ws_level_start, st_level_start) ==
                Some((
                    SpecWhirState { claim: claim_in, alphas: alphas@, glued: glued_spec_view(old(glued)@) },
                    rounds_spec_view(rounds@),
                    old(transcript).spec_state(),
                ))
        ),
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        (old(transcript).checked && res is Err) ==> (
            spec_whir_levels(
                log_n as nat,
                lane_folds as nat,
                lanes_nat,
                stack_claims_spec_view(claims@),
                scales@,
                level as nat,
                lvl_sub,
                current_root.0@,
                ws_level_start,
                st_level_start,
            ) is None
        ),
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            (forall|g: int| 0 <= g < final(glued)@.len() ==> (
                final(glued)@[g].fold_start + final(glued)@[g].mu == log_n &&
                final(glued)@[g].fold_start <= alphas.len() &&
                final(glued)@[g].weight.wf(final(glued)@[g].mu)
            )) &&
            (old(transcript).checked ==> (
                spec_whir_levels(
                    log_n as nat,
                    lane_folds as nat,
                    lanes_nat,
                    stack_claims_spec_view(claims@),
                    scales@,
                    level as nat,
                    lvl_sub,
                    current_root.0@,
                    ws_level_start,
                    st_level_start,
                ) == spec_whir_levels(
                    log_n as nat,
                    lane_folds as nat,
                    lanes_nat,
                    stack_claims_spec_view(claims@),
                    scales@,
                    (level + 1) as nat,
                    lvl_sub.subrange(1, lvl_sub.len() as int),
                    res.unwrap().0.0@,
                    SpecWhirState { claim: res.unwrap().1, alphas: alphas@, glued: glued_spec_view(final(glued)@) },
                    final(transcript).spec_state(),
                )
            ))
        ),
{
    let halves = transcript.next_scalars(2)?;
    let next_root = Digest::from_halves(halves[0], halves[1]);
    let high = transcript.next_scalars(fold_count)?;
    let (ood_z, ood_value) = read_ood_point(transcript, mu, OOD_GRINDING_BITS)?;
    transcript.grind_check(QUERY_GRINDING_BITS)?;
    let queries = sample_queries(transcript, block_length, query_count)?;
    let lambda = transcript.sample();
    let query_weights = powers(lambda, queries.len());
    proof {
        lemma_spec_powers_eq(lambda, queries.len() as nat);
        assert(query_weights@ =~= spec_powers(lambda, queries.len() as nat));
    }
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
    let batched = compute_nonfinal_batched(
        level,
        fold_count,
        mu,
        leaf_words,
        subspace,
        high.as_slice(),
        rounds,
        queries.as_slice(),
        query_weights.as_slice(),
        words.as_slice(),
    );
    let ghost glued_before = glued_spec_view(glued@);
    let ghost ood_z_seq = ood_z@;
    let ghost queries_seq = queries@;
    let ghost qw_seq = query_weights@;
    let claim1 = claim_in.add_e(lambda.mul_e(ood_value));
    glued.push(GluedClaim {
        scalar: lambda,
        fold_start: alphas.len(),
        mu,
        weight: GluedWeight::Ood { z: ood_z },
    });
    let lambda2 = lambda.mul_e(lambda);
    let claim2 = claim1.add_e(lambda2.mul_e(batched));
    glued.push(GluedClaim {
        scalar: lambda2,
        fold_start: alphas.len(),
        mu,
        weight: GluedWeight::Induced { mu, queries, query_weights },
    });
    proof {
        let g1 = SpecGluedClaim {
            scalar: lambda,
            fold_start: alphas.len() as nat,
            weight: SpecGluedWeight::Eq { point: ood_z_seq },
        };
        let g2 = SpecGluedClaim {
            scalar: lambda2,
            fold_start: alphas.len() as nat,
            weight: SpecGluedWeight::Induced {
                message_log: mu as nat,
                queries: queries_seq,
                query_weights: qw_seq,
            },
        };
        assert(glued_spec_view(glued@) =~= glued_before.push(g1).push(g2));
        assert(next_root.0@ == spec_digest_from_halves(halves@[0], halves@[1]));
        if transcript.checked {
            let spec_rows = Seq::new(words@.len(), |i: int| words@[i]@);
            let rv = rounds_spec_view(rounds@);
            assert(Seq::new(queries_seq.len(), |i: int| {
                let what = spec_subspace_at(mu as nat, queries_seq[i]);
                let folded_row = spec_fold_row(spec_lanes_of(level as nat, words@[i]@), queries_seq[i], rv);
                let corr = e_mul_spec(spec_novel_eval(high@, what), E { c0: what[mu as int].0, c1: 0u64 });
                e_mul_spec(qw_seq[i], e_add_spec(folded_row, corr))
            }) =~= Seq::new(queries_seq.len(), |i: int| {
                let what = spec_subspace_at(mu as nat, queries_seq[i]);
                let folded_row = spec_fold_row(spec_lanes_of(level as nat, spec_rows[i]), queries_seq[i], rv);
                let corr = e_mul_spec(spec_novel_eval(high@, what), E { c0: what[mu as int].0, c1: 0u64 });
                e_mul_spec(qw_seq[i], e_add_spec(folded_row, corr))
            }));
        }
    }
    Ok((next_root, claim2))
}

fn compute_nonfinal_batched(
    level: usize,
    fold_count: usize,
    mu: usize,
    leaf_words: usize,
    subspace: &Subspace,
    high: &[E],
    rounds: &[FoldRound],
    queries: &[u64],
    query_weights: &[E],
    words: &[Vec<K>],
) -> (batched: E)
    requires
        queries.len() == words.len(),
        queries.len() == query_weights.len(),
        subspace.wf(mu),
        rounds.len() == fold_count,
        1 <= fold_count <= INITIAL_FOLDING_FACTOR,
        high.len() == fold_count,
        2 <= mu <= 24,
        leaf_words as nat == (if level == 0 { pow2(fold_count as nat) } else { 2 * pow2(fold_count as nat) }),
        forall|k: int| 0 <= k < words@.len() ==> words@[k].len() == leaf_words,
    ensures
        batched == e_sum_spec(Seq::new(queries@.len(), |i: int| {
            let what = spec_subspace_at(mu as nat, queries@[i]);
            let folded_row = spec_fold_row(spec_lanes_of(level as nat, words@[i]@), queries@[i], rounds_spec_view(rounds@));
            let corr = e_mul_spec(spec_novel_eval(high@, what), E { c0: what[mu as int].0, c1: 0u64 });
            e_mul_spec(query_weights@[i], e_add_spec(folded_row, corr))
        })),
{
    let ghost rv = rounds_spec_view(rounds@);
    let mut batched = E::ZERO;
    let mut qi: usize = 0;
    while qi < queries.len()
        invariant
            0 <= qi <= queries.len(),
            queries.len() == words.len(),
            queries.len() == query_weights.len(),
            rv == rounds_spec_view(rounds@),
            subspace.wf(mu),
            rounds.len() == fold_count,
            1 <= fold_count <= INITIAL_FOLDING_FACTOR,
            high.len() == fold_count,
            2 <= mu <= 24,
            leaf_words as nat == (if level == 0 { pow2(fold_count as nat) } else { 2 * pow2(fold_count as nat) }),
            forall|k: int| 0 <= k < words@.len() ==> words@[k].len() == leaf_words,
            batched == e_sum_spec(Seq::new(qi as nat, |i: int| {
                let what = spec_subspace_at(mu as nat, queries@[i]);
                let folded_row = spec_fold_row(spec_lanes_of(level as nat, words@[i]@), queries@[i], rv);
                let corr = e_mul_spec(spec_novel_eval(high@, what), E { c0: what[mu as int].0, c1: 0u64 });
                e_mul_spec(query_weights@[i], e_add_spec(folded_row, corr))
            })),
        decreases queries.len() - qi,
    {
        let x = K(queries[qi]);
        let what = subspace.at(x);
        proof {
            reveal_with_fuel(pow2, 4);
            lemma_pow2_mono(3, (mu + 1) as nat);
            assert(pow2(3) == 8);
        }
        let correction = novel_eval(high, what.as_slice()).mul_k(what[mu]);
        let folded_val = fold_row(lanes_of_row(level, words[qi].as_slice(), fold_count), x, rounds);
        batched = batched.add_e(query_weights[qi].mul_e(folded_val.add_e(correction)));
        proof {
            let s_next = Seq::new((qi + 1) as nat, |i: int| {
                let wi = spec_subspace_at(mu as nat, queries@[i]);
                let fr = spec_fold_row(spec_lanes_of(level as nat, words@[i]@), queries@[i], rv);
                let co = e_mul_spec(spec_novel_eval(high@, wi), E { c0: wi[mu as int].0, c1: 0u64 });
                e_mul_spec(query_weights@[i], e_add_spec(fr, co))
            });
            assert(s_next.drop_last() =~= Seq::new(qi as nat, |i: int| {
                let wi = spec_subspace_at(mu as nat, queries@[i]);
                let fr = spec_fold_row(spec_lanes_of(level as nat, words@[i]@), queries@[i], rv);
                let co = e_mul_spec(spec_novel_eval(high@, wi), E { c0: wi[mu as int].0, c1: 0u64 });
                e_mul_spec(query_weights@[i], e_add_spec(fr, co))
            }));
        }
        qi = qi + 1;
    }
    batched
}

fn check_whir_final_queries(
    level: usize,
    fold_count: usize,
    mu: usize,
    low_len: usize,
    leaf_words: usize,
    subspace: &Subspace,
    rounds: &[FoldRound],
    queries: &[u64],
    words: &[Vec<K>],
    folded: &[E],
) -> (res: Result<(), VerifierError>)
    requires
        level >= 1,
        1 <= fold_count <= SUBSEQUENT_FOLDING_FACTOR,
        2 <= mu <= RESIDUAL_MAX_LOG,
        low_len as nat == pow2(mu as nat),
        folded.len() == low_len + fold_count,
        leaf_words as nat == 2 * pow2(fold_count as nat),
        subspace.wf(mu),
        rounds.len() == fold_count,
        queries.len() == words.len(),
        forall|k: int| 0 <= k < words@.len() ==> words@[k].len() == leaf_words,
    ensures
        res is Ok <==> spec_whir_final_queries_ok(
            level as nat,
            mu as nat,
            queries@,
            Seq::new(words@.len(), |i: int| words@[i]@),
            rounds_spec_view(rounds@),
            folded@,
        ),
{
    let ghost rows_v = Seq::new(words@.len(), |i: int| words@[i]@);
    let ghost rv = rounds_spec_view(rounds@);
    let mut qi: usize = 0;
    while qi < queries.len()
        invariant
            0 <= qi <= queries.len(),
            queries.len() == words.len(),
            rows_v == Seq::new(words@.len(), |i: int| words@[i]@),
            rv == rounds_spec_view(rounds@),
            subspace.wf(mu),
            rounds.len() == fold_count,
            level >= 1,
            1 <= fold_count <= SUBSEQUENT_FOLDING_FACTOR,
            2 <= mu <= RESIDUAL_MAX_LOG,
            folded.len() == low_len + fold_count,
            low_len as nat == pow2(mu as nat),
            leaf_words as nat == 2 * pow2(fold_count as nat),
            forall|k: int| 0 <= k < words@.len() ==> words@[k].len() == leaf_words,
            forall|k: int| 0 <= k < qi ==>
                spec_fold_row(spec_lanes_of(level as nat, rows_v[k]), queries@[k], rv) ==
                    spec_novel_eval(folded@, spec_subspace_at(mu as nat, queries@[k])),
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
        if !value.eq_e(novel_eval(folded, what.as_slice())) {
            proof {
                reveal(spec_whir_final_queries_ok);
                assert(!(forall|i: int| 0 <= i < queries@.len() ==>
                    spec_fold_row(spec_lanes_of(level as nat, rows_v[i]), queries@[i], rv) ==
                        spec_novel_eval(folded@, spec_subspace_at(mu as nat, queries@[i]))));
            }
            return Err(VerifierError::WhirFinalQuery);
        }
        qi = qi + 1;
    }
    proof {
        reveal(spec_whir_final_queries_ok);
    }
    Ok(())
}

fn check_whir_terminal(
    log_n: usize,
    mu: usize,
    low_len: usize,
    lane_folds: usize,
    alphas: &[E],
    tail: &[E],
    term_claim: E,
    folded: &[E],
    glued: &[GluedClaim],
    claims: &[StackClaim],
    scales: &[E],
) -> (res: Result<(), VerifierError>)
    requires
        MIN_STACKED_LOG <= log_n <= MAX_STACKED_LOG,
        2 <= mu <= RESIDUAL_MAX_LOG,
        low_len as nat == pow2(mu as nat),
        low_len <= folded.len(),
        lane_folds == INITIAL_FOLDING_FACTOR,
        alphas.len() + mu == log_n,
        tail.len() == mu,
        claims.len() == scales.len(),
        forall|i: int| 0 <= i < claims@.len() ==> (#[trigger] claims@[i]).wf(log_n),
        forall|g: int| 0 <= g < glued@.len() ==> (
            glued@[g].fold_start + glued@[g].mu == log_n &&
            glued@[g].weight.wf(glued@[g].mu)
        ),
    ensures
        res is Ok <==> ({
            let point = alphas@ + tail@;
            let rotated = point.subrange(lane_folds as int, point.len() as int) + point.subrange(0, lane_folds as int);
            let base_w = spec_eval_basis(stack_claims_spec_view(claims@), scales@, rotated);
            let gv = glued_spec_view(glued@);
            let glued_sum = e_sum_spec(Seq::new(gv.len(), |i: int| {
                let g = gv[i];
                e_mul_spec(g.scalar, spec_eval_glued_weight(g.weight, point.subrange(g.fold_start as int, point.len() as int)))
            }));
            let weight = e_add_spec(base_w, glued_sum);
            let low_eval = mle_eval_spec(folded@.subrange(0, pow2(mu as nat) as int), tail@);
            e_mul_spec(weight, low_eval) == term_claim
        }),
{
    let mut point: Vec<E> = Vec::new();
    let mut ai: usize = 0;
    while ai < alphas.len()
        invariant
            0 <= ai <= alphas.len(),
            point@ == alphas@.subrange(0, ai as int),
        decreases alphas.len() - ai,
    {
        point.push(alphas[ai]);
        ai = ai + 1;
    }
    let mut tj: usize = 0;
    while tj < tail.len()
        invariant
            0 <= tj <= tail.len(),
            point@ == alphas@ + tail@.subrange(0, tj as int),
        decreases tail.len() - tj,
    {
        point.push(tail[tj]);
        tj = tj + 1;
    }
    proof {
        assert(tail@.subrange(0, tail.len() as int) =~= tail@);
        assert(point@ =~= alphas@ + tail@);
    }
    let mut rotated: Vec<E> = Vec::new();
    let mut r1: usize = lane_folds;
    while r1 < point.len()
        invariant
            lane_folds <= r1 <= point.len(),
            point.len() == log_n,
            rotated@ == point@.subrange(lane_folds as int, r1 as int),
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
            rotated@ == point@.subrange(lane_folds as int, point.len() as int) + point@.subrange(0, r2 as int),
        decreases lane_folds - r2,
    {
        rotated.push(point[r2]);
        r2 = r2 + 1;
    }
    let base_w = evaluate_stacked_basis(claims, scales, rotated.as_slice(), log_n);
    let mut glued_sum = E::ZERO;
    let ghost gv = glued_spec_view(glued@);
    let mut gi: usize = 0;
    while gi < glued.len()
        invariant
            0 <= gi <= glued.len(),
            point.len() == log_n,
            gv == glued_spec_view(glued@),
            forall|g: int| 0 <= g < glued@.len() ==> (
                glued@[g].fold_start + glued@[g].mu == log_n &&
                glued@[g].weight.wf(glued@[g].mu)
            ),
            glued_sum == e_sum_spec(Seq::new(gi as nat, |i: int| {
                let g = gv[i];
                e_mul_spec(g.scalar, spec_eval_glued_weight(g.weight, point@.subrange(g.fold_start as int, point@.len() as int)))
            })),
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
                suffix@ == point@.subrange(gc.fold_start as int, si as int),
            decreases point.len() - si,
        {
            suffix.push(point[si]);
            si = si + 1;
        }
        let w_val = gc.weight.eval(suffix.as_slice(), gc.mu)?;
        glued_sum = glued_sum.add_e(gc.scalar.mul_e(w_val));
        proof {
            let s_next = Seq::new((gi + 1) as nat, |i: int| {
                let g = gv[i];
                e_mul_spec(g.scalar, spec_eval_glued_weight(g.weight, point@.subrange(g.fold_start as int, point@.len() as int)))
            });
            assert(s_next.drop_last() =~= Seq::new(gi as nat, |i: int| {
                let g = gv[i];
                e_mul_spec(g.scalar, spec_eval_glued_weight(g.weight, point@.subrange(g.fold_start as int, point@.len() as int)))
            }));
        }
        gi = gi + 1;
    }
    let weight = base_w.add_e(glued_sum);
    let mut low_folded: Vec<E> = Vec::new();
    let mut li: usize = 0;
    while li < low_len
        invariant
            0 <= li <= low_len <= folded.len(),
            low_folded@ == folded@.subrange(0, li as int),
        decreases low_len - li,
    {
        low_folded.push(folded[li]);
        li = li + 1;
    }
    let low_eval = multilinear_eval(low_folded.as_slice(), tail)?;
    let terminal = weight.mul_e(low_eval);
    require(terminal.eq_e(term_claim), VerifierError::WhirTerminal)
}

fn verify_whir_final_level(
    transcript: &mut Transcript,
    log_n: usize,
    level: usize,
    fold_count: usize,
    mu: usize,
    level_rate: usize,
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
    Ghost(ws_level_start): Ghost<SpecWhirState>,
    Ghost(st_level_start): Ghost<SpecState>,
    Ghost(lvl_sub): Ghost<Seq<SpecWhirLevel>>,
    Ghost(lanes_nat): Ghost<nat>,
) -> (res: Result<(), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        MIN_STACKED_LOG <= log_n <= MAX_STACKED_LOG,
        level >= 1,
        1 <= fold_count <= SUBSEQUENT_FOLDING_FACTOR,
        2 <= mu <= RESIDUAL_MAX_LOG,
        block_length >= 2,
        block_length as nat == pow2((mu + level_rate) as nat),
        1 <= query_count <= 256,
        row_words == leaf_words,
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
        lvl_sub.len() == 1,
        lvl_sub[0] == (SpecWhirLevel { fold: fold_count as nat, log_inv_rate: level_rate as nat, queries: query_count as nat }),
        old(transcript).checked ==> (
            spec_fold_rounds(fold_count as nat, ws_level_start, st_level_start) ==
                Some((
                    SpecWhirState { claim, alphas: alphas@, glued: glued_spec_view(glued@) },
                    rounds_spec_view(rounds@),
                    old(transcript).spec_state(),
                ))
        ),
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        old(transcript).checked ==> (
            res is Ok <==> spec_whir_levels(
                log_n as nat,
                lane_folds as nat,
                lanes_nat,
                stack_claims_spec_view(claims@),
                scales@,
                level as nat,
                lvl_sub,
                current_root.0@,
                ws_level_start,
                st_level_start,
            ) is Some
        ),
        (old(transcript).checked && res is Ok) ==> (
            spec_whir_levels(
                log_n as nat,
                lane_folds as nat,
                lanes_nat,
                stack_claims_spec_view(claims@),
                scales@,
                level as nat,
                lvl_sub,
                current_root.0@,
                ws_level_start,
                st_level_start,
            ) == Some(final(transcript).spec_state())
        ),
        res is Ok ==> final(transcript).sponge.ground is None,
{
    proof {
        lemma_pow2_u64_shift(mu as nat);
        lemma_pow2_mono(mu as nat, RESIDUAL_MAX_LOG as nat);
        lemma_pow2_u64_shift(5);
        assert((1u64 << 5u64) == 32u64) by (bit_vector);
        assert(lvl_sub.subrange(1, lvl_sub.len() as int) =~= Seq::<SpecWhirLevel>::empty());
    }
    let low_len: usize = (1u64 << (mu as u64)) as usize;
    let folded = transcript.next_scalars(low_len + fold_count)?;
    transcript.grind_check(QUERY_GRINDING_BITS)?;
    let queries = sample_queries(transcript, block_length, query_count)?;
    let words = transcript.merkle(current_root, block_length, queries.as_slice(), row_words, leaf_words)?;
    let ghost rows_v = Seq::new(words@.len(), |i: int| words@[i]@);
    let ghost rv = rounds_spec_view(rounds@);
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
        check_whir_final_queries(
            level,
            fold_count,
            mu,
            low_len,
            leaf_words,
            subspace,
            rounds,
            queries.as_slice(),
            words.as_slice(),
            folded.as_slice(),
        )?;
    }
    let mut tail_eqs: Vec<Option<E>> = Vec::new();
    let mut ti: usize = 0;
    while ti < mu
        invariant
            0 <= ti <= mu,
            tail_eqs@ == Seq::new(ti as nat, |_i: int| None::<E>),
        decreases mu - ti,
    {
        tail_eqs.push(None);
        ti = ti + 1;
    }
    let (tail, term_claim) = sumcheck(transcript, claim, 3, tail_eqs.as_slice())?;
    if !transcript.checked() {
        return Ok(());
    }
    check_whir_terminal(
        log_n,
        mu,
        low_len,
        lane_folds,
        alphas,
        tail.as_slice(),
        term_claim,
        folded.as_slice(),
        glued,
        claims,
        scales,
    )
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
