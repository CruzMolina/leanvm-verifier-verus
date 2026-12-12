//! Verified instruction tables, degree-<=2 symbolic `Form` algebra, Keccak cell-lane packing,
//! `q_keccak` spare-slot disjointness, and committed stack layout.
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/layout.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::bytecode::Bytecode;
use crate::error::{VerifierError, require};
use crate::field::{
    E, e_add_spec, e_mul_spec, e_one, e_zero, pow2,
    lemma_e_add_assoc, lemma_e_add_comm, lemma_e_add_zero,
    lemma_e_mul_assoc, lemma_e_mul_comm, lemma_e_mul_distrib_left, lemma_e_mul_distrib_right,
    lemma_e_mul_one, lemma_e_mul_zero,
};
use crate::hash::{ROUNDS, STATE_LANES, keccak_f};
use crate::keccak::{KeccakShape, log2_ceil_keccak_slots};
use crate::multilinear::{
    Placement, e_sum_spec, lemma_e_sum_concat,
    lemma_pow2_add_ml, lemma_pow2_mono, lemma_pow2_pos, lemma_pow2_u64_shift,
    log2_ceil, log2_strict, stack_offsets_with_total,
};
use crate::protocol_spec::{
    SpecBusBlock, SpecForm, SpecLayout, SpecPlacement, lemma_spec_form_add_eval,
    lemma_spec_form_add_scaled_eval, lemma_spec_form_col_eval, lemma_spec_form_const_eval,
    lemma_spec_form_prod_eval, lemma_spec_form_sum_empty, lemma_spec_form_sum_snoc,
    lemma_spec_form_zero_eval, lemma_spec_log2_ceil_unique, lemma_spec_log2_strict_none,
    lemma_spec_log2_strict_some, lemma_spec_stack_offsets_eq, spec_build_layout,
    spec_collect_bus_blocks_side, spec_column_kappas, spec_committed_lanes, spec_flush_bytecode,
    spec_flush_counted, spec_flush_memory, spec_flush_memory_cols, spec_flush_memory_if,
    spec_flush_state_derived, spec_flush_state_step, spec_form_add, spec_form_add_scaled,
    spec_form_col, spec_form_const, spec_form_eval, spec_form_prod, spec_form_sum,
    spec_form_zero, spec_gpow, spec_is_keccak_output_col, spec_keccak_cell_lanes,
    spec_layout_limb, spec_qkeccak_slot, spec_sep_bytecode, spec_sep_mem, spec_sep_state,
    spec_stack_offsets, spec_stacked_block_cols, spec_table_constraints, spec_table_count_cols,
    spec_table_flush_pairs, spec_table_log_floor, spec_table_padding, spec_table_width,
};
use crate::whir::INITIAL_FOLDING_FACTOR;

verus! {

pub const BUS_BITS: usize = 4; // bus communicates tuples of 2^BUS_BITS = 16 field elements
pub const TAG: [u8; 9] = *b"leanvm-v1";

// The columns no instruction table owns. They come first in the global column numbering, the tables after.
pub const NUM_GLOBAL_COLUMNS: usize = 5;
pub const MEMORY_0: usize = 0;
pub const MEMORY_1: usize = 1;
pub const MEMORY_FINAL_COUNTERS: usize = 2;
pub const BYTECODE_FINAL_COUNTERS: usize = 3;
pub const QKECCAK: usize = 4;

pub const K_BITS: usize = 64;

pub const KECCAK_DEPTH: usize = 12;
pub const KECCAK_MIN_STEPS_LOG: usize = 9;

pub const MAX_TABLE_LOG: usize = 30;
pub const MIN_LOG_MEMORY: usize = 1;
pub const MAX_LOG_MEMORY: usize = 30;
pub const MAX_LOG_BYTECODE: usize = 30;
pub const MIN_STACKED_LOG: usize = 16;
pub const MAX_STACKED_LOG: usize = 30;

/// Domain separators (§sec:arith).
pub const SEP_STATE: E = E::ONE;
pub const SEP_MEM: E = E::GEN;
pub const SEP_BYTECODE: E = E { c0: 4, c1: 0 };

pub const OP_XOR: usize = 0;
pub const OP_MUL: usize = 1;
pub const OP_SET: usize = 2;
pub const OP_DEREF: usize = 3;
pub const OP_JUMP: usize = 4;
pub const OP_KECCAK: usize = 5;
pub const N_TABLES: usize = 6;

pub const KECCAK_CELLS: usize = 13;
pub const KECCAK_HEAD_LEN: usize = 15;
pub const KECCAK_IN: usize = KECCAK_HEAD_LEN; // 15
pub const KECCAK_OUT: usize = KECCAK_IN + STATE_LANES; // 40
pub const KECCAK_CNT: usize = KECCAK_OUT + STATE_LANES; // 65
pub const KECCAK_CNT_BC: usize = KECCAK_CNT + 2 * KECCAK_CELLS; // 91

pub const TABLE_WIDTHS: [usize; N_TABLES] = [13, 13, 7, 14, 14, KECCAK_CNT_BC + 1];
// Bases: [5, 18, 31, 38, 52, 66]; total columns = 66 + 92 = 158.
pub const GLOBAL_COLUMN_BASES: [usize; N_TABLES] = [5, 18, 31, 38, 52, 66];
pub const TOTAL_COLUMNS: usize = 66 + KECCAK_CNT_BC + 1; // 158
pub const TABLE_LOG_FLOORS: [usize; N_TABLES] = [0, 0, 0, 0, 0, KECCAK_MIN_STEPS_LOG];

/// Slots of the run the committed states occupy (`25 * (24 / 12) = 50`), and the spare slots (`64 - 50 = 14`).
pub const QKECCAK_SLOTS: usize = STATE_LANES * (ROUNDS / KECCAK_DEPTH); // 50
pub const QKECCAK_SPARE: usize = 64 - QKECCAK_SLOTS; // 14

// ============================================================================
// Verified Symbolic Degree-<=2 Polynomial `Form` + Exact Linearity Proof
// ============================================================================

/// A monomial of degree 0, 1, or 2 over a table's local column indices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Monomial {
    Const,
    Var(usize),
    Prod(usize, usize),
}

impl Monomial {
    pub open spec fn wf(&self, width: usize) -> bool {
        match *self {
            Monomial::Const => true,
            Monomial::Var(i) => i < width,
            Monomial::Prod(a, b) => a < width && b < width,
        }
    }

    pub open spec fn eval_spec(&self, col: Seq<E>) -> E {
        match *self {
            Monomial::Const => e_one(),
            Monomial::Var(i) => col[i as int],
            Monomial::Prod(a, b) => e_mul_spec(col[a as int], col[b as int]),
        }
    }

    pub fn eval(&self, col: &[E]) -> (out: E)
        requires
            self.wf(col.len()),
        ensures
            out == self.eval_spec(col@),
    {
        match *self {
            Monomial::Const => E::ONE,
            Monomial::Var(i) => col[i],
            Monomial::Prod(a, b) => col[a].mul_e(col[b]),
        }
    }
}

/// A polynomial of degree at most 2 in a table's columns, represented as a list of `(Monomial, E)` terms.
#[derive(Clone, Debug)]
pub struct Form {
    pub terms: Vec<(Monomial, E)>,
}

pub open spec fn form_eval_seq(terms: Seq<(Monomial, E)>, col: Seq<E>) -> E {
    e_sum_spec(Seq::new(terms.len(), |i: int| e_mul_spec(terms[i].1, terms[i].0.eval_spec(col))))
}

pub open spec fn form_wf_seq(terms: Seq<(Monomial, E)>, width: usize) -> bool {
    forall|i: int| 0 <= i < terms.len() ==> terms[i].0.wf(width)
}

impl Form {
    pub open spec fn wf(&self, width: usize) -> bool {
        form_wf_seq(self.terms@, width)
    }

    pub open spec fn eval_spec(&self, col: Seq<E>) -> E {
        form_eval_seq(self.terms@, col)
    }

    pub fn zero() -> (out: Self)
        ensures
            forall|w: usize| #[trigger] out.wf(w),
            forall|col: Seq<E>| out.eval_spec(col) == e_zero(),
    {
        Form { terms: Vec::new() }
    }

    pub fn single(m: Monomial, c: E) -> (out: Self)
        ensures
            forall|w: usize| m.wf(w) ==> #[trigger] out.wf(w),
            forall|col: Seq<E>| out.eval_spec(col) == e_mul_spec(c, m.eval_spec(col)),
    {
        let mut terms: Vec<(Monomial, E)> = Vec::new();
        terms.push((m, c));
        proof {
            assert forall|col: Seq<E>| form_eval_seq(terms@, col) == e_mul_spec(c, m.eval_spec(col)) by {
                reveal_with_fuel(e_sum_spec, 2);
                lemma_e_add_comm(e_zero(), e_mul_spec(c, m.eval_spec(col)));
                lemma_e_add_zero(e_mul_spec(c, m.eval_spec(col)));
            };
        }
        Form { terms }
    }

    /// Universal linearity of `Form::add_scaled`:
    /// For ALL column evaluation vectors `col`,
    ///     `final(self).eval(col) == old(self).eval(col) + weight * other.eval(col)`!
    pub fn add_scaled(&mut self, other: &Form, weight: E)
        ensures
            forall|w: usize| old(self).wf(w) && other.wf(w) ==> #[trigger] final(self).wf(w),
            forall|col: Seq<E>| final(self).eval_spec(col) ==
                e_add_spec(old(self).eval_spec(col), e_mul_spec(weight, other.eval_spec(col))),
    {
        let ghost orig = self.terms@;
        let n = other.terms.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n == other.terms.len(),
                self.terms.len() == orig.len() + i,
                forall|k: int| 0 <= k < orig.len() ==> self.terms@[k] == orig[k],
                forall|k: int| 0 <= k < i ==> (
                    self.terms@[orig.len() + k].0 == other.terms@[k].0 &&
                    self.terms@[orig.len() + k].1 == e_mul_spec(weight, other.terms@[k].1)
                ),
            decreases n - i,
        {
            let (m, c) = other.terms[i];
            self.terms.push((m, weight.mul_e(c)));
            i = i + 1;
        }
        proof {
            assert forall|w: usize| form_wf_seq(orig, w) && other.wf(w) implies self.wf(w) by {
                assert forall|k: int| 0 <= k < self.terms@.len() implies self.terms@[k].0.wf(w) by {
                    if k < orig.len() as int {
                        assert(self.terms@[k] == orig[k]);
                    } else {
                        let j = k - orig.len() as int;
                        assert(self.terms@[orig.len() + j].0 == other.terms@[j].0);
                    }
                };
            };
            assert forall|col: Seq<E>| self.eval_spec(col) ==
                e_add_spec(form_eval_seq(orig, col), e_mul_spec(weight, other.eval_spec(col)))
            by {
                let s_orig = Seq::new(orig.len(), |k: int| e_mul_spec(orig[k].1, orig[k].0.eval_spec(col)));
                let s_other = Seq::new(other.terms@.len(), |k: int| e_mul_spec(other.terms@[k].1, other.terms@[k].0.eval_spec(col)));
                let s_scaled = Seq::new(other.terms@.len(), |k: int| e_mul_spec(weight, s_other[k]));
                let s_new = Seq::new(self.terms@.len(), |k: int| e_mul_spec(self.terms@[k].1, self.terms@[k].0.eval_spec(col)));
                assert forall|k: int| 0 <= k < other.terms@.len() implies
                    e_mul_spec(e_mul_spec(weight, other.terms@[k].1), other.terms@[k].0.eval_spec(col)) == s_scaled[k]
                by {
                    lemma_e_mul_assoc(weight, other.terms@[k].1, other.terms@[k].0.eval_spec(col));
                };
                assert(s_new =~= s_orig + s_scaled);
                lemma_e_sum_concat(s_orig, s_scaled);
                lemma_e_sum_scale_left_form(weight, s_other);
            };
        }
    }

    pub fn add_form(mut self, other: &Form) -> (out: Form)
        ensures
            forall|w: usize| self.wf(w) && other.wf(w) ==> out.wf(w),
            forall|col: Seq<E>| out.eval_spec(col) == e_add_spec(self.eval_spec(col), other.eval_spec(col)),
    {
        self.add_scaled(other, E::ONE);
        proof {
            assert forall|col: Seq<E>| e_mul_spec(e_one(), other.eval_spec(col)) == other.eval_spec(col) by {
                lemma_e_mul_comm(e_one(), other.eval_spec(col));
                lemma_e_mul_one(other.eval_spec(col));
            };
        }
        self
    }

    pub fn clone_form(&self) -> (out: Form)
        ensures
            out.terms@ == self.terms@,
            forall|cols: Seq<E>| #[trigger] out.eval_spec(cols) == self.eval_spec(cols),
            forall|w: usize| self.wf(w) ==> #[trigger] out.wf(w),
            forall|sf: SpecForm, w: nat| form_equiv(*self, sf, w) ==> #[trigger] form_equiv(out, sf, w),
    {
        let mut terms: Vec<(Monomial, E)> = Vec::new();
        let mut i: usize = 0;
        while i < self.terms.len()
            invariant
                0 <= i <= self.terms.len(),
                terms@ == self.terms@.subrange(0, i as int),
            decreases self.terms.len() - i,
        {
            terms.push(self.terms[i]);
            i = i + 1;
        }
        let out = Form { terms };
        proof {
            assert(self.terms@.subrange(0, self.terms.len() as int) =~= self.terms@);
            assert forall|cols: Seq<E>| #[trigger] out.eval_spec(cols) == self.eval_spec(cols) by {
                assert(out.terms@ == self.terms@);
            };
            assert forall|sf: SpecForm, w: nat| form_equiv(*self, sf, w) implies #[trigger] form_equiv(out, sf, w) by {
                assert forall|cols: Seq<E>| cols.len() == w implies #[trigger] out.eval_spec(cols) == spec_form_eval(sf, cols) by {
                    assert(self.eval_spec(cols) == spec_form_eval(sf, cols));
                };
            };
        }
        out
    }

    pub fn evaluate(&self, column: &[E]) -> (out: E)
        requires
            self.wf(column.len()),
        ensures
            out == self.eval_spec(column@),
    {
        let mut acc = E::ZERO;
        let mut i: usize = 0;
        while i < self.terms.len()
            invariant
                0 <= i <= self.terms.len(),
                self.wf(column.len()),
                acc == e_sum_spec(Seq::new(i as nat, |k: int|
                    e_mul_spec(self.terms@[k].1, self.terms@[k].0.eval_spec(column@))
                )),
            decreases self.terms.len() - i,
        {
            let (m, c) = self.terms[i];
            acc = acc.add_e(c.mul_e(m.eval(column)));
            proof {
                let s_next = Seq::new((i + 1) as nat, |k: int|
                    e_mul_spec(self.terms@[k].1, self.terms@[k].0.eval_spec(column@))
                );
                assert(s_next.drop_last() =~= Seq::new(i as nat, |k: int|
                    e_mul_spec(self.terms@[k].1, self.terms@[k].0.eval_spec(column@))
                ));
            }
            i = i + 1;
        }
        acc
    }
}

pub open spec fn old_eval(f: Form) -> E { e_zero() }

proof fn lemma_e_sum_scale_left_form(w: E, xs: Seq<E>)
    ensures
        e_sum_spec(Seq::new(xs.len(), |i: int| e_mul_spec(w, xs[i]))) == e_mul_spec(w, e_sum_spec(xs)),
    decreases xs.len(),
{
    if xs.len() == 0 {
        lemma_e_mul_zero(w);
    } else {
        let x1 = xs.drop_last();
        lemma_e_sum_scale_left_form(w, x1);
        let scaled = Seq::new(xs.len(), |i: int| e_mul_spec(w, xs[i]));
        assert(scaled.drop_last() =~= Seq::new(x1.len(), |i: int| e_mul_spec(w, x1[i])));
        lemma_e_mul_distrib_right(w, e_sum_spec(x1), xs.last());
    }
}

pub open spec fn form_equiv(f: Form, sf: SpecForm, width: nat) -> bool {
    forall|cols: Seq<E>| cols.len() == width ==> #[trigger] f.eval_spec(cols) == spec_form_eval(sf, cols)
}

pub open spec fn form_vec_equiv(fs: Seq<Form>, sfs: Seq<SpecForm>, width: nat) -> bool {
    fs.len() == sfs.len() &&
    forall|j: int| 0 <= j < fs.len() ==> #[trigger] form_equiv(fs[j], sfs[j], width)
}

pub open spec fn flushes_match_pairs(fl: Flushes, pairs: Seq<(Seq<SpecForm>, Seq<SpecForm>)>, width: nat) -> bool {
    fl.push.len() == pairs.len() &&
    fl.pull.len() == pairs.len() &&
    forall|i: int| 0 <= i < pairs.len() ==> (
        #[trigger] form_vec_equiv(fl.push@[i]@, pairs[i].0, width) &&
        form_vec_equiv(fl.pull@[i]@, pairs[i].1, width)
    )
}

pub open spec fn opt_usize_to_nat(o: Option<usize>) -> Option<nat> {
    match o {
        None => None,
        Some(v) => Some(v as nat),
    }
}

pub open spec fn bus_block_equiv(b: BusBlock, sb: SpecBusBlock) -> bool {
    b.log_rows as nat == sb.log_rows &&
    b.rows as nat == sb.rows &&
    b.owner as nat == sb.owner &&
    form_vec_equiv(b.coordinates@, sb.coordinates, spec_table_width(sb.owner))
}

pub open spec fn bus_blocks_equiv(bs: Seq<BusBlock>, sbs: Seq<SpecBusBlock>) -> bool {
    bs.len() == sbs.len() &&
    forall|i: int| 0 <= i < bs.len() ==> #[trigger] bus_block_equiv(bs[i], sbs[i])
}

pub open spec fn placement_spec_view(p: Placement) -> SpecPlacement {
    SpecPlacement {
        variables: p.variables as nat,
        index: p.index as nat,
    }
}

pub open spec fn placement_opt_match(p: Option<Placement>, sp: Option<SpecPlacement>) -> bool {
    match (p, sp) {
        (None, None) => true,
        (Some(p0), Some(sp0)) => placement_spec_view(p0) == sp0,
        _ => false,
    }
}

pub open spec fn placements_match_spec(ps: Seq<Option<Placement>>, sps: Seq<Option<SpecPlacement>>) -> bool {
    ps.len() == sps.len() &&
    forall|i: int| 0 <= i < ps.len() ==> #[trigger] placement_opt_match(ps[i], sps[i])
}

pub open spec fn layout_matches_spec<'a>(l: Layout<'a>, sl: SpecLayout) -> bool {
    l.log_memory as nat == sl.log_memory &&
    l.log_bytecode as nat == sl.log_bytecode &&
    bus_blocks_equiv(l.push@, sl.push) &&
    bus_blocks_equiv(l.pull@, sl.pull) &&
    bus_blocks_equiv(l.count@, sl.count) &&
    placements_match_spec(l.placements@, sl.placements) &&
    l.stack_log as nat == sl.stack_log &&
    l.stack_lanes as nat == sl.stack_lanes &&
    l.table_log_heights@.len() == sl.table_log_heights.len() &&
    (forall|i: int| 0 <= i < l.table_log_heights@.len() ==> l.table_log_heights@[i] as nat == sl.table_log_heights[i]) &&
    (forall|i: int| 0 <= i < N_TABLES ==> l.tables@[i].padding@ == spec_table_padding(i as nat))
}

pub proof fn lemma_form_equiv_zero(f: Form, width: nat)
    requires
        forall|cols: Seq<E>| cols.len() == width ==> f.eval_spec(cols) == e_zero(),
    ensures
        form_equiv(f, spec_form_zero(), width),
{
    assert forall|cols: Seq<E>| cols.len() == width implies #[trigger] f.eval_spec(cols) == spec_form_eval(spec_form_zero(), cols) by {
        lemma_spec_form_zero_eval(cols);
    };
}

pub proof fn lemma_form_equiv_add_scaled(f0: Form, f1: Form, o: Form, sf0: SpecForm, so: SpecForm, w: E, width: nat)
    requires
        form_equiv(f0, sf0, width),
        form_equiv(o, so, width),
        forall|cols: Seq<E>| f1.eval_spec(cols) == e_add_spec(f0.eval_spec(cols), e_mul_spec(w, o.eval_spec(cols))),
    ensures
        form_equiv(f1, spec_form_add_scaled(sf0, so, w), width),
{
    assert forall|cols: Seq<E>| cols.len() == width implies #[trigger] f1.eval_spec(cols) == spec_form_eval(spec_form_add_scaled(sf0, so, w), cols) by {
        lemma_spec_form_add_scaled_eval(sf0, so, w, cols);
    };
}

pub fn gpow(index: u64) -> (out: E)
    ensures
        out == crate::field::e_pow_spec(E::GEN, index as nat),
        out == spec_gpow(index as nat),
{
    E::GEN.pow(index)
}

pub fn constant(value: E) -> (out: Form)
    ensures
        forall|w: usize| #[trigger] out.wf(w),
        forall|cols: Seq<E>| #[trigger] out.eval_spec(cols) == value,
        forall|cols: Seq<E>| #[trigger] out.eval_spec(cols) == spec_form_eval(spec_form_const(value), cols),
{
    let out = Form::single(Monomial::Const, value);
    proof {
        assert forall|cols: Seq<E>| out.eval_spec(cols) == value && out.eval_spec(cols) == spec_form_eval(spec_form_const(value), cols) by {
            lemma_e_mul_one(value);
            lemma_spec_form_const_eval(value, cols);
        };
    }
    out
}

fn col(index: usize, exponent: u64) -> (out: Form)
    ensures
        forall|w: usize| index < w ==> #[trigger] out.wf(w),
        forall|cols: Seq<E>| (index as int) < cols.len() ==> #[trigger] out.eval_spec(cols) == e_mul_spec(spec_gpow(exponent as nat), cols[index as int]),
        forall|cols: Seq<E>| (index as int) < cols.len() ==> #[trigger] out.eval_spec(cols) == spec_form_eval(spec_form_col(index as nat, exponent as nat), cols),
{
    let out = Form::single(Monomial::Var(index), gpow(exponent));
    proof {
        assert forall|cols: Seq<E>| (index as int) < cols.len() implies
            out.eval_spec(cols) == spec_form_eval(spec_form_col(index as nat, exponent as nat), cols)
        by {
            lemma_spec_form_col_eval(index as nat, exponent as nat, cols);
        };
    }
    out
}

fn prod(a: usize, b: usize, exponent: u64) -> (out: Form)
    ensures
        forall|w: usize| a < w && b < w ==> #[trigger] out.wf(w),
        forall|cols: Seq<E>| (a as int) < cols.len() && (b as int) < cols.len() ==>
            #[trigger] out.eval_spec(cols) == e_mul_spec(spec_gpow(exponent as nat), e_mul_spec(cols[a as int], cols[b as int])),
        forall|cols: Seq<E>| (a as int) < cols.len() && (b as int) < cols.len() ==>
            #[trigger] out.eval_spec(cols) == spec_form_eval(spec_form_prod(a as nat, b as nat, exponent as nat), cols),
{
    let lo = if a <= b { a } else { b };
    let hi = if a <= b { b } else { a };
    let out = Form::single(Monomial::Prod(lo, hi), gpow(exponent));
    proof {
        assert forall|cols: Seq<E>| (a as int) < cols.len() && (b as int) < cols.len() implies (
            out.eval_spec(cols) == e_mul_spec(spec_gpow(exponent as nat), e_mul_spec(cols[a as int], cols[b as int])) &&
            out.eval_spec(cols) == spec_form_eval(spec_form_prod(a as nat, b as nat, exponent as nat), cols)
        ) by {
            if a > b {
                lemma_e_mul_comm(cols[lo as int], cols[hi as int]);
            }
            lemma_spec_form_prod_eval(a as nat, b as nat, exponent as nat, cols);
        };
    }
    out
}

// ============================================================================
// Keccak Cell-Lane Packing + Spare-Slot Disjointness Theorems
// ============================================================================

pub open spec fn keccak_cell_lane_spec(odd: bool, cell: nat) -> (Option<usize>, Option<usize>) {
    if cell >= 9 || (odd && cell >= 1) {
        (Some((2 * cell - 1) as usize), Some((2 * cell) as usize))
    } else if odd {
        (None, Some(0usize))
    } else if cell == 8 {
        (Some(16usize), None)
    } else {
        (Some((2 * cell) as usize), Some((2 * cell + 1) as usize))
    }
}

/// The lanes each of a sponge state's 13 cells holds, `(lo, hi)`, in even or odd layout.
pub fn keccak_cell_lanes(odd: bool) -> (lanes: Vec<(Option<usize>, Option<usize>)>)
    ensures
        lanes.len() == KECCAK_CELLS,
        forall|c: int| 0 <= c < KECCAK_CELLS ==> lanes@[c] == keccak_cell_lane_spec(odd, c as nat),
        forall|c: int| 0 <= c < KECCAK_CELLS ==> (
            (lanes@[c].0 is Some ==> lanes@[c].0.unwrap() < STATE_LANES) &&
            (lanes@[c].1 is Some ==> lanes@[c].1.unwrap() < STATE_LANES)
        ),
{
    let mut lanes: Vec<(Option<usize>, Option<usize>)> = Vec::new();
    let mut cell: usize = 0;
    while cell < KECCAK_CELLS
        invariant
            0 <= cell <= KECCAK_CELLS,
            lanes.len() == cell,
            forall|c: int| 0 <= c < cell ==> lanes@[c] == keccak_cell_lane_spec(odd, c as nat),
        decreases KECCAK_CELLS - cell,
    {
        let pair = if cell >= 9 || (odd && cell >= 1) {
            (Some(2 * cell - 1), Some(2 * cell))
        } else if odd {
            (None, Some(0))
        } else if cell == 8 {
            (Some(16), None)
        } else {
            (Some(2 * cell), Some(2 * cell + 1))
        };
        lanes.push(pair);
        cell = cell + 1;
    }
    lanes
}

/// UNIVERSAL KECCAK CELL-LANE COVERAGE THEOREM:
/// In BOTH even (`odd == false`) and odd (`odd == true`) layouts, EVERY lane `l < 25` appears
/// in a unique `(cell, limb)` with `cell < 13`, and every occupied limb holds a valid lane `< 25`!
pub proof fn lemma_keccak_cell_lanes_covers_all_25(odd: bool, l: usize)
    requires
        l < STATE_LANES,
    ensures
        exists|c: nat| c < KECCAK_CELLS && (
            keccak_cell_lane_spec(odd, c).0 == Some(l) ||
            keccak_cell_lane_spec(odd, c).1 == Some(l)
        ),
{
    if odd {
        if l == 0 {
            assert(keccak_cell_lane_spec(true, 0).1 == Some(0usize));
        } else {
            let c: nat = ((l + 1) / 2) as nat;
            assert(1 <= c < 13);
            if l % 2 == 1 {
                assert(keccak_cell_lane_spec(true, c).0 == Some(l));
            } else {
                assert(keccak_cell_lane_spec(true, c).1 == Some(l));
            }
        }
    } else {
        if l <= 16 {
            let c: nat = (l / 2) as nat;
            assert(c <= 8);
            if l == 16 {
                assert(keccak_cell_lane_spec(false, 8).0 == Some(16usize));
            } else if l % 2 == 0 {
                assert(keccak_cell_lane_spec(false, c).0 == Some(l));
            } else {
                assert(keccak_cell_lane_spec(false, c).1 == Some(l));
            }
        } else {
            let c: nat = ((l + 1) / 2) as nat;
            assert(9 <= c < 13);
            if l % 2 == 1 {
                assert(keccak_cell_lane_spec(false, c).0 == Some(l));
            } else {
                assert(keccak_cell_lane_spec(false, c).1 == Some(l));
            }
        }
    }
}

pub open spec fn spare_local_spec(k: nat) -> nat {
    if k < KECCAK_IN { k } else { ((KECCAK_CNT as nat) + (k - KECCAK_IN as nat)) as nat }
}

pub fn spare_local(k: usize) -> (out: usize)
    requires
        k < QKECCAK_SPARE,
    ensures
        out as nat == spare_local_spec(k as nat),
        out < KECCAK_IN || (KECCAK_CNT <= out && out < TABLE_WIDTHS[OP_KECCAK as int]),
{
    if k < KECCAK_IN { k } else { KECCAK_CNT + (k - KECCAK_IN) }
}

/// UNIVERSAL SPARE-SLOT DISJOINTNESS THEOREM (replaces upstream `const _: ()` guard):
/// Every spare slot `k < QKECCAK_SPARE` (= 14) maps strictly monotonically to a distinct
/// committed KECCAK column outside the 50 value lanes (`KECCAK_IN..KECCAK_CNT`)!
pub proof fn lemma_qkeccak_spare_valid(k1: nat, k2: nat)
    requires
        k1 < QKECCAK_SPARE,
        k2 < QKECCAK_SPARE,
    ensures
        spare_local_spec(k1) < KECCAK_IN || (KECCAK_CNT <= spare_local_spec(k1) && spare_local_spec(k1) < TABLE_WIDTHS[OP_KECCAK as int]),
        k1 < k2 ==> spare_local_spec(k1) < spare_local_spec(k2),
{
}

pub open spec fn qkeccak_slot_spec(column: nat) -> Option<nat> {
    if column < GLOBAL_COLUMN_BASES[OP_KECCAK as int] {
        None
    } else {
        let local = (column - GLOBAL_COLUMN_BASES[OP_KECCAK as int]) as nat;
        if local < QKECCAK_SPARE {
            Some((QKECCAK_SLOTS as nat) + local)
        } else if KECCAK_IN <= local && local < KECCAK_OUT {
            Some((local - KECCAK_IN as nat) as nat)
        } else {
            None
        }
    }
}

/// The slot of `q_keccak` the global column `column` IS, if it is one: an input lane (`0..25`),
/// or one of the KECCAK table's own columns riding a spare slot (`50..64`).
pub fn qkeccak_slot(column: usize) -> (out: Option<usize>)
    ensures
        match out {
            None => qkeccak_slot_spec(column as nat) is None,
            Some(s) => qkeccak_slot_spec(column as nat) == Some(s as nat) && s < 64 && column >= GLOBAL_COLUMN_BASES[OP_KECCAK as int],
        },
        column < NUM_GLOBAL_COLUMNS ==> out is None,
{
    let base = GLOBAL_COLUMN_BASES[OP_KECCAK];
    if column < base {
        return None;
    }
    let local = column - base;
    let mut k: usize = 0;
    while k < QKECCAK_SPARE
        invariant
            0 <= k <= QKECCAK_SPARE,
            base == GLOBAL_COLUMN_BASES[OP_KECCAK as int],
            column >= base,
            local == column - base,
            QKECCAK_SPARE < KECCAK_IN,
            forall|j: int| 0 <= j < k ==> #[trigger] spare_local_spec(j as nat) != local as nat,
        decreases QKECCAK_SPARE - k,
    {
        if spare_local(k) == local {
            return Some(QKECCAK_SLOTS + k);
        }
        k = k + 1;
    }
    proof {
        assert(local >= QKECCAK_SPARE) by {
            if local < QKECCAK_SPARE {
                assert(spare_local_spec(local as nat) == local as nat);
                assert(false);
            }
        };
    }
    if local >= KECCAK_IN && local < KECCAK_OUT {
        Some(local - KECCAK_IN)
    } else {
        None
    }
}

// ============================================================================
// Flushes, Tables, BusBlocks, and `build_layout`
// ============================================================================

#[derive(Clone, Debug)]
pub struct Flushes {
    pub push: Vec<Vec<Form>>,
    pub pull: Vec<Vec<Form>>,
}

proof fn lemma_form_equiv_add(f: Form, sf0: SpecForm, sf1: SpecForm, width: nat)
    requires
        forall|cols: Seq<E>| cols.len() == width ==> f.eval_spec(cols) == e_add_spec(spec_form_eval(sf0, cols), spec_form_eval(sf1, cols)),
    ensures
        form_equiv(f, spec_form_add(sf0, sf1), width),
{
    assert forall|cols: Seq<E>| cols.len() == width implies #[trigger] f.eval_spec(cols) == spec_form_eval(spec_form_add(sf0, sf1), cols) by {
        lemma_spec_form_add_eval(sf0, sf1, cols);
    };
}

proof fn lemma_form_equiv_sum1(f: Form, s0: SpecForm, width: nat)
    requires
        form_equiv(f, s0, width),
    ensures
        form_equiv(f, spec_form_sum(seq![s0]), width),
{
    assert forall|cols: Seq<E>| cols.len() == width implies #[trigger] f.eval_spec(cols) == spec_form_eval(spec_form_sum(seq![s0]), cols) by {
        let e0 = Seq::<SpecForm>::empty();
        assert(e0.push(s0) =~= seq![s0]);
        lemma_spec_form_sum_snoc(e0, s0, cols);
        lemma_spec_form_sum_empty(cols);
        lemma_e_add_comm(e_zero(), spec_form_eval(s0, cols));
        lemma_e_add_zero(spec_form_eval(s0, cols));
    };
}

proof fn lemma_form_equiv_sum2(f: Form, s0: SpecForm, s1: SpecForm, width: nat)
    requires
        forall|cols: Seq<E>| cols.len() == width ==>
            f.eval_spec(cols) == e_add_spec(spec_form_eval(s0, cols), spec_form_eval(s1, cols)),
    ensures
        form_equiv(f, spec_form_sum(seq![s0, s1]), width),
{
    assert forall|cols: Seq<E>| cols.len() == width implies #[trigger] f.eval_spec(cols) == spec_form_eval(spec_form_sum(seq![s0, s1]), cols) by {
        let e0 = Seq::<SpecForm>::empty();
        let p1 = seq![s0];
        assert(e0.push(s0) =~= p1);
        assert(p1.push(s1) =~= seq![s0, s1]);
        lemma_spec_form_sum_snoc(p1, s1, cols);
        lemma_spec_form_sum_snoc(e0, s0, cols);
        lemma_spec_form_sum_empty(cols);
        lemma_e_add_comm(e_zero(), spec_form_eval(s0, cols));
        lemma_e_add_zero(spec_form_eval(s0, cols));
    };
}

proof fn lemma_form_equiv_sum3(f: Form, s0: SpecForm, s1: SpecForm, s2: SpecForm, width: nat)
    requires
        forall|cols: Seq<E>| cols.len() == width ==>
            f.eval_spec(cols) == e_add_spec(e_add_spec(spec_form_eval(s0, cols), spec_form_eval(s1, cols)), spec_form_eval(s2, cols)),
    ensures
        form_equiv(f, spec_form_sum(seq![s0, s1, s2]), width),
{
    assert forall|cols: Seq<E>| cols.len() == width implies #[trigger] f.eval_spec(cols) == spec_form_eval(spec_form_sum(seq![s0, s1, s2]), cols) by {
        let e0 = Seq::<SpecForm>::empty();
        let p1 = seq![s0];
        let p2 = seq![s0, s1];
        assert(e0.push(s0) =~= p1);
        assert(p1.push(s1) =~= p2);
        assert(p2.push(s2) =~= seq![s0, s1, s2]);
        lemma_spec_form_sum_snoc(p2, s2, cols);
        lemma_spec_form_sum_snoc(p1, s1, cols);
        lemma_spec_form_sum_snoc(e0, s0, cols);
        lemma_spec_form_sum_empty(cols);
        lemma_e_add_comm(e_zero(), spec_form_eval(s0, cols));
        lemma_e_add_zero(spec_form_eval(s0, cols));
    };
}

proof fn lemma_form_equiv_sum5(f: Form, s0: SpecForm, s1: SpecForm, s2: SpecForm, s3: SpecForm, s4: SpecForm, width: nat)
    requires
        forall|cols: Seq<E>| cols.len() == width ==>
            f.eval_spec(cols) == e_add_spec(
                e_add_spec(
                    e_add_spec(
                        e_add_spec(spec_form_eval(s0, cols), spec_form_eval(s1, cols)),
                        spec_form_eval(s2, cols),
                    ),
                    spec_form_eval(s3, cols),
                ),
                spec_form_eval(s4, cols),
            ),
    ensures
        form_equiv(f, spec_form_sum(seq![s0, s1, s2, s3, s4]), width),
{
    assert forall|cols: Seq<E>| cols.len() == width implies #[trigger] f.eval_spec(cols) == spec_form_eval(spec_form_sum(seq![s0, s1, s2, s3, s4]), cols) by {
        let e0 = Seq::<SpecForm>::empty();
        let p1 = seq![s0];
        let p2 = seq![s0, s1];
        let p3 = seq![s0, s1, s2];
        let p4 = seq![s0, s1, s2, s3];
        assert(e0.push(s0) =~= p1);
        assert(p1.push(s1) =~= p2);
        assert(p2.push(s2) =~= p3);
        assert(p3.push(s3) =~= p4);
        assert(p4.push(s4) =~= seq![s0, s1, s2, s3, s4]);
        lemma_spec_form_sum_snoc(p4, s4, cols);
        lemma_spec_form_sum_snoc(p3, s3, cols);
        lemma_spec_form_sum_snoc(p2, s2, cols);
        lemma_spec_form_sum_snoc(p1, s1, cols);
        lemma_spec_form_sum_snoc(e0, s0, cols);
        lemma_spec_form_sum_empty(cols);
        lemma_e_add_comm(e_zero(), spec_form_eval(s0, cols));
        lemma_e_add_zero(spec_form_eval(s0, cols));
    };
}

impl Flushes {
    pub open spec fn wf(&self, width: usize) -> bool {
        self.push.len() == self.pull.len() &&
        (forall|i: int| 0 <= i < self.push@.len() ==> (
            self.push@[i].len() <= 16 &&
            forall|j: int| 0 <= j < self.push@[i]@.len() ==> self.push@[i]@[j].wf(width)
        )) &&
        (forall|i: int| 0 <= i < self.pull@.len() ==> (
            self.pull@[i].len() <= 16 &&
            forall|j: int| 0 <= j < self.pull@[i]@.len() ==> self.pull@[i]@[j].wf(width)
        ))
    }

    fn new() -> (out: Self)
        ensures
            forall|w: usize| out.wf(w),
            out.push.len() == 0,
            out.pull.len() == 0,
    {
        Flushes { push: Vec::new(), pull: Vec::new() }
    }

    fn pair(&mut self, push_v: Vec<Form>, pull_v: Vec<Form>, Ghost(width): Ghost<usize>)
        requires
            old(self).wf(width),
            push_v.len() <= 16,
            pull_v.len() <= 16,
            forall|j: int| 0 <= j < push_v@.len() ==> push_v@[j].wf(width),
            forall|j: int| 0 <= j < pull_v@.len() ==> pull_v@[j].wf(width),
        ensures
            final(self).wf(width),
            final(self).push@ == old(self).push@.push(push_v),
            final(self).pull@ == old(self).pull@.push(pull_v),
    {
        self.push.push(push_v);
        self.pull.push(pull_v);
    }

    fn state_derived(
        &mut self,
        pc: usize,
        fp: usize,
        npc: Form,
        nfp: Form,
        Ghost(width): Ghost<usize>,
        Ghost(spec_npc): Ghost<SpecForm>,
        Ghost(spec_nfp): Ghost<SpecForm>,
    )
        requires
            old(self).wf(width),
            pc < width,
            fp < width,
            npc.wf(width),
            nfp.wf(width),
            form_equiv(npc, spec_npc, width as nat),
            form_equiv(nfp, spec_nfp, width as nat),
        ensures
            final(self).wf(width),
            final(self).push.len() == old(self).push.len() + 1,
            final(self).pull.len() == old(self).pull.len() + 1,
            final(self).push@.drop_last() == old(self).push@,
            final(self).pull@.drop_last() == old(self).pull@,
            form_vec_equiv(final(self).push@.last()@, spec_flush_state_derived(pc as nat, fp as nat, spec_npc, spec_nfp).0, width as nat),
            form_vec_equiv(final(self).pull@.last()@, spec_flush_state_derived(pc as nat, fp as nat, spec_npc, spec_nfp).1, width as nat),
    {
        let mut pu: Vec<Form> = Vec::new();
        pu.push(constant(SEP_STATE));
        pu.push(npc);
        pu.push(nfp);
        let mut pl: Vec<Form> = Vec::new();
        pl.push(constant(SEP_STATE));
        pl.push(col(pc, 0));
        pl.push(col(fp, 0));
        self.pair(pu, pl, Ghost(width));
        proof {
            let sp = spec_flush_state_derived(pc as nat, fp as nat, spec_npc, spec_nfp);
            assert(self.push@.drop_last() =~= old(self).push@);
            assert(self.pull@.drop_last() =~= old(self).pull@);
            assert(form_vec_equiv(self.push@.last()@, sp.0, width as nat));
            assert(form_vec_equiv(self.pull@.last()@, sp.1, width as nat));
        }
    }

    fn state_step(&mut self, pc: usize, fp: usize, Ghost(width): Ghost<usize>)
        requires
            old(self).wf(width),
            pc < width,
            fp < width,
        ensures
            final(self).wf(width),
            final(self).push.len() == old(self).push.len() + 1,
            final(self).pull.len() == old(self).pull.len() + 1,
            final(self).push@.drop_last() == old(self).push@,
            final(self).pull@.drop_last() == old(self).pull@,
            form_vec_equiv(final(self).push@.last()@, spec_flush_state_step(pc as nat, fp as nat).0, width as nat),
            form_vec_equiv(final(self).pull@.last()@, spec_flush_state_step(pc as nat, fp as nat).1, width as nat),
    {
        self.state_derived(pc, fp, col(pc, 1), col(fp, 0), Ghost(width), Ghost(spec_form_col(pc as nat, 1)), Ghost(spec_form_col(fp as nat, 0)));
    }

    fn counted(
        &mut self,
        p0: &Form,
        p1: &Form,
        counter: Form,
        count: usize,
        suffix: &[Form],
        Ghost(width): Ghost<usize>,
        Ghost(sp0): Ghost<SpecForm>,
        Ghost(sp1): Ghost<SpecForm>,
        Ghost(s_counter): Ghost<SpecForm>,
        Ghost(s_suffix): Ghost<Seq<SpecForm>>,
    )
        requires
            old(self).wf(width),
            p0.wf(width),
            p1.wf(width),
            counter.wf(width),
            count < width,
            suffix.len() <= 13,
            forall|j: int| 0 <= j < suffix@.len() ==> suffix@[j].wf(width),
            form_equiv(*p0, sp0, width as nat),
            form_equiv(*p1, sp1, width as nat),
            form_equiv(counter, s_counter, width as nat),
            form_vec_equiv(suffix@, s_suffix, width as nat),
        ensures
            final(self).wf(width),
            final(self).push.len() == old(self).push.len() + 1,
            final(self).pull.len() == old(self).pull.len() + 1,
            final(self).push@.drop_last() == old(self).push@,
            final(self).pull@.drop_last() == old(self).pull@,
            form_vec_equiv(final(self).push@.last()@, spec_flush_counted(seq![sp0, sp1], s_counter, count as nat, s_suffix).0, width as nat),
            form_vec_equiv(final(self).pull@.last()@, spec_flush_counted(seq![sp0, sp1], s_counter, count as nat, s_suffix).1, width as nat),
    {
        let mut pu: Vec<Form> = Vec::new();
        pu.push(p0.clone_form());
        pu.push(p1.clone_form());
        pu.push(counter);
        let mut i: usize = 0;
        while i < suffix.len()
            invariant
                0 <= i <= suffix.len() <= 13,
                pu.len() == 3 + i,
                forall|j: int| 0 <= j < pu@.len() ==> pu@[j].wf(width),
                forall|j: int| 0 <= j < suffix@.len() ==> suffix@[j].wf(width),
                form_equiv(pu@[0], sp0, width as nat),
                form_equiv(pu@[1], sp1, width as nat),
                form_equiv(pu@[2], s_counter, width as nat),
                form_vec_equiv(suffix@, s_suffix, width as nat),
                forall|j: int| 0 <= j < i ==> form_equiv(pu@[3 + j], s_suffix[j], width as nat),
            decreases suffix.len() - i,
        {
            let cl = suffix[i].clone_form();
            proof {
                assert(cl.terms@ == suffix@[i as int].terms@);
                assert(form_equiv(cl, s_suffix[i as int], width as nat));
            }
            pu.push(cl);
            i = i + 1;
        }
        let mut pl: Vec<Form> = Vec::new();
        pl.push(p0.clone_form());
        pl.push(p1.clone_form());
        pl.push(col(count, 0));
        let mut k: usize = 0;
        while k < suffix.len()
            invariant
                0 <= k <= suffix.len() <= 13,
                pl.len() == 3 + k,
                forall|j: int| 0 <= j < pl@.len() ==> pl@[j].wf(width),
                forall|j: int| 0 <= j < suffix@.len() ==> suffix@[j].wf(width),
                form_equiv(pl@[0], sp0, width as nat),
                form_equiv(pl@[1], sp1, width as nat),
                form_equiv(pl@[2], spec_form_col(count as nat, 0), width as nat),
                form_vec_equiv(suffix@, s_suffix, width as nat),
                forall|j: int| 0 <= j < k ==> form_equiv(pl@[3 + j], s_suffix[j], width as nat),
            decreases suffix.len() - k,
        {
            let cl = suffix[k].clone_form();
            proof {
                assert(cl.terms@ == suffix@[k as int].terms@);
                assert(form_equiv(cl, s_suffix[k as int], width as nat));
            }
            pl.push(cl);
            k = k + 1;
        }
        self.pair(pu, pl, Ghost(width));
        proof {
            let sp = spec_flush_counted(seq![sp0, sp1], s_counter, count as nat, s_suffix);
            assert(self.push@.drop_last() =~= old(self).push@);
            assert(self.pull@.drop_last() =~= old(self).pull@);
            assert forall|j: int| 0 <= j < sp.0.len() implies form_equiv(self.push@.last()@[j], sp.0[j], width as nat) by {
                if j >= 3 {
                    assert(sp.0[j] == s_suffix[j - 3]);
                }
            };
            assert forall|j: int| 0 <= j < sp.1.len() implies form_equiv(self.pull@.last()@[j], sp.1[j], width as nat) by {
                if j >= 3 {
                    assert(sp.1[j] == s_suffix[j - 3]);
                }
            };
        }
    }

    fn bytecode(
        &mut self,
        pc: usize,
        count: usize,
        opcode: usize,
        operands: &[Form],
        Ghost(width): Ghost<usize>,
        Ghost(s_ops): Ghost<Seq<SpecForm>>,
    )
        requires
            old(self).wf(width),
            pc < width,
            count < width,
            operands.len() <= 12,
            forall|j: int| 0 <= j < operands@.len() ==> operands@[j].wf(width),
            form_vec_equiv(operands@, s_ops, width as nat),
        ensures
            final(self).wf(width),
            final(self).push.len() == old(self).push.len() + 1,
            final(self).pull.len() == old(self).pull.len() + 1,
            final(self).push@.drop_last() == old(self).push@,
            final(self).pull@.drop_last() == old(self).pull@,
            form_vec_equiv(final(self).push@.last()@, spec_flush_bytecode(pc as nat, count as nat, opcode as nat, s_ops).0, width as nat),
            form_vec_equiv(final(self).pull@.last()@, spec_flush_bytecode(pc as nat, count as nat, opcode as nat, s_ops).1, width as nat),
    {
        let mut suffix: Vec<Form> = Vec::new();
        suffix.push(constant(gpow(opcode as u64)));
        let mut i: usize = 0;
        while i < operands.len()
            invariant
                0 <= i <= operands.len() <= 12,
                suffix.len() == 1 + i,
                forall|j: int| 0 <= j < suffix@.len() ==> suffix@[j].wf(width),
                forall|j: int| 0 <= j < operands@.len() ==> operands@[j].wf(width),
                form_equiv(suffix@[0], spec_form_const(spec_gpow(opcode as nat)), width as nat),
                form_vec_equiv(operands@, s_ops, width as nat),
                forall|j: int| 0 <= j < i ==> form_equiv(suffix@[1 + j], s_ops[j], width as nat),
            decreases operands.len() - i,
        {
            let cl = operands[i].clone_form();
            proof {
                assert(cl.terms@ == operands@[i as int].terms@);
                assert(form_equiv(cl, s_ops[i as int], width as nat));
            }
            suffix.push(cl);
            i = i + 1;
        }
        let ghost s_suf = seq![spec_form_const(spec_gpow(opcode as nat))] + s_ops;
        proof {
            assert forall|j: int| 0 <= j < s_suf.len() implies form_equiv(suffix@[j], s_suf[j], width as nat) by {
                if j >= 1 {
                    assert(s_suf[j] == s_ops[j - 1]);
                }
            };
        }
        let p0 = constant(SEP_BYTECODE);
        let p1 = col(pc, 0);
        proof {
            crate::protocol_spec::lemma_sep_bytecode_eq();
            assert(SEP_BYTECODE == spec_sep_bytecode());
            assert(form_equiv(p0, spec_form_const(spec_sep_bytecode()), width as nat));
        }
        self.counted(
            &p0,
            &p1,
            col(count, 1),
            count,
            suffix.as_slice(),
            Ghost(width),
            Ghost(spec_form_const(spec_sep_bytecode())),
            Ghost(spec_form_col(pc as nat, 0)),
            Ghost(spec_form_col(count as nat, 1)),
            Ghost(s_suf),
        );
    }

    fn memory(
        &mut self,
        address: Form,
        count: usize,
        v0: Form,
        v1: Form,
        Ghost(width): Ghost<usize>,
        Ghost(s_addr): Ghost<SpecForm>,
        Ghost(s_v0): Ghost<SpecForm>,
        Ghost(s_v1): Ghost<SpecForm>,
    )
        requires
            old(self).wf(width),
            address.wf(width),
            count < width,
            v0.wf(width),
            v1.wf(width),
            form_equiv(address, s_addr, width as nat),
            form_equiv(v0, s_v0, width as nat),
            form_equiv(v1, s_v1, width as nat),
        ensures
            final(self).wf(width),
            final(self).push.len() == old(self).push.len() + 1,
            final(self).pull.len() == old(self).pull.len() + 1,
            final(self).push@.drop_last() == old(self).push@,
            final(self).pull@.drop_last() == old(self).pull@,
            form_vec_equiv(final(self).push@.last()@, spec_flush_memory(s_addr, count as nat, seq![s_v0, s_v1]).0, width as nat),
            form_vec_equiv(final(self).pull@.last()@, spec_flush_memory(s_addr, count as nat, seq![s_v0, s_v1]).1, width as nat),
    {
        let p0 = constant(SEP_MEM);
        let mut suffix: Vec<Form> = Vec::new();
        suffix.push(v0);
        suffix.push(v1);
        let ghost s_vals = seq![s_v0, s_v1];
        proof {
            assert(form_vec_equiv(suffix@, s_vals, width as nat));
        }
        self.counted(
            &p0,
            &address,
            col(count, 1),
            count,
            suffix.as_slice(),
            Ghost(width),
            Ghost(spec_form_const(spec_sep_mem())),
            Ghost(s_addr),
            Ghost(spec_form_col(count as nat, 1)),
            Ghost(s_vals),
        );
    }

    fn memory_if(
        &mut self,
        flag: usize,
        address: Form,
        count: usize,
        v0: Form,
        v1: Form,
        Ghost(width): Ghost<usize>,
        Ghost(s_addr): Ghost<SpecForm>,
        Ghost(s_v0): Ghost<SpecForm>,
        Ghost(s_v1): Ghost<SpecForm>,
    )
        requires
            old(self).wf(width),
            flag < width,
            address.wf(width),
            count < width,
            v0.wf(width),
            v1.wf(width),
            form_equiv(address, s_addr, width as nat),
            form_equiv(v0, s_v0, width as nat),
            form_equiv(v1, s_v1, width as nat),
        ensures
            final(self).wf(width),
            final(self).push.len() == old(self).push.len() + 1,
            final(self).pull.len() == old(self).pull.len() + 1,
            final(self).push@.drop_last() == old(self).push@,
            final(self).pull@.drop_last() == old(self).pull@,
            form_vec_equiv(final(self).push@.last()@, spec_flush_memory_if(flag as nat, s_addr, count as nat, seq![s_v0, s_v1]).0, width as nat),
            form_vec_equiv(final(self).pull@.last()@, spec_flush_memory_if(flag as nat, s_addr, count as nat, seq![s_v0, s_v1]).1, width as nat),
    {
        let mut counter = col(count, 0);
        let t1 = prod(flag, count, 1);
        let t2 = prod(flag, count, 0);
        counter.add_scaled(&t1, E::ONE);
        counter.add_scaled(&t2, E::ONE);
        let ghost s_counter = spec_form_sum(seq![
            spec_form_col(count as nat, 0),
            spec_form_prod(flag as nat, count as nat, 1),
            spec_form_prod(flag as nat, count as nat, 0),
        ]);
        proof {
            assert forall|cols: Seq<E>| cols.len() == width as nat implies
                counter.eval_spec(cols) == e_add_spec(
                    e_add_spec(
                        spec_form_eval(spec_form_col(count as nat, 0), cols),
                        spec_form_eval(spec_form_prod(flag as nat, count as nat, 1), cols),
                    ),
                    spec_form_eval(spec_form_prod(flag as nat, count as nat, 0), cols),
                )
            by {
                lemma_e_mul_comm(e_one(), t1.eval_spec(cols));
                lemma_e_mul_one(t1.eval_spec(cols));
                lemma_e_mul_comm(e_one(), t2.eval_spec(cols));
                lemma_e_mul_one(t2.eval_spec(cols));
            };
            lemma_form_equiv_sum3(
                counter,
                spec_form_col(count as nat, 0),
                spec_form_prod(flag as nat, count as nat, 1),
                spec_form_prod(flag as nat, count as nat, 0),
                width as nat,
            );
        }
        let p0 = constant(SEP_MEM);
        let mut suffix: Vec<Form> = Vec::new();
        suffix.push(v0);
        suffix.push(v1);
        let ghost s_vals = seq![s_v0, s_v1];
        proof {
            assert(form_vec_equiv(suffix@, s_vals, width as nat));
        }
        self.counted(
            &p0,
            &address,
            counter,
            count,
            suffix.as_slice(),
            Ghost(width),
            Ghost(spec_form_const(spec_sep_mem())),
            Ghost(s_addr),
            Ghost(s_counter),
            Ghost(s_vals),
        );
    }
}

fn layout_limb(even: Option<usize>, odd: Option<usize>, flag: usize, missing: Option<usize>, Ghost(width): Ghost<usize>) -> (out: Form)
    requires
        flag < width,
        even is Some ==> even.unwrap() < width,
        odd is Some ==> odd.unwrap() < width,
        missing is Some ==> missing.unwrap() < width,
    ensures
        out.wf(width),
        form_equiv(out, spec_layout_limb(opt_usize_to_nat(even), opt_usize_to_nat(odd), flag as nat, opt_usize_to_nat(missing)), width as nat),
{
    let a = match even { Some(v) => Some(v), None => missing };
    let b = match odd { Some(v) => Some(v), None => missing };
    let same = match (a, b) {
        (Some(x), Some(y)) => x == y,
        (None, None) => true,
        _ => false,
    };
    if same {
        return match a {
            Some(x) => col(x, 0),
            None => constant(E::ZERO),
        };
    }
    let mut acc = Form::zero();
    match a {
        Some(x) => {
            let t0 = col(x, 0);
            let t1 = prod(flag, x, 0);
            acc.add_scaled(&t0, E::ONE);
            acc.add_scaled(&t1, E::ONE);
        }
        None => {}
    }
    match b {
        Some(y) => {
            let t2 = prod(flag, y, 0);
            acc.add_scaled(&t2, E::ONE);
        }
        None => {}
    }
    proof {
        let sa = match opt_usize_to_nat(even) { Some(x) => Some(x), None => opt_usize_to_nat(missing) };
        let sb = match opt_usize_to_nat(odd) { Some(x) => Some(x), None => opt_usize_to_nat(missing) };
        assert(sa == opt_usize_to_nat(a) && sb == opt_usize_to_nat(b) && sa != sb);
        let s1 = match sa {
            Some(x) => seq![spec_form_col(x, 0), spec_form_prod(flag as nat, x, 0)],
            None => Seq::empty(),
        };
        let s2 = match sb {
            Some(y) => seq![spec_form_prod(flag as nat, y, 0)],
            None => Seq::empty(),
        };
        match (a, b) {
            (Some(x), Some(y)) => {
                assert(s1 + s2 =~= seq![spec_form_col(x as nat, 0), spec_form_prod(flag as nat, x as nat, 0), spec_form_prod(flag as nat, y as nat, 0)]);
                assert forall|cols: Seq<E>| cols.len() == width as nat implies
                    acc.eval_spec(cols) == e_add_spec(
                        e_add_spec(
                            spec_form_eval(spec_form_col(x as nat, 0), cols),
                            spec_form_eval(spec_form_prod(flag as nat, x as nat, 0), cols),
                        ),
                        spec_form_eval(spec_form_prod(flag as nat, y as nat, 0), cols),
                    )
                by {
                    let e0 = spec_form_eval(spec_form_col(x as nat, 0), cols);
                    let e1 = spec_form_eval(spec_form_prod(flag as nat, x as nat, 0), cols);
                    let e2 = spec_form_eval(spec_form_prod(flag as nat, y as nat, 0), cols);
                    lemma_e_mul_comm(e_one(), e0); lemma_e_mul_one(e0);
                    lemma_e_mul_comm(e_one(), e1); lemma_e_mul_one(e1);
                    lemma_e_mul_comm(e_one(), e2); lemma_e_mul_one(e2);
                    lemma_e_add_comm(e_zero(), e0); lemma_e_add_zero(e0);
                };
                lemma_form_equiv_sum3(acc, spec_form_col(x as nat, 0), spec_form_prod(flag as nat, x as nat, 0), spec_form_prod(flag as nat, y as nat, 0), width as nat);
            }
            (Some(x), None) => {
                assert(s1 + s2 =~= seq![spec_form_col(x as nat, 0), spec_form_prod(flag as nat, x as nat, 0)]);
                assert forall|cols: Seq<E>| cols.len() == width as nat implies
                    acc.eval_spec(cols) == e_add_spec(
                        spec_form_eval(spec_form_col(x as nat, 0), cols),
                        spec_form_eval(spec_form_prod(flag as nat, x as nat, 0), cols),
                    )
                by {
                    let e0 = spec_form_eval(spec_form_col(x as nat, 0), cols);
                    let e1 = spec_form_eval(spec_form_prod(flag as nat, x as nat, 0), cols);
                    lemma_e_mul_comm(e_one(), e0); lemma_e_mul_one(e0);
                    lemma_e_mul_comm(e_one(), e1); lemma_e_mul_one(e1);
                    lemma_e_add_comm(e_zero(), e0); lemma_e_add_zero(e0);
                };
                lemma_form_equiv_sum2(acc, spec_form_col(x as nat, 0), spec_form_prod(flag as nat, x as nat, 0), width as nat);
            }
            (None, Some(y)) => {
                assert(s1 + s2 =~= seq![spec_form_prod(flag as nat, y as nat, 0)]);
                assert forall|cols: Seq<E>| cols.len() == width as nat implies
                    acc.eval_spec(cols) == spec_form_eval(spec_form_prod(flag as nat, y as nat, 0), cols)
                by {
                    let e2 = spec_form_eval(spec_form_prod(flag as nat, y as nat, 0), cols);
                    lemma_e_mul_comm(e_one(), e2); lemma_e_mul_one(e2);
                    lemma_e_add_comm(e_zero(), e2); lemma_e_add_zero(e2);
                };
                lemma_form_equiv_sum1(acc, spec_form_prod(flag as nat, y as nat, 0), width as nat);
            }
            (None, None) => { assert(false); }
        }
    }
    acc
}

fn flushes_arith(opcode: usize, multiply: bool) -> (out: Flushes)
    requires
        (opcode == OP_XOR && !multiply) || (opcode == OP_MUL && multiply),
    ensures
        out.wf(13),
        out.push.len() == 5,
        flushes_match_pairs(out, spec_table_flush_pairs(opcode as nat), 13),
{
    // ARITH_COLUMNS: 0:pc, 1:fp, 2:o_a, 3:o_b, 4:o_c, 5:va_0, 6:va_1, 7:vb_0, 8:vb_1, 9:cnt_a, 10:cnt_b, 11:cnt_c, 12:cnt_bc
    let mut flushes = Flushes::new();
    flushes.state_step(0, 1, Ghost(13));
    let mut operands: Vec<Form> = Vec::new();
    operands.push(col(2, 0));
    operands.push(col(3, 0));
    operands.push(col(4, 0));
    operands.push(constant(E::ZERO));
    operands.push(constant(E::ZERO));
    let ghost s_ops = seq![
        spec_form_col(2, 0), spec_form_col(3, 0), spec_form_col(4, 0),
        spec_form_const(e_zero()), spec_form_const(e_zero()),
    ];
    proof { assert(form_vec_equiv(operands@, s_ops, 13)); }
    flushes.bytecode(0, 12, opcode, operands.as_slice(), Ghost(13), Ghost(s_ops));
    flushes.memory(
        prod(1, 2, 0), 9, col(5, 0), col(6, 0), Ghost(13),
        Ghost(spec_form_prod(1, 2, 0)), Ghost(spec_form_col(5, 0)), Ghost(spec_form_col(6, 0)),
    );
    flushes.memory(
        prod(1, 3, 0), 10, col(7, 0), col(8, 0), Ghost(13),
        Ghost(spec_form_prod(1, 3, 0)), Ghost(spec_form_col(7, 0)), Ghost(spec_form_col(8, 0)),
    );
    let ghost s_res0 = if multiply {
        spec_form_sum(seq![spec_form_prod(5, 7, 0), spec_form_prod(6, 8, 0)])
    } else {
        spec_form_add(spec_form_col(5, 0), spec_form_col(7, 0))
    };
    let ghost s_res1 = if multiply {
        spec_form_sum(seq![spec_form_prod(5, 8, 0), spec_form_prod(6, 7, 0), spec_form_prod(6, 8, 1)])
    } else {
        spec_form_add(spec_form_col(6, 0), spec_form_col(8, 0))
    };
    let (res0, res1) = if multiply {
        // y^2 = x*y + 1: c0 = va0*vb0 + va1*vb1; c1 = va0*vb1 + va1*vb0 + g*va1*vb1
        let mut r0 = prod(5, 7, 0);
        let r0b = prod(6, 8, 0);
        r0.add_scaled(&r0b, E::ONE);
        let mut r1 = prod(5, 8, 0);
        let r1b = prod(6, 7, 0);
        let r1c = prod(6, 8, 1);
        r1.add_scaled(&r1b, E::ONE);
        r1.add_scaled(&r1c, E::ONE);
        proof {
            assert forall|cols: Seq<E>| cols.len() == 13 implies
                r0.eval_spec(cols) == e_add_spec(
                    spec_form_eval(spec_form_prod(5, 7, 0), cols),
                    spec_form_eval(spec_form_prod(6, 8, 0), cols),
                )
            by {
                lemma_e_mul_comm(e_one(), r0b.eval_spec(cols));
                lemma_e_mul_one(r0b.eval_spec(cols));
            };
            lemma_form_equiv_sum2(r0, spec_form_prod(5, 7, 0), spec_form_prod(6, 8, 0), 13);
            assert forall|cols: Seq<E>| cols.len() == 13 implies
                r1.eval_spec(cols) == e_add_spec(
                    e_add_spec(
                        spec_form_eval(spec_form_prod(5, 8, 0), cols),
                        spec_form_eval(spec_form_prod(6, 7, 0), cols),
                    ),
                    spec_form_eval(spec_form_prod(6, 8, 1), cols),
                )
            by {
                lemma_e_mul_comm(e_one(), r1b.eval_spec(cols));
                lemma_e_mul_one(r1b.eval_spec(cols));
                lemma_e_mul_comm(e_one(), r1c.eval_spec(cols));
                lemma_e_mul_one(r1c.eval_spec(cols));
            };
            lemma_form_equiv_sum3(r1, spec_form_prod(5, 8, 0), spec_form_prod(6, 7, 0), spec_form_prod(6, 8, 1), 13);
        }
        (r0, r1)
    } else {
        let mut r0 = col(5, 0);
        let r0b = col(7, 0);
        r0.add_scaled(&r0b, E::ONE);
        let mut r1 = col(6, 0);
        let r1b = col(8, 0);
        r1.add_scaled(&r1b, E::ONE);
        proof {
            assert forall|cols: Seq<E>| cols.len() == 13 implies
                r0.eval_spec(cols) == e_add_spec(
                    spec_form_eval(spec_form_col(5, 0), cols),
                    spec_form_eval(spec_form_col(7, 0), cols),
                )
            by {
                lemma_e_mul_comm(e_one(), r0b.eval_spec(cols));
                lemma_e_mul_one(r0b.eval_spec(cols));
            };
            lemma_form_equiv_add(r0, spec_form_col(5, 0), spec_form_col(7, 0), 13);
            assert forall|cols: Seq<E>| cols.len() == 13 implies
                r1.eval_spec(cols) == e_add_spec(
                    spec_form_eval(spec_form_col(6, 0), cols),
                    spec_form_eval(spec_form_col(8, 0), cols),
                )
            by {
                lemma_e_mul_comm(e_one(), r1b.eval_spec(cols));
                lemma_e_mul_one(r1b.eval_spec(cols));
            };
            lemma_form_equiv_add(r1, spec_form_col(6, 0), spec_form_col(8, 0), 13);
        }
        (r0, r1)
    };
    flushes.memory(
        prod(1, 4, 0), 11, res0, res1, Ghost(13),
        Ghost(spec_form_prod(1, 4, 0)), Ghost(s_res0), Ghost(s_res1),
    );
    proof {
        let pairs = spec_table_flush_pairs(opcode as nat);
        assert(pairs.len() == 5);
        assert(Seq::new(2, |i: int| if i < seq![5nat, 6].len() { spec_form_col(seq![5nat, 6][i], 0) } else { spec_form_const(e_zero()) }) =~= seq![spec_form_col(5, 0), spec_form_col(6, 0)]);
        assert(Seq::new(2, |i: int| if i < seq![7nat, 8].len() { spec_form_col(seq![7nat, 8][i], 0) } else { spec_form_const(e_zero()) }) =~= seq![spec_form_col(7, 0), spec_form_col(8, 0)]);
        assert forall|i: int| 0 <= i < 5 implies (
            #[trigger] form_vec_equiv(flushes.push@[i]@, pairs[i].0, 13) &&
            form_vec_equiv(flushes.pull@[i]@, pairs[i].1, 13)
        ) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else {}
        };
    }
    flushes
}

fn flushes_set() -> (out: Flushes)
    ensures
        out.wf(7),
        out.push.len() == 3,
        flushes_match_pairs(out, spec_table_flush_pairs(OP_SET as nat), 7),
{
    // SET_COLUMNS: 0:pc, 1:fp, 2:o, 3:k_0, 4:k_1, 5:cnt, 6:cnt_bc
    let mut flushes = Flushes::new();
    flushes.state_step(0, 1, Ghost(7));
    let mut operands: Vec<Form> = Vec::new();
    operands.push(col(2, 0));
    operands.push(col(3, 0));
    operands.push(col(4, 0));
    operands.push(constant(E::ZERO));
    operands.push(constant(E::ZERO));
    let ghost s_ops = seq![
        spec_form_col(2, 0), spec_form_col(3, 0), spec_form_col(4, 0),
        spec_form_const(e_zero()), spec_form_const(e_zero()),
    ];
    proof { assert(form_vec_equiv(operands@, s_ops, 7)); }
    flushes.bytecode(0, 6, OP_SET, operands.as_slice(), Ghost(7), Ghost(s_ops));
    flushes.memory(
        prod(1, 2, 0), 5, col(3, 0), col(4, 0), Ghost(7),
        Ghost(spec_form_prod(1, 2, 0)), Ghost(spec_form_col(3, 0)), Ghost(spec_form_col(4, 0)),
    );
    proof {
        let pairs = spec_table_flush_pairs(OP_SET as nat);
        assert(Seq::new(2, |i: int| if i < seq![3nat, 4].len() { spec_form_col(seq![3nat, 4][i], 0) } else { spec_form_const(e_zero()) }) =~= seq![spec_form_col(3, 0), spec_form_col(4, 0)]);
        assert forall|i: int| 0 <= i < 3 implies (
            #[trigger] form_vec_equiv(flushes.push@[i]@, pairs[i].0, 7) &&
            form_vec_equiv(flushes.pull@[i]@, pairs[i].1, 7)
        ) by {
            if i == 0 {} else if i == 1 {} else {}
        };
    }
    flushes
}

fn flushes_deref() -> (out: Flushes)
    ensures
        out.wf(14),
        out.push.len() == 5,
        flushes_match_pairs(out, spec_table_flush_pairs(OP_DEREF as nat), 14),
{
    // DEREF_COLUMNS: 0:pc, 1:fp, 2:o1, 3:o2, 4:o3, 5:f_pc, 6:f_fp, 7:ptr, 8:v3_0, 9:v3_1, 10:cnt_ptr, 11:cnt_target, 12:cnt_local, 13:cnt_bc
    let mut store0 = col(8, 0);
    let s0a = prod(5, 8, 0);
    let s0b = prod(6, 8, 0);
    let s0c = prod(5, 0, 2);
    let s0d = prod(6, 1, 0);
    store0.add_scaled(&s0a, E::ONE);
    store0.add_scaled(&s0b, E::ONE);
    store0.add_scaled(&s0c, E::ONE);
    store0.add_scaled(&s0d, E::ONE);

    let mut store1 = col(9, 0);
    let s1a = prod(5, 9, 0);
    let s1b = prod(6, 9, 0);
    store1.add_scaled(&s1a, E::ONE);
    store1.add_scaled(&s1b, E::ONE);

    let ghost sp_store0 = spec_form_sum(seq![
        spec_form_col(8, 0), spec_form_prod(5, 8, 0), spec_form_prod(6, 8, 0),
        spec_form_prod(5, 0, 2), spec_form_prod(6, 1, 0),
    ]);
    let ghost sp_store1 = spec_form_sum(seq![
        spec_form_col(9, 0), spec_form_prod(5, 9, 0), spec_form_prod(6, 9, 0),
    ]);
    proof {
        assert forall|cols: Seq<E>| cols.len() == 14 implies
            store0.eval_spec(cols) == e_add_spec(
                e_add_spec(
                    e_add_spec(
                        e_add_spec(
                            spec_form_eval(spec_form_col(8, 0), cols),
                            spec_form_eval(spec_form_prod(5, 8, 0), cols),
                        ),
                        spec_form_eval(spec_form_prod(6, 8, 0), cols),
                    ),
                    spec_form_eval(spec_form_prod(5, 0, 2), cols),
                ),
                spec_form_eval(spec_form_prod(6, 1, 0), cols),
            )
        by {
            lemma_e_mul_comm(e_one(), s0a.eval_spec(cols)); lemma_e_mul_one(s0a.eval_spec(cols));
            lemma_e_mul_comm(e_one(), s0b.eval_spec(cols)); lemma_e_mul_one(s0b.eval_spec(cols));
            lemma_e_mul_comm(e_one(), s0c.eval_spec(cols)); lemma_e_mul_one(s0c.eval_spec(cols));
            lemma_e_mul_comm(e_one(), s0d.eval_spec(cols)); lemma_e_mul_one(s0d.eval_spec(cols));
        };
        lemma_form_equiv_sum5(
            store0,
            spec_form_col(8, 0), spec_form_prod(5, 8, 0), spec_form_prod(6, 8, 0),
            spec_form_prod(5, 0, 2), spec_form_prod(6, 1, 0), 14,
        );
        assert forall|cols: Seq<E>| cols.len() == 14 implies
            store1.eval_spec(cols) == e_add_spec(
                e_add_spec(
                    spec_form_eval(spec_form_col(9, 0), cols),
                    spec_form_eval(spec_form_prod(5, 9, 0), cols),
                ),
                spec_form_eval(spec_form_prod(6, 9, 0), cols),
            )
        by {
            lemma_e_mul_comm(e_one(), s1a.eval_spec(cols)); lemma_e_mul_one(s1a.eval_spec(cols));
            lemma_e_mul_comm(e_one(), s1b.eval_spec(cols)); lemma_e_mul_one(s1b.eval_spec(cols));
        };
        lemma_form_equiv_sum3(store1, spec_form_col(9, 0), spec_form_prod(5, 9, 0), spec_form_prod(6, 9, 0), 14);
    }

    let mut flushes = Flushes::new();
    flushes.state_step(0, 1, Ghost(14));
    let mut operands: Vec<Form> = Vec::new();
    operands.push(col(2, 0));
    operands.push(col(3, 0));
    operands.push(col(4, 0));
    operands.push(col(5, 0));
    operands.push(col(6, 0));
    let ghost s_ops = seq![
        spec_form_col(2, 0), spec_form_col(3, 0), spec_form_col(4, 0),
        spec_form_col(5, 0), spec_form_col(6, 0),
    ];
    proof { assert(form_vec_equiv(operands@, s_ops, 14)); }
    flushes.bytecode(0, 13, OP_DEREF, operands.as_slice(), Ghost(14), Ghost(s_ops));
    flushes.memory(
        prod(1, 2, 0), 10, col(7, 0), constant(E::ZERO), Ghost(14),
        Ghost(spec_form_prod(1, 2, 0)), Ghost(spec_form_col(7, 0)), Ghost(spec_form_const(e_zero())),
    );
    flushes.memory(
        prod(7, 3, 0), 11, store0, store1, Ghost(14),
        Ghost(spec_form_prod(7, 3, 0)), Ghost(sp_store0), Ghost(sp_store1),
    );
    flushes.memory(
        prod(1, 4, 0), 12, col(8, 0), col(9, 0), Ghost(14),
        Ghost(spec_form_prod(1, 4, 0)), Ghost(spec_form_col(8, 0)), Ghost(spec_form_col(9, 0)),
    );
    proof {
        let pairs = spec_table_flush_pairs(OP_DEREF as nat);
        assert(Seq::new(2, |i: int| if i < seq![7nat].len() { spec_form_col(seq![7nat][i], 0) } else { spec_form_const(e_zero()) }) =~= seq![spec_form_col(7, 0), spec_form_const(e_zero())]);
        assert(Seq::new(2, |i: int| if i < seq![8nat, 9].len() { spec_form_col(seq![8nat, 9][i], 0) } else { spec_form_const(e_zero()) }) =~= seq![spec_form_col(8, 0), spec_form_col(9, 0)]);
        assert forall|i: int| 0 <= i < 5 implies (
            #[trigger] form_vec_equiv(flushes.push@[i]@, pairs[i].0, 14) &&
            form_vec_equiv(flushes.pull@[i]@, pairs[i].1, 14)
        ) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else {}
        };
    }
    flushes
}

fn flushes_jump() -> (out: Flushes)
    ensures
        out.wf(14),
        out.push.len() == 5,
        flushes_match_pairs(out, spec_table_flush_pairs(OP_JUMP as nat), 14),
{
    // JUMP_COLUMNS: 0:pc, 1:fp, 2:o_c, 3:o_d, 4:o_f, 5:v_cond, 6:v_pc, 7:v_fp, 8:cnt_c, 9:cnt_d, 10:cnt_f, 11:cnt_bc, 12:w, 13:b
    let mut flushes = Flushes::new();
    let mut npc = prod(13, 6, 0);
    let npc2 = prod(13, 0, 1);
    let npc3 = col(0, 1);
    npc.add_scaled(&npc2, E::ONE);
    npc.add_scaled(&npc3, E::ONE);

    let mut nfp = prod(13, 7, 0);
    let nfp2 = prod(13, 1, 0);
    let nfp3 = col(1, 0);
    nfp.add_scaled(&nfp2, E::ONE);
    nfp.add_scaled(&nfp3, E::ONE);

    let ghost s_npc = spec_form_add(spec_form_add(spec_form_prod(13, 6, 0), spec_form_prod(13, 0, 1)), spec_form_col(0, 1));
    let ghost s_nfp = spec_form_add(spec_form_add(spec_form_prod(13, 7, 0), spec_form_prod(13, 1, 0)), spec_form_col(1, 0));
    proof {
        assert forall|cols: Seq<E>| cols.len() == 14 implies
            npc.eval_spec(cols) == spec_form_eval(s_npc, cols)
        by {
            lemma_e_mul_comm(e_one(), npc2.eval_spec(cols)); lemma_e_mul_one(npc2.eval_spec(cols));
            lemma_e_mul_comm(e_one(), npc3.eval_spec(cols)); lemma_e_mul_one(npc3.eval_spec(cols));
            lemma_spec_form_add_eval(spec_form_prod(13, 6, 0), spec_form_prod(13, 0, 1), cols);
            lemma_spec_form_add_eval(spec_form_add(spec_form_prod(13, 6, 0), spec_form_prod(13, 0, 1)), spec_form_col(0, 1), cols);
        };
        assert forall|cols: Seq<E>| cols.len() == 14 implies
            nfp.eval_spec(cols) == spec_form_eval(s_nfp, cols)
        by {
            lemma_e_mul_comm(e_one(), nfp2.eval_spec(cols)); lemma_e_mul_one(nfp2.eval_spec(cols));
            lemma_e_mul_comm(e_one(), nfp3.eval_spec(cols)); lemma_e_mul_one(nfp3.eval_spec(cols));
            lemma_spec_form_add_eval(spec_form_prod(13, 7, 0), spec_form_prod(13, 1, 0), cols);
            lemma_spec_form_add_eval(spec_form_add(spec_form_prod(13, 7, 0), spec_form_prod(13, 1, 0)), spec_form_col(1, 0), cols);
        };
    }

    flushes.state_derived(0, 1, npc, nfp, Ghost(14), Ghost(s_npc), Ghost(s_nfp));
    let mut operands: Vec<Form> = Vec::new();
    operands.push(col(2, 0));
    operands.push(col(3, 0));
    operands.push(col(4, 0));
    operands.push(constant(E::ZERO));
    operands.push(constant(E::ZERO));
    let ghost s_ops = seq![
        spec_form_col(2, 0), spec_form_col(3, 0), spec_form_col(4, 0),
        spec_form_const(e_zero()), spec_form_const(e_zero()),
    ];
    proof { assert(form_vec_equiv(operands@, s_ops, 14)); }
    flushes.bytecode(0, 11, OP_JUMP, operands.as_slice(), Ghost(14), Ghost(s_ops));
    flushes.memory(
        prod(1, 2, 0), 8, col(5, 0), constant(E::ZERO), Ghost(14),
        Ghost(spec_form_prod(1, 2, 0)), Ghost(spec_form_col(5, 0)), Ghost(spec_form_const(e_zero())),
    );
    flushes.memory(
        prod(1, 3, 0), 9, col(6, 0), constant(E::ZERO), Ghost(14),
        Ghost(spec_form_prod(1, 3, 0)), Ghost(spec_form_col(6, 0)), Ghost(spec_form_const(e_zero())),
    );
    flushes.memory(
        prod(1, 4, 0), 10, col(7, 0), constant(E::ZERO), Ghost(14),
        Ghost(spec_form_prod(1, 4, 0)), Ghost(spec_form_col(7, 0)), Ghost(spec_form_const(e_zero())),
    );
    proof {
        let pairs = spec_table_flush_pairs(OP_JUMP as nat);
        assert(Seq::new(2, |i: int| if i < seq![5nat].len() { spec_form_col(seq![5nat][i], 0) } else { spec_form_const(e_zero()) }) =~= seq![spec_form_col(5, 0), spec_form_const(e_zero())]);
        assert(Seq::new(2, |i: int| if i < seq![6nat].len() { spec_form_col(seq![6nat][i], 0) } else { spec_form_const(e_zero()) }) =~= seq![spec_form_col(6, 0), spec_form_const(e_zero())]);
        assert(Seq::new(2, |i: int| if i < seq![7nat].len() { spec_form_col(seq![7nat][i], 0) } else { spec_form_const(e_zero()) }) =~= seq![spec_form_col(7, 0), spec_form_const(e_zero())]);
        assert forall|i: int| 0 <= i < 5 implies (
            #[trigger] form_vec_equiv(flushes.push@[i]@, pairs[i].0, 14) &&
            form_vec_equiv(flushes.pull@[i]@, pairs[i].1, 14)
        ) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else {}
        };
    }
    flushes
}

fn flushes_keccak() -> (out: Flushes)
    ensures
        out.wf((KECCAK_CNT_BC + 1) as usize),
        out.push.len() == 28,
        flushes_match_pairs(out, spec_table_flush_pairs(OP_KECCAK as nat), (KECCAK_CNT_BC + 1) as nat),
{
    // KECCAK_HEAD: 0:pc, 1:fp, 2:o_m0, 3:o_m1, 4:o_m2, 5:o_m3, 6:o_tail, 7:o_b8, 8:o_cap, 9:o_out, 10:odd_in, 11:odd_out, 12:out_two, 13:out_all, 14:free
    let width: usize = KECCAK_CNT_BC + 1;
    let ghost pairs = spec_table_flush_pairs(OP_KECCAK as nat);
    let mut flushes = Flushes::new();
    flushes.state_step(0, 1, Ghost(width));
    let mut operands: Vec<Form> = Vec::new();
    let mut oi: usize = 2;
    while oi < 14
        invariant
            2 <= oi <= 14,
            width == KECCAK_CNT_BC + 1,
            operands.len() == oi - 2,
            forall|j: int| 0 <= j < operands@.len() ==> operands@[j].wf(width),
            forall|j: int| 0 <= j < operands@.len() ==> form_equiv(operands@[j], spec_form_col((2 + j) as nat, 0), width as nat),
        decreases 14 - oi,
    {
        operands.push(col(oi, 0));
        oi = oi + 1;
    }
    let ghost bc_ops = Seq::new(12, |i: int| spec_form_col((2 + i) as nat, 0));
    proof { assert(form_vec_equiv(operands@, bc_ops, width as nat)); }
    flushes.bytecode(0, KECCAK_CNT_BC, OP_KECCAK, operands.as_slice(), Ghost(width), Ghost(bc_ops));
    let even = keccak_cell_lanes(false);
    let odd = keccak_cell_lanes(true);

    // Side 0: 13 read cells
    let mut cell: usize = 0;
    while cell < KECCAK_CELLS
        invariant
            0 <= cell <= KECCAK_CELLS,
            width == KECCAK_CNT_BC + 1,
            pairs == spec_table_flush_pairs(OP_KECCAK as nat),
            flushes.wf(width),
            flushes.push.len() == 2 + cell,
            flushes.pull.len() == 2 + cell,
            forall|k: int| 0 <= k < 2 + cell ==> (
                form_vec_equiv(flushes.push@[k]@, (#[trigger] pairs[k]).0, width as nat) &&
                form_vec_equiv(flushes.pull@[k]@, pairs[k].1, width as nat)
            ),
            even.len() == KECCAK_CELLS,
            odd.len() == KECCAK_CELLS,
            forall|c: int| 0 <= c < KECCAK_CELLS ==> (
                even@[c] == keccak_cell_lane_spec(false, c as nat) &&
                odd@[c] == keccak_cell_lane_spec(true, c as nat) &&
                (even@[c].0 is Some ==> even@[c].0.unwrap() < STATE_LANES) &&
                (even@[c].1 is Some ==> even@[c].1.unwrap() < STATE_LANES) &&
                (odd@[c].0 is Some ==> odd@[c].0.unwrap() < STATE_LANES) &&
                (odd@[c].1 is Some ==> odd@[c].1.unwrap() < STATE_LANES)
            ),
        decreases KECCAK_CELLS - cell,
    {
        let e0 = match even[cell].0 { Some(l) => Some(KECCAK_IN + l), None => None };
        let e1 = match even[cell].1 { Some(l) => Some(KECCAK_IN + l), None => None };
        let o0 = match odd[cell].0 { Some(l) => Some(KECCAK_IN + l), None => None };
        let o1 = match odd[cell].1 { Some(l) => Some(KECCAK_IN + l), None => None };
        let v0 = layout_limb(e0, o0, 10, Some(14), Ghost(width));
        let v1 = layout_limb(e1, o1, 10, Some(14), Ghost(width));
        let addr = if cell < 4 {
            prod(1, 2 + cell, 0)
        } else if cell < 8 {
            prod(1, 6, (cell - 4) as u64)
        } else if cell == 8 {
            prod(1, 7, 0)
        } else {
            prod(1, 8, (cell - 9) as u64)
        };
        let ghost c = cell as nat;
        let ghost s_addr = if c < 4 { spec_form_prod(1, 2 + c, 0) }
            else if c < 8 { spec_form_prod(1, 6, (c - 4) as nat) }
            else if c == 8 { spec_form_prod(1, 7, 0) }
            else { spec_form_prod(1, 8, (c - 9) as nat) };
        let ghost ev = spec_keccak_cell_lanes(false, c);
        let ghost od = spec_keccak_cell_lanes(true, c);
        let ghost s_lo = spec_layout_limb(
            match ev.0 { Some(l) => Some((KECCAK_IN as nat) + l), None => None },
            match od.0 { Some(l) => Some((KECCAK_IN as nat) + l), None => None },
            10, Some(14),
        );
        let ghost s_hi = spec_layout_limb(
            match ev.1 { Some(l) => Some((KECCAK_IN as nat) + l), None => None },
            match od.1 { Some(l) => Some((KECCAK_IN as nat) + l), None => None },
            10, Some(14),
        );
        proof {
            assert(opt_usize_to_nat(e0) == match ev.0 { Some(l) => Some((KECCAK_IN as nat) + l), None => None });
            assert(opt_usize_to_nat(o0) == match od.0 { Some(l) => Some((KECCAK_IN as nat) + l), None => None });
            assert(opt_usize_to_nat(e1) == match ev.1 { Some(l) => Some((KECCAK_IN as nat) + l), None => None });
            assert(opt_usize_to_nat(o1) == match od.1 { Some(l) => Some((KECCAK_IN as nat) + l), None => None });
        }
        let ghost old_pu = flushes.push@;
        let ghost old_pl = flushes.pull@;
        flushes.memory(addr, KECCAK_CNT + cell, v0, v1, Ghost(width), Ghost(s_addr), Ghost(s_lo), Ghost(s_hi));
        proof {
            assert(pairs[(2 + cell) as int] == spec_flush_memory(s_addr, (KECCAK_CNT as nat) + c, seq![s_lo, s_hi]));
            assert forall|k: int| 0 <= k < 2 + cell + 1 implies (
                form_vec_equiv(flushes.push@[k]@, (#[trigger] pairs[k]).0, width as nat) &&
                form_vec_equiv(flushes.pull@[k]@, pairs[k].1, width as nat)
            ) by {
                if k < 2 + cell {
                    assert(flushes.push@.drop_last()[k] == old_pu[k] && flushes.pull@.drop_last()[k] == old_pl[k]);
                    assert(flushes.push@[k] == old_pu[k] && flushes.pull@[k] == old_pl[k]);
                } else {
                    assert(flushes.push@[k] == flushes.push@.last() && flushes.pull@[k] == flushes.pull@.last());
                }
            };
        }
        cell = cell + 1;
    }

    // Side 1: 13 written cells
    let mut cell2: usize = 0;
    while cell2 < KECCAK_CELLS
        invariant
            0 <= cell2 <= KECCAK_CELLS,
            width == KECCAK_CNT_BC + 1,
            pairs == spec_table_flush_pairs(OP_KECCAK as nat),
            flushes.wf(width),
            flushes.push.len() == 2 + KECCAK_CELLS + cell2,
            flushes.pull.len() == 2 + KECCAK_CELLS + cell2,
            forall|k: int| 0 <= k < 2 + KECCAK_CELLS + cell2 ==> (
                form_vec_equiv(flushes.push@[k]@, (#[trigger] pairs[k]).0, width as nat) &&
                form_vec_equiv(flushes.pull@[k]@, pairs[k].1, width as nat)
            ),
            even.len() == KECCAK_CELLS,
            odd.len() == KECCAK_CELLS,
            forall|c: int| 0 <= c < KECCAK_CELLS ==> (
                even@[c] == keccak_cell_lane_spec(false, c as nat) &&
                odd@[c] == keccak_cell_lane_spec(true, c as nat) &&
                (even@[c].0 is Some ==> even@[c].0.unwrap() < STATE_LANES) &&
                (even@[c].1 is Some ==> even@[c].1.unwrap() < STATE_LANES) &&
                (odd@[c].0 is Some ==> odd@[c].0.unwrap() < STATE_LANES) &&
                (odd@[c].1 is Some ==> odd@[c].1.unwrap() < STATE_LANES)
            ),
        decreases KECCAK_CELLS - cell2,
    {
        let e0 = match even[cell2].0 { Some(l) => Some(KECCAK_OUT + l), None => None };
        let e1 = match even[cell2].1 { Some(l) => Some(KECCAK_OUT + l), None => None };
        let o0 = match odd[cell2].0 { Some(l) => Some(KECCAK_OUT + l), None => None };
        let o1 = match odd[cell2].1 { Some(l) => Some(KECCAK_OUT + l), None => None };
        let v0 = layout_limb(e0, o0, 11, None, Ghost(width));
        let v1 = layout_limb(e1, o1, 11, None, Ghost(width));
        let count = KECCAK_CNT + KECCAK_CELLS + cell2;
        let ghost c = cell2 as nat;
        let ghost ev = spec_keccak_cell_lanes(false, c);
        let ghost od = spec_keccak_cell_lanes(true, c);
        let ghost s_lo = spec_layout_limb(
            match ev.0 { Some(l) => Some((KECCAK_OUT as nat) + l), None => None },
            match od.0 { Some(l) => Some((KECCAK_OUT as nat) + l), None => None },
            11, None,
        );
        let ghost s_hi = spec_layout_limb(
            match ev.1 { Some(l) => Some((KECCAK_OUT as nat) + l), None => None },
            match od.1 { Some(l) => Some((KECCAK_OUT as nat) + l), None => None },
            11, None,
        );
        proof {
            assert(opt_usize_to_nat(e0) == match ev.0 { Some(l) => Some((KECCAK_OUT as nat) + l), None => None });
            assert(opt_usize_to_nat(o0) == match od.0 { Some(l) => Some((KECCAK_OUT as nat) + l), None => None });
            assert(opt_usize_to_nat(e1) == match ev.1 { Some(l) => Some((KECCAK_OUT as nat) + l), None => None });
            assert(opt_usize_to_nat(o1) == match od.1 { Some(l) => Some((KECCAK_OUT as nat) + l), None => None });
        }
        let ghost old_pu = flushes.push@;
        let ghost old_pl = flushes.pull@;
        if cell2 == 0 {
            flushes.memory(
                prod(1, 9, 0), count, v0, v1, Ghost(width),
                Ghost(spec_form_prod(1, 9, 0)), Ghost(s_lo), Ghost(s_hi),
            );
            proof {
                assert(pairs[(2 + KECCAK_CELLS + cell2) as int] == spec_flush_memory(spec_form_prod(1, 9, 0), count as nat, seq![s_lo, s_hi]));
                assert(form_vec_equiv(flushes.push@.last()@, pairs[(2 + KECCAK_CELLS + cell2) as int].0, width as nat));
                assert(form_vec_equiv(flushes.pull@.last()@, pairs[(2 + KECCAK_CELLS + cell2) as int].1, width as nat));
                assert forall|k: int| 0 <= k < 2 + KECCAK_CELLS + cell2 + 1 implies (
                    form_vec_equiv(flushes.push@[k]@, (#[trigger] pairs[k]).0, width as nat) &&
                    form_vec_equiv(flushes.pull@[k]@, pairs[k].1, width as nat)
                ) by {
                    if k < 2 + KECCAK_CELLS + cell2 {
                        assert(form_vec_equiv(old_pu[k]@, pairs[k].0, width as nat));
                        assert(flushes.push@.drop_last()[k] == old_pu[k] && flushes.pull@.drop_last()[k] == old_pl[k]);
                        assert(flushes.push@[k] == old_pu[k] && flushes.pull@[k] == old_pl[k]);
                    } else {
                        assert(flushes.push@[k] == flushes.push@.last() && flushes.pull@[k] == flushes.pull@.last());
                    }
                };
            }
        } else {
            let flag = if cell2 == 1 { 12 } else { 13 };
            flushes.memory_if(
                flag, prod(1, 9, cell2 as u64), count, v0, v1, Ghost(width),
                Ghost(spec_form_prod(1, 9, c)), Ghost(s_lo), Ghost(s_hi),
            );
            proof {
                assert(pairs[(2 + KECCAK_CELLS + cell2) as int] == spec_flush_memory_if(flag as nat, spec_form_prod(1, 9, c), count as nat, seq![s_lo, s_hi]));
                assert(form_vec_equiv(flushes.push@.last()@, pairs[(2 + KECCAK_CELLS + cell2) as int].0, width as nat));
                assert(form_vec_equiv(flushes.pull@.last()@, pairs[(2 + KECCAK_CELLS + cell2) as int].1, width as nat));
                assert forall|k: int| 0 <= k < 2 + KECCAK_CELLS + cell2 + 1 implies (
                    form_vec_equiv(flushes.push@[k]@, (#[trigger] pairs[k]).0, width as nat) &&
                    form_vec_equiv(flushes.pull@[k]@, pairs[k].1, width as nat)
                ) by {
                    if k < 2 + KECCAK_CELLS + cell2 {
                        assert(form_vec_equiv(old_pu[k]@, pairs[k].0, width as nat));
                        assert(flushes.push@.drop_last()[k] == old_pu[k] && flushes.pull@.drop_last()[k] == old_pl[k]);
                        assert(flushes.push@[k] == old_pu[k] && flushes.pull@[k] == old_pl[k]);
                    } else {
                        assert(flushes.push@[k] == flushes.push@.last() && flushes.pull@[k] == flushes.pull@.last());
                    }
                };
            }
        }
        cell2 = cell2 + 1;
    }
    flushes
}

/// One instruction's table: its opcode, width, count-column indices, padding row, and bus flushes.
pub struct Table {
    pub opcode: usize,
    pub width: usize,
    pub count_cols: Vec<usize>,
    pub padding: Vec<E>,
    pub flushes: Flushes,
}

impl Table {
    pub open spec fn wf(&self) -> bool {
        self.opcode < N_TABLES &&
        self.width == TABLE_WIDTHS[self.opcode as int] &&
        self.padding.len() == self.width &&
        self.flushes.wf(self.width) &&
        (forall|i: int| 0 <= i < self.count_cols@.len() ==> self.count_cols@[i] < self.width)
    }

    pub fn width(&self) -> (out: usize)
        ensures
            out == self.width,
    {
        self.width
    }

    pub fn n_constraints(&self) -> (out: usize)
        ensures
            out == (if self.opcode == OP_JUMP { 2usize } else { 0usize }),
    {
        if self.opcode == OP_JUMP { 2 } else { 0 }
    }

    /// Evaluates the table's polynomial constraints at `columns` (`jump_constraints` for `OP_JUMP`).
    pub fn eval_constraints(&self, columns: &[E]) -> (out: Vec<E>)
        requires
            self.wf(),
            columns.len() == self.width,
        ensures
            out.len() == (if self.opcode == OP_JUMP { 2usize } else { 0usize }),
            out@ == spec_table_constraints(self.opcode as nat, columns@),
    {
        let mut out: Vec<E> = Vec::new();
        if self.opcode == OP_JUMP {
            // JUMP_COLUMNS: 5:v_cond, 12:w, 13:b -> [b + v_cond * w, v_cond * (b + 1)]
            let condition = columns[5];
            let inverse = columns[12];
            let flag = columns[13];
            out.push(flag.add_e(condition.mul_e(inverse)));
            out.push(condition.mul_e(flag.add_e(E::ONE)));
        }
        proof {
            assert(out@ =~= spec_table_constraints(self.opcode as nat, columns@));
        }
        out
    }
}

fn zero_vec_e(n: usize) -> (out: Vec<E>)
    ensures
        out.len() == n,
        out@ == Seq::new(n as nat, |_i: int| e_zero()),
{
    let mut v: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            v.len() == i,
            forall|k: int| 0 <= k < i ==> v@[k] == e_zero(),
        decreases n - i,
    {
        v.push(E::ZERO);
        i = i + 1;
    }
    proof {
        assert(v@ =~= Seq::new(n as nat, |_i: int| e_zero()));
    }
    v
}

pub fn tables() -> (out: Vec<Table>)
    ensures
        out.len() == N_TABLES,
        forall|i: int| 0 <= i < N_TABLES ==> (
            out@[i].wf() &&
            out@[i].opcode == i &&
            out@[i].padding@ == spec_table_padding(i as nat) &&
            flushes_match_pairs(out@[i].flushes, spec_table_flush_pairs(i as nat), out@[i].width as nat) &&
            out@[i].count_cols@.len() == spec_table_count_cols(i as nat).len() &&
            (forall|k: int| 0 <= k < out@[i].count_cols@.len() ==> out@[i].count_cols@[k] as nat == spec_table_count_cols(i as nat)[k])
        ),
        out@[OP_XOR as int].flushes.push.len() == 5,
        out@[OP_MUL as int].flushes.push.len() == 5,
        out@[OP_SET as int].flushes.push.len() == 3,
        out@[OP_DEREF as int].flushes.push.len() == 5,
        out@[OP_JUMP as int].flushes.push.len() == 5,
        out@[OP_KECCAK as int].flushes.push.len() == 28,
        out@[OP_XOR as int].count_cols.len() == 4,
        out@[OP_MUL as int].count_cols.len() == 4,
        out@[OP_SET as int].count_cols.len() == 2,
        out@[OP_DEREF as int].count_cols.len() == 4,
        out@[OP_JUMP as int].count_cols.len() == 4,
        out@[OP_KECCAK as int].count_cols.len() == 27,
{
    let mut xor_cnt: Vec<usize> = Vec::new();
    xor_cnt.push(9); xor_cnt.push(10); xor_cnt.push(11); xor_cnt.push(12);
    let mut mul_cnt: Vec<usize> = Vec::new();
    mul_cnt.push(9); mul_cnt.push(10); mul_cnt.push(11); mul_cnt.push(12);
    let mut set_cnt: Vec<usize> = Vec::new();
    set_cnt.push(5); set_cnt.push(6);
    let mut deref_cnt: Vec<usize> = Vec::new();
    deref_cnt.push(10); deref_cnt.push(11); deref_cnt.push(12); deref_cnt.push(13);
    let mut jump_cnt: Vec<usize> = Vec::new();
    jump_cnt.push(8); jump_cnt.push(9); jump_cnt.push(10); jump_cnt.push(11);

    let mut keccak_cnt: Vec<usize> = Vec::new();
    let mut kc: usize = KECCAK_CNT;
    while kc <= KECCAK_CNT_BC
        invariant
            KECCAK_CNT <= kc <= KECCAK_CNT_BC + 1,
            keccak_cnt.len() == kc - KECCAK_CNT,
            forall|i: int| 0 <= i < keccak_cnt@.len() ==> keccak_cnt@[i] == (KECCAK_CNT + i) as usize && keccak_cnt@[i] < KECCAK_CNT_BC + 1,
        decreases KECCAK_CNT_BC + 1 - kc,
    {
        keccak_cnt.push(kc);
        kc = kc + 1;
    }

    // KECCAK padding row: all zeros except output lanes = keccak_f([0; 25])!
    let mut keccak_pad = zero_vec_e(KECCAK_CNT_BC + 1);
    let mut state: [u64; STATE_LANES] = [0u64; STATE_LANES];
    proof {
        assert(state@ =~= Seq::new(25, |_i: int| 0u64));
    }
    keccak_f(&mut state);
    let mut l: usize = 0;
    while l < STATE_LANES
        invariant
            0 <= l <= STATE_LANES,
            keccak_pad.len() == KECCAK_CNT_BC + 1,
            state@ == crate::hash::keccak_f_spec(Seq::new(25, |_i: int| 0u64)),
            forall|k: int| 0 <= k < KECCAK_CNT_BC + 1 ==> keccak_pad@[k] == (
                if (KECCAK_OUT as int) <= k && k < (KECCAK_OUT as int) + l {
                    E { c0: state@[k - (KECCAK_OUT as int)], c1: 0u64 }
                } else {
                    e_zero()
                }
            ),
        decreases STATE_LANES - l,
    {
        keccak_pad.set(KECCAK_OUT + l, E::new(state[l], 0));
        l = l + 1;
    }
    proof {
        assert(keccak_pad@ =~= spec_table_padding(OP_KECCAK as nat));
    }

    let mut out: Vec<Table> = Vec::new();
    out.push(Table { opcode: OP_XOR, width: 13, count_cols: xor_cnt, padding: zero_vec_e(13), flushes: flushes_arith(OP_XOR, false) });
    out.push(Table { opcode: OP_MUL, width: 13, count_cols: mul_cnt, padding: zero_vec_e(13), flushes: flushes_arith(OP_MUL, true) });
    out.push(Table { opcode: OP_SET, width: 7, count_cols: set_cnt, padding: zero_vec_e(7), flushes: flushes_set() });
    out.push(Table { opcode: OP_DEREF, width: 14, count_cols: deref_cnt, padding: zero_vec_e(14), flushes: flushes_deref() });
    out.push(Table { opcode: OP_JUMP, width: 14, count_cols: jump_cnt, padding: zero_vec_e(14), flushes: flushes_jump() });
    out.push(Table { opcode: OP_KECCAK, width: KECCAK_CNT_BC + 1, count_cols: keccak_cnt, padding: keccak_pad, flushes: flushes_keccak() });
    proof {
        assert forall|i: int| 0 <= i < N_TABLES implies (
            out@[i].wf() &&
            out@[i].opcode == i &&
            out@[i].padding@ == spec_table_padding(i as nat) &&
            flushes_match_pairs(out@[i].flushes, spec_table_flush_pairs(i as nat), out@[i].width as nat) &&
            out@[i].count_cols@.len() == spec_table_count_cols(i as nat).len() &&
            (forall|k: int| 0 <= k < out@[i].count_cols@.len() ==> out@[i].count_cols@[k] as nat == spec_table_count_cols(i as nat)[k])
        ) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {} else {}
        };
    }
    out
}

#[derive(Clone, Debug)]
pub struct BusBlock {
    pub log_rows: usize,
    pub rows: u64,
    pub coordinates: Vec<Form>,
    pub owner: usize,
}

impl BusBlock {
    pub open spec fn wf(&self, table_log_heights: Seq<usize>) -> bool {
        self.owner < N_TABLES &&
        table_log_heights.len() == N_TABLES &&
        self.log_rows == table_log_heights[self.owner as int] &&
        self.log_rows <= MAX_TABLE_LOG &&
        (self.rows as nat) <= pow2(self.log_rows as nat) &&
        self.coordinates.len() <= 16 &&
        forall|j: int| 0 <= j < self.coordinates@.len() ==>
            self.coordinates@[j].wf(TABLE_WIDTHS[self.owner as int])
    }
}

pub struct Layout<'a> {
    pub log_memory: usize,
    pub log_bytecode: usize,
    pub bytecode: &'a Bytecode,
    pub tables: Vec<Table>,
    pub push: Vec<BusBlock>,
    pub pull: Vec<BusBlock>,
    pub count: Vec<BusBlock>,
    pub placements: Vec<Option<Placement>>,
    pub stack_log: usize,
    pub stack_lanes: usize,
    pub table_log_heights: Vec<usize>,
    pub keccak: KeccakShape,
}

pub open spec fn col_table_owner(c: int) -> int {
    if c < 5 { -1 }
    else if c < 18 { 0 }
    else if c < 31 { 1 }
    else if c < 38 { 2 }
    else if c < 52 { 3 }
    else if c < 66 { 4 }
    else { 5 }
}

pub open spec fn push_block_owner(k: int) -> int {
    if k < 5 { 0 } else if k < 10 { 1 } else if k < 13 { 2 } else if k < 18 { 3 } else if k < 23 { 4 } else { 5 }
}

pub open spec fn count_block_owner(k: int) -> int {
    if k < 4 { 0 } else if k < 8 { 1 } else if k < 10 { 2 } else if k < 14 { 3 } else if k < 18 { 4 } else { 5 }
}

impl<'a> Layout<'a> {
    pub open spec fn wf(&self) -> bool {
        MIN_LOG_MEMORY <= self.log_memory <= MAX_LOG_MEMORY &&
        self.log_bytecode <= MAX_LOG_BYTECODE &&
        self.bytecode.wf() &&
        self.bytecode.len as nat == pow2((self.log_bytecode + BUS_BITS) as nat) &&
        self.tables.len() == N_TABLES &&
        self.table_log_heights.len() == N_TABLES &&
        (forall|i: int| 0 <= i < N_TABLES ==> (
            self.tables@[i].wf() &&
            self.tables@[i].opcode == i &&
            TABLE_LOG_FLOORS[i] <= self.table_log_heights@[i] <= MAX_TABLE_LOG
        )) &&
        self.keccak.wf() &&
        self.keccak.log_steps == self.table_log_heights@[OP_KECCAK as int] &&
        self.keccak.depth == KECCAK_DEPTH &&
        self.push.len() == 51 &&
        self.pull.len() == 51 &&
        self.count.len() == 45 &&
        (forall|i: int| 0 <= i < self.push@.len() ==> (#[trigger] self.push@[i]).wf(self.table_log_heights@) && self.push@[i].owner == push_block_owner(i)) &&
        (forall|i: int| 0 <= i < self.pull@.len() ==> (#[trigger] self.pull@[i]).wf(self.table_log_heights@) && self.pull@[i].owner == push_block_owner(i)) &&
        (forall|i: int| 0 <= i < self.count@.len() ==>
            (#[trigger] self.count@[i]).wf(self.table_log_heights@) && self.count@[i].coordinates.len() == 1 && self.count@[i].owner == count_block_owner(i)) &&
        self.placements.len() == TOTAL_COLUMNS &&
        self.placements@[MEMORY_0 as int] is Some &&
        self.placements@[MEMORY_0 as int].unwrap().variables == self.log_memory &&
        self.placements@[MEMORY_1 as int] is Some &&
        self.placements@[MEMORY_1 as int].unwrap().variables == self.log_memory &&
        self.placements@[MEMORY_FINAL_COUNTERS as int] is Some &&
        self.placements@[MEMORY_FINAL_COUNTERS as int].unwrap().variables == self.log_memory &&
        self.placements@[BYTECODE_FINAL_COUNTERS as int] is Some &&
        self.placements@[BYTECODE_FINAL_COUNTERS as int].unwrap().variables == self.log_bytecode &&
        self.placements@[QKECCAK as int] is Some &&
        self.placements@[QKECCAK as int].unwrap().variables ==
            self.keccak.log_steps + log2_ceil_keccak_slots(self.keccak) &&
        (forall|c: int| 0 <= c < TOTAL_COLUMNS ==> (
            (#[trigger] self.placements@[c]) is Some ==> (
                self.placements@[c].unwrap().variables <= self.stack_log &&
                (c >= NUM_GLOBAL_COLUMNS ==> self.placements@[c].unwrap().variables == self.table_log_heights@[col_table_owner(c)])
            )
        )) &&
        MIN_STACKED_LOG <= self.stack_log < 60 &&
        self.stack_lanes <= 64
    }
}

fn compute_table_log_heights(table_rows: &[u64]) -> (out: Vec<usize>)
    requires
        table_rows.len() == N_TABLES,
        forall|i: int| 0 <= i < N_TABLES ==> table_rows@[i] <= (1u64 << 30u64),
    ensures
        out.len() == N_TABLES,
        forall|i: int| 0 <= i < N_TABLES ==> (
            TABLE_LOG_FLOORS[i] <= #[trigger] out@[i] <= MAX_TABLE_LOG &&
            (table_rows@[i] as nat) <= pow2(out@[i] as nat) &&
            out@[i] as nat == ({
                let c = crate::protocol_spec::spec_log2_ceil(table_rows@[i] as nat);
                let fl = spec_table_log_floor(i as nat);
                if c >= fl { c } else { fl }
            })
        ),
{
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < N_TABLES
        invariant
            0 <= i <= N_TABLES,
            table_rows.len() == N_TABLES,
            forall|k: int| 0 <= k < N_TABLES ==> table_rows@[k] <= (1u64 << 30u64),
            out.len() == i,
            forall|k: int| 0 <= k < i ==> (
                TABLE_LOG_FLOORS[k] <= #[trigger] out@[k] <= MAX_TABLE_LOG &&
                (table_rows@[k] as nat) <= pow2(out@[k] as nat) &&
                out@[k] as nat == ({
                    let c = crate::protocol_spec::spec_log2_ceil(table_rows@[k] as nat);
                    let fl = spec_table_log_floor(k as nat);
                    if c >= fl { c } else { fl }
                })
            ),
        decreases N_TABLES - i,
    {
        let r = table_rows[i];
        let floor = TABLE_LOG_FLOORS[i];
        let lg = log2_ceil(r);
        proof {
            lemma_spec_log2_ceil_unique(r as nat, lg as nat);
            assert(floor as nat == spec_table_log_floor(i as nat));
            lemma_pow2_u64_shift(30);
            if lg > 30 {
                lemma_pow2_mono(30, (lg - 1) as nat);
                assert(false);
            }
            if r <= 1 {
                assert(pow2(0) == 1);
            }
            assert(floor <= MAX_TABLE_LOG);
        }
        let h = if lg >= floor { lg } else { floor };
        proof {
            lemma_pow2_mono(lg as nat, h as nat);
        }
        out.push(h);
        i = i + 1;
    }
    out
}

fn clone_form_vec(xs: &[Form], Ghost(width): Ghost<usize>) -> (out: Vec<Form>)
    requires
        forall|j: int| 0 <= j < xs@.len() ==> xs@[j].wf(width),
    ensures
        out.len() == xs.len(),
        forall|j: int| 0 <= j < out@.len() ==> out@[j].wf(width),
        forall|j: int| 0 <= j < out@.len() ==> out@[j].terms@ == xs@[j].terms@,
        forall|j: int, cols: Seq<E>| 0 <= j < out@.len() ==> #[trigger] out@[j].eval_spec(cols) == xs@[j].eval_spec(cols),
{
    let mut out: Vec<Form> = Vec::new();
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            0 <= i <= xs.len(),
            out.len() == i,
            forall|j: int| 0 <= j < xs@.len() ==> xs@[j].wf(width),
            forall|j: int| 0 <= j < i ==> out@[j].wf(width) && out@[j].terms@ == xs@[j].terms@,
            forall|j: int, cols: Seq<E>| 0 <= j < i ==> #[trigger] out@[j].eval_spec(cols) == xs@[j].eval_spec(cols),
        decreases xs.len() - i,
    {
        out.push(xs[i].clone_form());
        i = i + 1;
    }
    out
}

fn table_bus_blocks(
    tbls: &[Table],
    heights: &[usize],
    table_rows: &[u64],
) -> (out: (Vec<BusBlock>, Vec<BusBlock>, Vec<BusBlock>))
    requires
        tbls.len() == N_TABLES,
        heights.len() == N_TABLES,
        table_rows.len() == N_TABLES,
        forall|i: int| 0 <= i < N_TABLES ==> (
            tbls@[i].wf() &&
            tbls@[i].opcode == i &&
            heights@[i] <= MAX_TABLE_LOG &&
            (table_rows@[i] as nat) <= pow2(heights@[i] as nat) &&
            flushes_match_pairs(tbls@[i].flushes, spec_table_flush_pairs(i as nat), tbls@[i].width as nat) &&
            tbls@[i].count_cols@.len() == spec_table_count_cols(i as nat).len() &&
            (forall|k: int| 0 <= k < tbls@[i].count_cols@.len() ==> tbls@[i].count_cols@[k] as nat == spec_table_count_cols(i as nat)[k])
        ),
        tbls@[0].flushes.push.len() == 5 && tbls@[1].flushes.push.len() == 5 &&
        tbls@[2].flushes.push.len() == 3 && tbls@[3].flushes.push.len() == 5 &&
        tbls@[4].flushes.push.len() == 5 && tbls@[5].flushes.push.len() == 28,
        tbls@[0].count_cols.len() == 4 && tbls@[1].count_cols.len() == 4 &&
        tbls@[2].count_cols.len() == 2 && tbls@[3].count_cols.len() == 4 &&
        tbls@[4].count_cols.len() == 4 && tbls@[5].count_cols.len() == 27,
    ensures
        out.0.len() == 51,
        out.1.len() == 51,
        out.2.len() == 45,
        forall|k: int| 0 <= k < out.0@.len() ==> (#[trigger] out.0@[k]).wf(heights@) && out.0@[k].owner == push_block_owner(k),
        forall|k: int| 0 <= k < out.1@.len() ==> (#[trigger] out.1@[k]).wf(heights@) && out.1@[k].owner == push_block_owner(k),
        forall|k: int| 0 <= k < out.2@.len() ==> (#[trigger] out.2@[k]).wf(heights@) && out.2@[k].coordinates.len() == 1 && out.2@[k].owner == count_block_owner(k),
        ({
            let h_n = Seq::new(N_TABLES as nat, |i: int| heights@[i] as nat);
            let r_n = Seq::new(N_TABLES as nat, |i: int| table_rows@[i] as nat);
            bus_blocks_equiv(out.0@, spec_collect_bus_blocks_side(h_n, r_n, 0, 0)) &&
            bus_blocks_equiv(out.1@, spec_collect_bus_blocks_side(h_n, r_n, 1, 0)) &&
            bus_blocks_equiv(out.2@, spec_collect_bus_blocks_side(h_n, r_n, 2, 0))
        }),
{
    let ghost h_n = Seq::new(N_TABLES as nat, |i: int| heights@[i] as nat);
    let ghost r_n = Seq::new(N_TABLES as nat, |i: int| table_rows@[i] as nat);
    let ghost sp_push = spec_collect_bus_blocks_side(h_n, r_n, 0, 0);
    let ghost sp_pull = spec_collect_bus_blocks_side(h_n, r_n, 1, 0);
    let ghost sp_count = spec_collect_bus_blocks_side(h_n, r_n, 2, 0);

    let mut push: Vec<BusBlock> = Vec::new();
    let mut pull: Vec<BusBlock> = Vec::new();
    let mut count: Vec<BusBlock> = Vec::new();
    let mut ti: usize = 0;
    while ti < N_TABLES
        invariant
            0 <= ti <= N_TABLES,
            tbls.len() == N_TABLES,
            heights.len() == N_TABLES,
            table_rows.len() == N_TABLES,
            h_n == Seq::new(N_TABLES as nat, |i: int| heights@[i] as nat),
            r_n == Seq::new(N_TABLES as nat, |i: int| table_rows@[i] as nat),
            sp_push == spec_collect_bus_blocks_side(h_n, r_n, 0, 0),
            sp_pull == spec_collect_bus_blocks_side(h_n, r_n, 1, 0),
            sp_count == spec_collect_bus_blocks_side(h_n, r_n, 2, 0),
            forall|i: int| 0 <= i < N_TABLES ==> (
                tbls@[i].wf() &&
                tbls@[i].opcode == i &&
                heights@[i] <= MAX_TABLE_LOG &&
                (table_rows@[i] as nat) <= pow2(heights@[i] as nat) &&
                flushes_match_pairs(tbls@[i].flushes, spec_table_flush_pairs(i as nat), tbls@[i].width as nat) &&
                tbls@[i].count_cols@.len() == spec_table_count_cols(i as nat).len() &&
                (forall|k: int| 0 <= k < tbls@[i].count_cols@.len() ==> tbls@[i].count_cols@[k] as nat == spec_table_count_cols(i as nat)[k])
            ),
            tbls@[0].flushes.push.len() == 5 && tbls@[1].flushes.push.len() == 5 &&
            tbls@[2].flushes.push.len() == 3 && tbls@[3].flushes.push.len() == 5 &&
            tbls@[4].flushes.push.len() == 5 && tbls@[5].flushes.push.len() == 28,
            tbls@[0].count_cols.len() == 4 && tbls@[1].count_cols.len() == 4 &&
            tbls@[2].count_cols.len() == 2 && tbls@[3].count_cols.len() == 4 &&
            tbls@[4].count_cols.len() == 4 && tbls@[5].count_cols.len() == 27,
            push.len() == (if ti == 0 { 0usize } else if ti == 1 { 5 } else if ti == 2 { 10 } else if ti == 3 { 13 } else if ti == 4 { 18 } else if ti == 5 { 23 } else { 51 }),
            pull.len() == push.len(),
            count.len() == (if ti == 0 { 0usize } else if ti == 1 { 4 } else if ti == 2 { 8 } else if ti == 3 { 10 } else if ti == 4 { 14 } else if ti == 5 { 18 } else { 45 }),
            forall|k: int| 0 <= k < push@.len() ==> (#[trigger] push@[k]).wf(heights@) && push@[k].owner == push_block_owner(k),
            forall|k: int| 0 <= k < pull@.len() ==> (#[trigger] pull@[k]).wf(heights@) && pull@[k].owner == push_block_owner(k),
            forall|k: int| 0 <= k < count@.len() ==> (#[trigger] count@[k]).wf(heights@) && count@[k].coordinates.len() == 1 && count@[k].owner == count_block_owner(k),
            sp_push.len() == push.len() + spec_collect_bus_blocks_side(h_n, r_n, 0, ti as nat).len(),
            sp_pull.len() == pull.len() + spec_collect_bus_blocks_side(h_n, r_n, 1, ti as nat).len(),
            sp_count.len() == count.len() + spec_collect_bus_blocks_side(h_n, r_n, 2, ti as nat).len(),
            sp_push.subrange(push.len() as int, sp_push.len() as int) == spec_collect_bus_blocks_side(h_n, r_n, 0, ti as nat),
            sp_pull.subrange(pull.len() as int, sp_pull.len() as int) == spec_collect_bus_blocks_side(h_n, r_n, 1, ti as nat),
            sp_count.subrange(count.len() as int, sp_count.len() as int) == spec_collect_bus_blocks_side(h_n, r_n, 2, ti as nat),
            forall|k: int| 0 <= k < push@.len() ==> #[trigger] bus_block_equiv(push@[k], sp_push[k]),
            forall|k: int| 0 <= k < pull@.len() ==> #[trigger] bus_block_equiv(pull@[k], sp_pull[k]),
            forall|k: int| 0 <= k < count@.len() ==> #[trigger] bus_block_equiv(count@[k], sp_count[k]),
        decreases N_TABLES - ti,
    {
        let table = &tbls[ti];
        let h = heights[ti];
        let rows = table_rows[ti];
        let ghost pairs = spec_table_flush_pairs(ti as nat);
        let ghost here_push = Seq::new(pairs.len(), |i: int| SpecBusBlock {
            log_rows: h as nat,
            rows: rows as nat,
            coordinates: pairs[i].0,
            owner: ti as nat,
        });
        let ghost here_pull = Seq::new(pairs.len(), |i: int| SpecBusBlock {
            log_rows: h as nat,
            rows: rows as nat,
            coordinates: pairs[i].1,
            owner: ti as nat,
        });
        let ghost cs_spec = spec_table_count_cols(ti as nat);
        let ghost here_count = Seq::new(cs_spec.len(), |i: int| SpecBusBlock {
            log_rows: h as nat,
            rows: rows as nat,
            coordinates: seq![spec_form_col(cs_spec[i], 0)],
            owner: ti as nat,
        });
        proof {
            assert(spec_collect_bus_blocks_side(h_n, r_n, 0, ti as nat)
                =~= here_push + spec_collect_bus_blocks_side(h_n, r_n, 0, (ti + 1) as nat));
            assert(spec_collect_bus_blocks_side(h_n, r_n, 1, ti as nat)
                =~= here_pull + spec_collect_bus_blocks_side(h_n, r_n, 1, (ti + 1) as nat));
            assert(spec_collect_bus_blocks_side(h_n, r_n, 2, ti as nat)
                =~= here_count + spec_collect_bus_blocks_side(h_n, r_n, 2, (ti + 1) as nat));
            assert(table.width as nat == spec_table_width(ti as nat));
        }
        let mut fi: usize = 0;
        let ghost p_start = push.len();
        while fi < table.flushes.push.len()
            invariant
                0 <= fi <= table.flushes.push.len(),
                ti < N_TABLES,
                heights.len() == N_TABLES,
                table.flushes.pull.len() == table.flushes.push.len(),
                table.wf(),
                table.opcode == ti,
                table.width as nat == spec_table_width(ti as nat),
                h == heights@[ti as int],
                h <= MAX_TABLE_LOG,
                (rows as nat) <= pow2(h as nat),
                pairs == spec_table_flush_pairs(ti as nat),
                flushes_match_pairs(table.flushes, pairs, table.width as nat),
                p_start == (if ti == 0 { 0usize } else if ti == 1 { 5 } else if ti == 2 { 10 } else if ti == 3 { 13 } else if ti == 4 { 18 } else { 23 }),
                table.flushes.push.len() == (if ti == 0 { 5usize } else if ti == 1 { 5 } else if ti == 2 { 3 } else if ti == 3 { 5 } else if ti == 4 { 5 } else { 28 }),
                push.len() == p_start + fi,
                pull.len() == p_start + fi,
                sp_push.len() == p_start + pairs.len() + spec_collect_bus_blocks_side(h_n, r_n, 0, (ti + 1) as nat).len(),
                sp_pull.len() == p_start + pairs.len() + spec_collect_bus_blocks_side(h_n, r_n, 1, (ti + 1) as nat).len(),
                sp_push.subrange(p_start as int, sp_push.len() as int) == here_push + spec_collect_bus_blocks_side(h_n, r_n, 0, (ti + 1) as nat),
                sp_pull.subrange(p_start as int, sp_pull.len() as int) == here_pull + spec_collect_bus_blocks_side(h_n, r_n, 1, (ti + 1) as nat),
                here_push == Seq::new(pairs.len(), |i: int| SpecBusBlock { log_rows: h as nat, rows: rows as nat, coordinates: pairs[i].0, owner: ti as nat }),
                here_pull == Seq::new(pairs.len(), |i: int| SpecBusBlock { log_rows: h as nat, rows: rows as nat, coordinates: pairs[i].1, owner: ti as nat }),
                forall|k: int| 0 <= k < push@.len() ==> (#[trigger] push@[k]).wf(heights@) && push@[k].owner == push_block_owner(k),
                forall|k: int| 0 <= k < pull@.len() ==> (#[trigger] pull@[k]).wf(heights@) && pull@[k].owner == push_block_owner(k),
                forall|k: int| 0 <= k < push@.len() ==> #[trigger] bus_block_equiv(push@[k], sp_push[k]),
                forall|k: int| 0 <= k < pull@.len() ==> #[trigger] bus_block_equiv(pull@[k], sp_pull[k]),
            decreases table.flushes.push.len() - fi,
        {
            let pu_coords = clone_form_vec(table.flushes.push[fi].as_slice(), Ghost(table.width));
            let pl_coords = clone_form_vec(table.flushes.pull[fi].as_slice(), Ghost(table.width));
            proof {
                assert(form_vec_equiv(table.flushes.push@[fi as int]@, pairs[fi as int].0, table.width as nat));
                assert(form_vec_equiv(table.flushes.pull@[fi as int]@, pairs[fi as int].1, table.width as nat));
                assert forall|j: int| 0 <= j < pu_coords@.len() implies form_equiv(pu_coords@[j], pairs[fi as int].0[j], table.width as nat) by {
                    assert(form_equiv(table.flushes.push@[fi as int]@[j], pairs[fi as int].0[j], table.width as nat));
                };
                assert forall|j: int| 0 <= j < pl_coords@.len() implies form_equiv(pl_coords@[j], pairs[fi as int].1[j], table.width as nat) by {
                    assert(form_equiv(table.flushes.pull@[fi as int]@[j], pairs[fi as int].1[j], table.width as nat));
                };
                assert(sp_push.subrange(p_start as int, sp_push.len() as int)[fi as int] == here_push[fi as int]);
                assert(sp_pull.subrange(p_start as int, sp_pull.len() as int)[fi as int] == here_pull[fi as int]);
                assert(sp_push[(p_start + fi) as int] == here_push[fi as int]);
                assert(sp_pull[(p_start + fi) as int] == here_pull[fi as int]);
            }
            push.push(BusBlock {
                log_rows: h,
                rows,
                coordinates: pu_coords,
                owner: table.opcode,
            });
            pull.push(BusBlock {
                log_rows: h,
                rows,
                coordinates: pl_coords,
                owner: table.opcode,
            });
            fi = fi + 1;
        }
        let mut ci: usize = 0;
        let ghost c_start = count.len();
        while ci < table.count_cols.len()
            invariant
                0 <= ci <= table.count_cols.len(),
                ti < N_TABLES,
                heights.len() == N_TABLES,
                table.wf(),
                table.opcode == ti,
                table.width as nat == spec_table_width(ti as nat),
                h == heights@[ti as int],
                h <= MAX_TABLE_LOG,
                (rows as nat) <= pow2(h as nat),
                cs_spec == spec_table_count_cols(ti as nat),
                table.count_cols@.len() == cs_spec.len(),
                forall|k: int| 0 <= k < table.count_cols@.len() ==> table.count_cols@[k] as nat == cs_spec[k],
                c_start == (if ti == 0 { 0usize } else if ti == 1 { 4 } else if ti == 2 { 8 } else if ti == 3 { 10 } else if ti == 4 { 14 } else { 18 }),
                table.count_cols.len() == (if ti == 0 { 4usize } else if ti == 1 { 4 } else if ti == 2 { 2 } else if ti == 3 { 4 } else if ti == 4 { 4 } else { 27 }),
                count.len() == c_start + ci,
                sp_count.len() == c_start + cs_spec.len() + spec_collect_bus_blocks_side(h_n, r_n, 2, (ti + 1) as nat).len(),
                sp_count.subrange(c_start as int, sp_count.len() as int) == here_count + spec_collect_bus_blocks_side(h_n, r_n, 2, (ti + 1) as nat),
                here_count == Seq::new(cs_spec.len(), |i: int| SpecBusBlock { log_rows: h as nat, rows: rows as nat, coordinates: seq![spec_form_col(cs_spec[i], 0)], owner: ti as nat }),
                forall|k: int| 0 <= k < count@.len() ==> (#[trigger] count@[k]).wf(heights@) && count@[k].coordinates.len() == 1 && count@[k].owner == count_block_owner(k),
                forall|k: int| 0 <= k < count@.len() ==> #[trigger] bus_block_equiv(count@[k], sp_count[k]),
            decreases table.count_cols.len() - ci,
        {
            let mut coords: Vec<Form> = Vec::new();
            coords.push(col(table.count_cols[ci], 0));
            proof {
                assert(sp_count.subrange(c_start as int, sp_count.len() as int)[ci as int] == here_count[ci as int]);
                assert(sp_count[(c_start + ci) as int] == here_count[ci as int]);
                assert(form_vec_equiv(coords@, seq![spec_form_col(cs_spec[ci as int], 0)], table.width as nat));
            }
            count.push(BusBlock {
                log_rows: h,
                rows,
                coordinates: coords,
                owner: table.opcode,
            });
            ci = ci + 1;
        }
        proof {
            let rem_pu = spec_collect_bus_blocks_side(h_n, r_n, 0, (ti + 1) as nat);
            let rem_pl = spec_collect_bus_blocks_side(h_n, r_n, 1, (ti + 1) as nat);
            let rem_ct = spec_collect_bus_blocks_side(h_n, r_n, 2, (ti + 1) as nat);
            assert forall|i: int| 0 <= i < rem_pu.len() implies sp_push[push.len() + i] == rem_pu[i] by {
                assert(sp_push.subrange(p_start as int, sp_push.len() as int)[here_push.len() + i] == rem_pu[i]);
            };
            assert forall|i: int| 0 <= i < rem_pl.len() implies sp_pull[pull.len() + i] == rem_pl[i] by {
                assert(sp_pull.subrange(p_start as int, sp_pull.len() as int)[here_pull.len() + i] == rem_pl[i]);
            };
            assert forall|i: int| 0 <= i < rem_ct.len() implies sp_count[count.len() + i] == rem_ct[i] by {
                assert(sp_count.subrange(c_start as int, sp_count.len() as int)[here_count.len() + i] == rem_ct[i]);
            };
            assert(sp_push.subrange(push.len() as int, sp_push.len() as int) =~= rem_pu);
            assert(sp_pull.subrange(pull.len() as int, sp_pull.len() as int) =~= rem_pl);
            assert(sp_count.subrange(count.len() as int, sp_count.len() as int) =~= rem_ct);
        }
        ti = ti + 1;
    }
    (push, pull, count)
}

fn column_kappas(
    log_memory: usize,
    log_bytecode: usize,
    heights: &[usize],
) -> (kappas: Vec<usize>)
    requires
        MIN_LOG_MEMORY <= log_memory <= MAX_LOG_MEMORY,
        log_bytecode <= MAX_LOG_BYTECODE,
        heights.len() == N_TABLES,
        forall|i: int| 0 <= i < N_TABLES ==> TABLE_LOG_FLOORS[i] <= #[trigger] heights@[i] <= MAX_TABLE_LOG,
    ensures
        kappas.len() == TOTAL_COLUMNS,
        kappas@[MEMORY_0 as int] == log_memory,
        kappas@[MEMORY_1 as int] == log_memory,
        kappas@[MEMORY_FINAL_COUNTERS as int] == log_memory,
        kappas@[BYTECODE_FINAL_COUNTERS as int] == log_bytecode,
        kappas@[QKECCAK as int] == heights@[OP_KECCAK as int] + 6,
        forall|c: int| 0 <= c < TOTAL_COLUMNS ==> kappas@[c] <= 36,
        forall|c: int| NUM_GLOBAL_COLUMNS <= c < TOTAL_COLUMNS ==> kappas@[c] == heights@[col_table_owner(c)],
        Seq::new(kappas.len() as nat, |i: int| kappas@[i] as nat) ==
            spec_column_kappas(log_memory as nat, log_bytecode as nat, Seq::new(N_TABLES as nat, |i: int| heights@[i] as nat)),
{
    let keccak = KeccakShape { log_steps: heights[OP_KECCAK], depth: KECCAK_DEPTH };
    let sb = keccak.slot_bits();
    proof {
        // `ROUNDS / KECCAK_DEPTH = 2`, `25 * 2 = 50 in (32, 64]` so `slot_bits == 6`!
        assert(keccak.segments_spec() == 2);
        assert(log2_ceil_keccak_slots(keccak) == 6);
    }
    let mut kappas: Vec<usize> = Vec::new();
    kappas.push(log_memory);
    kappas.push(log_memory);
    kappas.push(log_memory);
    kappas.push(log_bytecode);
    kappas.push(keccak.log_steps + sb);
    let mut ti: usize = 0;
    while ti < N_TABLES
        invariant
            0 <= ti <= N_TABLES,
            heights.len() == N_TABLES,
            forall|i: int| 0 <= i < N_TABLES ==> TABLE_LOG_FLOORS[i] <= #[trigger] heights@[i] <= MAX_TABLE_LOG,
            kappas.len() == (if ti < N_TABLES { GLOBAL_COLUMN_BASES[ti as int] } else { TOTAL_COLUMNS }),
            kappas@[MEMORY_0 as int] == log_memory,
            kappas@[MEMORY_1 as int] == log_memory,
            kappas@[MEMORY_FINAL_COUNTERS as int] == log_memory,
            kappas@[BYTECODE_FINAL_COUNTERS as int] == log_bytecode,
            kappas@[QKECCAK as int] == heights@[OP_KECCAK as int] + 6,
            forall|c: int| 0 <= c < kappas@.len() ==> kappas@[c] <= 36,
            forall|c: int| NUM_GLOBAL_COLUMNS <= c < kappas@.len() ==> kappas@[c] == heights@[col_table_owner(c)],
        decreases N_TABLES - ti,
    {
        let w = TABLE_WIDTHS[ti];
        let h = heights[ti];
        let base = GLOBAL_COLUMN_BASES[ti];
        let mut loc: usize = 0;
        while loc < w
            invariant
                0 <= loc <= w == TABLE_WIDTHS[ti as int],
                ti < N_TABLES,
                heights.len() == N_TABLES,
                base == GLOBAL_COLUMN_BASES[ti as int],
                h == heights@[ti as int] <= MAX_TABLE_LOG,
                kappas.len() == base + loc,
                kappas@[MEMORY_0 as int] == log_memory,
                kappas@[MEMORY_1 as int] == log_memory,
                kappas@[MEMORY_FINAL_COUNTERS as int] == log_memory,
                kappas@[BYTECODE_FINAL_COUNTERS as int] == log_bytecode,
                kappas@[QKECCAK as int] == heights@[OP_KECCAK as int] + 6,
                forall|c: int| 0 <= c < kappas@.len() ==> kappas@[c] <= 36,
                forall|c: int| NUM_GLOBAL_COLUMNS <= c < kappas@.len() ==> kappas@[c] == heights@[col_table_owner(c)],
            decreases w - loc,
        {
            proof {
                assert(col_table_owner((base + loc) as int) == ti as int);
            }
            kappas.push(h);
            loc = loc + 1;
        }
        ti = ti + 1;
    }
    proof {
        let h_n = Seq::new(N_TABLES as nat, |i: int| heights@[i] as nat);
        let sk = spec_column_kappas(log_memory as nat, log_bytecode as nat, h_n);
        assert(sk.len() == TOTAL_COLUMNS);
        assert forall|c: int| 0 <= c < TOTAL_COLUMNS implies (kappas@[c] as nat) == sk[c] by {
            if c < 5 {}
            else if c < 18 { assert(col_table_owner(c) == 0); }
            else if c < 31 { assert(col_table_owner(c) == 1); }
            else if c < 38 { assert(col_table_owner(c) == 2); }
            else if c < 52 { assert(col_table_owner(c) == 3); }
            else if c < 66 { assert(col_table_owner(c) == 4); }
            else { assert(col_table_owner(c) == 5); }
        };
        assert(Seq::new(kappas.len() as nat, |i: int| kappas@[i] as nat) =~= sk);
    }
    kappas
}

/// The level-0 lanes a commitment to the first `placed` words of a `2^stack_log`-word stack encodes.
pub fn committed_lanes(placed: u64, stack_log: usize) -> (out: usize)
    requires
        MIN_STACKED_LOG <= stack_log < 60,
        (placed as nat) <= pow2(stack_log as nat),
    ensures
        out <= 64,
        out as nat == spec_committed_lanes(placed as nat, stack_log as nat),
{
    let shift = stack_log - INITIAL_FOLDING_FACTOR;
    let lane_size: u64 = 1u64 << (shift as u64);
    proof {
        lemma_pow2_u64_shift(shift as nat);
        lemma_pow2_u64_shift(stack_log as nat);
        lemma_pow2_add_ml(shift as nat, INITIAL_FOLDING_FACTOR as nat);
        lemma_pow2_u64_shift(INITIAL_FOLDING_FACTOR as nat);
        assert((1u64 << 6u64) == 64u64) by (bit_vector);
        assert(lane_size >= 1) by { lemma_pow2_pos(shift as nat); };
        assert((placed as nat) <= 64nat * (lane_size as nat)) by (nonlinear_arith)
            requires
                (placed as nat) <= pow2(stack_log as nat),
                pow2(stack_log as nat) == (lane_size as nat) * 64nat;
    }
    if placed == 0 {
        proof {
            assert((((lane_size as int) - 1) / (lane_size as int)) == 0) by (nonlinear_arith)
                requires lane_size >= 1;
        }
        0
    } else {
        let q = (placed - 1) / lane_size + 1;
        proof {
            assert((q as int) <= 64 && (q as int) == ((placed as int) + (lane_size as int) - 1) / (lane_size as int)) by (nonlinear_arith)
                requires placed >= 1, lane_size >= 1, (placed as int) <= 64 * (lane_size as int), (q as int) == ((placed as int) - 1) / (lane_size as int) + 1;
        }
        q as usize
    }
}

fn collect_stacked_blocks(kappas: &[usize]) -> (out: (Vec<usize>, Vec<usize>))
    requires
        kappas.len() == TOTAL_COLUMNS,
        forall|c: int| 0 <= c < TOTAL_COLUMNS ==> kappas@[c] <= 36,
    ensures
        out.0.len() == out.1.len(),
        out.0.len() <= TOTAL_COLUMNS,
        out.0.len() >= NUM_GLOBAL_COLUMNS,
        out.0@[0] == 0 && out.0@[1] == 1 && out.0@[2] == 2 && out.0@[3] == 3 && out.0@[4] == 4,
        out.0.len() == spec_stacked_block_cols(TOTAL_COLUMNS as nat, 0).len(),
        forall|i: int| 0 <= i < out.0@.len() ==> (
            (#[trigger] out.0@[i]) < TOTAL_COLUMNS &&
            out.0@[i] as nat == spec_stacked_block_cols(TOTAL_COLUMNS as nat, 0)[i] &&
            out.1@[i] == kappas@[out.0@[i] as int] &&
            out.1@[i] <= 36
        ),
        forall|i: int| 0 <= i < out.1@.len() ==> out.1@[i] <= 36,
        forall|p: int, q: int| 0 <= p < q < out.0@.len() ==> out.0@[p] < out.0@[q],
        forall|col: int| 0 <= col < TOTAL_COLUMNS ==> (
            (#[trigger] spec_qkeccak_slot(col as nat) is None && !spec_is_keccak_output_col(col as nat)) <==>
            exists|i: int| 0 <= i < out.0@.len() && out.0@[i] == col
        ),
{
    let base = GLOBAL_COLUMN_BASES[OP_KECCAK];
    let ghost all_cols = spec_stacked_block_cols(TOTAL_COLUMNS as nat, 0);
    let mut blocks: Vec<usize> = Vec::new();
    let mut block_kappas: Vec<usize> = Vec::new();
    let mut c: usize = 0;
    while c < TOTAL_COLUMNS
        invariant
            0 <= c <= TOTAL_COLUMNS,
            kappas.len() == TOTAL_COLUMNS,
            forall|k: int| 0 <= k < TOTAL_COLUMNS ==> kappas@[k] <= 36,
            base == GLOBAL_COLUMN_BASES[OP_KECCAK as int],
            all_cols == spec_stacked_block_cols(TOTAL_COLUMNS as nat, 0),
            blocks.len() == block_kappas.len(),
            blocks.len() <= c,
            all_cols.len() == blocks.len() + spec_stacked_block_cols(TOTAL_COLUMNS as nat, c as nat).len(),
            all_cols.subrange(blocks.len() as int, all_cols.len() as int) == spec_stacked_block_cols(TOTAL_COLUMNS as nat, c as nat),
            forall|i: int| 0 <= i < blocks@.len() ==> (
                (#[trigger] blocks@[i]) < c &&
                blocks@[i] as nat == all_cols[i] &&
                block_kappas@[i] == kappas@[blocks@[i] as int]
            ),
            forall|col: int| 0 <= col < c ==> (
                (#[trigger] spec_qkeccak_slot(col as nat) is None && !spec_is_keccak_output_col(col as nat)) <==>
                exists|i: int| 0 <= i < blocks@.len() && blocks@[i] == col
            ),
            forall|i: int| 0 <= i < block_kappas@.len() ==> block_kappas@[i] <= 36,
            forall|p: int, q: int| 0 <= p < q < blocks@.len() ==> blocks@[p] < blocks@[q],
            c <= NUM_GLOBAL_COLUMNS ==> blocks.len() == c,
            c >= NUM_GLOBAL_COLUMNS ==> blocks.len() >= NUM_GLOBAL_COLUMNS,
            forall|i: int| 0 <= i < (if c < NUM_GLOBAL_COLUMNS { c as int } else { NUM_GLOBAL_COLUMNS as int }) ==>
                blocks@[i] == i as usize,
        decreases TOTAL_COLUMNS - c,
    {
        let is_output = c >= base + KECCAK_OUT && c < base + KECCAK_OUT + STATE_LANES;
        let ghost old_blocks = blocks@;
        let ghost old_bk = block_kappas@;
        let slot_opt = qkeccak_slot(c);
        proof {
            assert(is_output == spec_is_keccak_output_col(c as nat));
            assert(slot_opt.is_none() <==> spec_qkeccak_slot(c as nat) is None);
            assert(spec_stacked_block_cols(TOTAL_COLUMNS as nat, c as nat) == (
                if spec_qkeccak_slot(c as nat) is None && !spec_is_keccak_output_col(c as nat) {
                    seq![c as nat] + spec_stacked_block_cols(TOTAL_COLUMNS as nat, (c + 1) as nat)
                } else {
                    spec_stacked_block_cols(TOTAL_COLUMNS as nat, (c + 1) as nat)
                }
            ));
        }
        if slot_opt.is_none() && !is_output {
            blocks.push(c);
            block_kappas.push(kappas[c]);
            proof {
                let tail_next = spec_stacked_block_cols(TOTAL_COLUMNS as nat, (c + 1) as nat);
                assert(all_cols.subrange(old_blocks.len() as int, all_cols.len() as int)[0] == c as nat);
                assert(all_cols[old_blocks.len() as int] == c as nat);
                assert forall|i: int| 0 <= i < tail_next.len() implies all_cols[blocks.len() + i] == tail_next[i] by {
                    assert(all_cols.subrange(old_blocks.len() as int, all_cols.len() as int)[1 + i] == tail_next[i]);
                };
                assert(all_cols.subrange(blocks.len() as int, all_cols.len() as int) =~= tail_next);
                assert forall|i: int| 0 <= i < blocks@.len() implies (
                    blocks@[i] < c + 1 &&
                    blocks@[i] as nat == all_cols[i] &&
                    block_kappas@[i] == kappas@[blocks@[i] as int] &&
                    block_kappas@[i] <= 36
                ) by {
                    if i < old_blocks.len() as int {
                        assert(blocks@[i] == old_blocks[i] && block_kappas@[i] == old_bk[i]);
                    } else {
                        assert(blocks@[i] == c && block_kappas@[i] == kappas@[c as int]);
                    }
                };
                assert forall|p: int, q: int| 0 <= p < q < blocks@.len() implies blocks@[p] < blocks@[q] by {
                    if q < old_blocks.len() as int {
                        assert(blocks@[p] == old_blocks[p] && blocks@[q] == old_blocks[q]);
                    } else {
                        assert(p < old_blocks.len() as int && blocks@[p] == old_blocks[p] && old_blocks[p] < c && blocks@[q] == c);
                    }
                };
                assert forall|col: int| 0 <= col < c + 1 implies (
                    (#[trigger] spec_qkeccak_slot(col as nat) is None && !spec_is_keccak_output_col(col as nat)) <==>
                    exists|i: int| 0 <= i < blocks@.len() && blocks@[i] == col
                ) by {
                    if col == c {
                        assert(blocks@[old_blocks.len() as int] == c);
                    } else {
                        if exists|i: int| 0 <= i < old_blocks.len() && old_blocks[i] == col {
                            let i = choose|i: int| 0 <= i < old_blocks.len() && old_blocks[i] == col;
                            assert(blocks@[i] == col);
                        }
                        if exists|i: int| 0 <= i < blocks@.len() && blocks@[i] == col {
                            let i = choose|i: int| 0 <= i < blocks@.len() && blocks@[i] == col;
                            assert(i < old_blocks.len() && old_blocks[i] == col);
                        }
                    }
                };
            }
        } else {
            proof {
                assert(all_cols.subrange(blocks.len() as int, all_cols.len() as int) =~= spec_stacked_block_cols(TOTAL_COLUMNS as nat, (c + 1) as nat));
                assert forall|col: int| 0 <= col < c + 1 implies (
                    (#[trigger] spec_qkeccak_slot(col as nat) is None && !spec_is_keccak_output_col(col as nat)) <==>
                    exists|i: int| 0 <= i < blocks@.len() && blocks@[i] == col
                ) by {
                    if col == c {
                        assert(!(spec_qkeccak_slot(c as nat) is None && !spec_is_keccak_output_col(c as nat)));
                    }
                };
            }
        }
        c = c + 1;
    }
    (blocks, block_kappas)
}

fn scatter_block_offsets(
    blocks: &[usize],
    block_kappas: &[usize],
    block_offsets: &[u64],
    kappas: &[usize],
    total_log: usize,
    stack_log: usize,
) -> (offsets: Vec<Option<u64>>)
    requires
        kappas.len() == TOTAL_COLUMNS,
        blocks.len() == block_kappas.len(),
        blocks.len() == block_offsets.len(),
        blocks.len() >= NUM_GLOBAL_COLUMNS,
        stack_log >= total_log,
        blocks@[0] == 0 && blocks@[1] == 1 && blocks@[2] == 2 && blocks@[3] == 3 && blocks@[4] == 4,
        forall|i: int| 0 <= i < blocks@.len() ==> (
            (#[trigger] blocks@[i]) < TOTAL_COLUMNS &&
            block_kappas@[i] == kappas@[blocks@[i] as int] &&
            block_kappas@[i] <= total_log &&
            (block_offsets@[i] as nat) <= pow2(total_log as nat)
        ),
        forall|p: int, q: int| 0 <= p < q < blocks@.len() ==> blocks@[p] < blocks@[q],
    ensures
        offsets.len() == TOTAL_COLUMNS,
        offsets@[MEMORY_0 as int] is Some,
        offsets@[MEMORY_1 as int] is Some,
        offsets@[MEMORY_FINAL_COUNTERS as int] is Some,
        offsets@[BYTECODE_FINAL_COUNTERS as int] is Some,
        offsets@[QKECCAK as int] is Some,
        forall|i: int| 0 <= i < blocks@.len() ==> offsets@[blocks@[i] as int] == Some(block_offsets@[i]),
        forall|col_i: int| 0 <= col_i < TOTAL_COLUMNS ==> (
            offsets@[col_i] is Some ==> (
                kappas@[col_i] <= stack_log &&
                exists|i: int| 0 <= i < blocks@.len() && blocks@[i] == col_i
            )
        ),
{
    let mut offsets: Vec<Option<u64>> = Vec::new();
    let mut zi: usize = 0;
    while zi < TOTAL_COLUMNS
        invariant
            0 <= zi <= TOTAL_COLUMNS,
            offsets.len() == zi,
            forall|k: int| 0 <= k < zi ==> offsets@[k] is None,
        decreases TOTAL_COLUMNS - zi,
    {
        offsets.push(None);
        zi = zi + 1;
    }
    let mut bi: usize = 0;
    while bi < blocks.len()
        invariant
            0 <= bi <= blocks.len() == block_offsets.len(),
            kappas.len() == TOTAL_COLUMNS,
            block_kappas.len() == blocks.len(),
            offsets.len() == TOTAL_COLUMNS,
            stack_log >= total_log,
            blocks.len() >= NUM_GLOBAL_COLUMNS,
            blocks@[0] == 0 && blocks@[1] == 1 && blocks@[2] == 2 && blocks@[3] == 3 && blocks@[4] == 4,
            forall|i: int| 0 <= i < blocks@.len() ==> (
                (#[trigger] blocks@[i]) < TOTAL_COLUMNS &&
                block_kappas@[i] == kappas@[blocks@[i] as int] &&
                block_kappas@[i] <= total_log &&
                (block_offsets@[i] as nat) <= pow2(total_log as nat)
            ),
            forall|p: int, q: int| 0 <= p < q < blocks@.len() ==> blocks@[p] < blocks@[q],
            forall|i: int| 0 <= i < bi ==> offsets@[blocks@[i] as int] == Some(block_offsets@[i]),
            forall|col_i: int| 0 <= col_i < TOTAL_COLUMNS ==> (
                offsets@[col_i] is Some ==> (
                    kappas@[col_i] <= stack_log &&
                    exists|i: int| 0 <= i < bi && blocks@[i] == col_i
                )
            ),
        decreases blocks.len() - bi,
    {
        let col_idx = blocks[bi];
        proof {
            assert(col_idx < TOTAL_COLUMNS);
            assert(block_kappas@[bi as int] == kappas@[col_idx as int] && block_kappas@[bi as int] <= total_log);
            assert forall|i: int| 0 <= i < bi implies blocks@[i] != col_idx by {
                assert(blocks@[i] < blocks@[bi as int]);
            };
        }
        offsets.set(col_idx, Some(block_offsets[bi]));
        proof {
            assert forall|col_i: int| 0 <= col_i < TOTAL_COLUMNS && offsets@[col_i] is Some implies (
                kappas@[col_i] <= stack_log &&
                exists|i: int| 0 <= i < bi + 1 && blocks@[i] == col_i
            ) by {
                if col_i == col_idx as int {
                    assert(blocks@[bi as int] == col_i);
                }
            };
        }
        bi = bi + 1;
    }
    offsets
}

/// Computes offsets for every stacked column (indexed by global column `0..TOTAL_COLUMNS`),
/// plus `stack_log` and `stack_lanes`.
#[verifier::rlimit(20)]
fn stack_columns(kappas: &[usize]) -> (out: (Vec<Option<u64>>, usize, usize))
    requires
        kappas.len() == TOTAL_COLUMNS,
        forall|c: int| 0 <= c < TOTAL_COLUMNS ==> kappas@[c] <= 36,
    ensures
        out.0.len() == TOTAL_COLUMNS,
        MIN_STACKED_LOG <= out.1 < 60,
        out.2 <= 64,
        out.0@[MEMORY_0 as int] is Some,
        out.0@[MEMORY_1 as int] is Some,
        out.0@[MEMORY_FINAL_COUNTERS as int] is Some,
        out.0@[BYTECODE_FINAL_COUNTERS as int] is Some,
        out.0@[QKECCAK as int] is Some,
        forall|c: int| 0 <= c < TOTAL_COLUMNS ==> (out.0@[c] is Some ==> kappas@[c] <= out.1),
        ({
            let kappas_n = Seq::new(TOTAL_COLUMNS as nat, |i: int| kappas@[i] as nat);
            let block_cols = spec_stacked_block_cols(TOTAL_COLUMNS as nat, 0);
            let block_kappas = Seq::new(block_cols.len(), |i: int| kappas_n[block_cols[i] as int]);
            let (block_offsets, total_log, placed) = spec_stack_offsets(block_kappas);
            let exp_stack_log = if (MIN_STACKED_LOG as nat) >= total_log { (MIN_STACKED_LOG as nat) } else { total_log };
            let exp_lanes = spec_committed_lanes(placed, exp_stack_log);
            out.1 as nat == exp_stack_log &&
            out.2 as nat == exp_lanes &&
            (forall|c: int| 0 <= c < TOTAL_COLUMNS ==> (
                if spec_qkeccak_slot(c as nat) is None && !spec_is_keccak_output_col(c as nat) {
                    let p = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (c as nat);
                    out.0@[c] is Some &&
                    (out.0@[c].unwrap() as nat) == block_offsets[p] &&
                    (out.0@[c].unwrap() as nat) <= pow2(exp_stack_log) &&
                    placed <= pow2(exp_stack_log)
                } else {
                    out.0@[c] is None
                }
            ))
        }),
{
    let ghost all_cols = spec_stacked_block_cols(TOTAL_COLUMNS as nat, 0);
    let (blocks, block_kappas) = collect_stacked_blocks(kappas);

    let (block_offsets, total_log, placed) = stack_offsets_with_total(block_kappas.as_slice());
    let stack_log = if MIN_STACKED_LOG >= total_log { MIN_STACKED_LOG } else { total_log };
    let ghost kappas_n = Seq::new(TOTAL_COLUMNS as nat, |i: int| kappas@[i] as nat);
    let ghost bk_n = Seq::new(all_cols.len(), |i: int| kappas_n[all_cols[i] as int]);
    proof {
        assert(all_cols.len() == blocks.len());
        assert forall|i: int| 0 <= i < blocks@.len() implies (block_kappas@[i] as nat) == bk_n[i] by {
            assert(blocks@[i] < TOTAL_COLUMNS);
        };
        assert(Seq::new(block_kappas.len() as nat, |i: int| block_kappas@[i] as nat) =~= bk_n);
        let order = choose|ord: Seq<usize>| crate::multilinear::is_canonical_stack_offsets(block_kappas@, block_offsets@, placed, ord);
        lemma_spec_stack_offsets_eq(block_kappas@, block_offsets@, total_log, placed, order);
        lemma_pow2_mono(total_log as nat, stack_log as nat);
        assert forall|i: int| 0 <= i < blocks@.len() implies (
            blocks@[i] < TOTAL_COLUMNS &&
            block_kappas@[i] == kappas@[blocks@[i] as int] &&
            block_kappas@[i] <= total_log &&
            (block_offsets@[i] as nat) <= pow2(total_log as nat)
        ) by {
            assert(block_kappas@[i] <= total_log);
        };
    }
    let lanes = committed_lanes(placed, stack_log);
    let offsets = scatter_block_offsets(
        blocks.as_slice(),
        block_kappas.as_slice(),
        block_offsets.as_slice(),
        kappas,
        total_log,
        stack_log,
    );
    proof {
        let (spec_offs, spec_tl, spec_pl) = spec_stack_offsets(bk_n);
        assert forall|col_i: int| 0 <= col_i < TOTAL_COLUMNS implies (
            if spec_qkeccak_slot(col_i as nat) is None && !spec_is_keccak_output_col(col_i as nat) {
                let p = choose|p: int| 0 <= p < all_cols.len() && all_cols[p] == (col_i as nat);
                offsets@[col_i] is Some &&
                (offsets@[col_i].unwrap() as nat) == spec_offs[p] &&
                (offsets@[col_i].unwrap() as nat) <= pow2(stack_log as nat) &&
                spec_pl <= pow2(stack_log as nat)
            } else {
                offsets@[col_i] is None
            }
        ) by {
            if spec_qkeccak_slot(col_i as nat) is None && !spec_is_keccak_output_col(col_i as nat) {
                let i = choose|i: int| 0 <= i < blocks@.len() && blocks@[i] == col_i;
                assert(all_cols[i] == col_i as nat);
                let p = choose|p: int| 0 <= p < all_cols.len() && all_cols[p] == (col_i as nat);
                assert(p == i) by {
                    if p < i { assert(blocks@[p] < blocks@[i]); }
                    if p > i { assert(blocks@[i] < blocks@[p]); }
                };
                assert(offsets@[col_i] == Some(block_offsets@[i]));
                assert(spec_offs[p] == block_offsets@[i] as nat);
            } else {
                if offsets@[col_i] is Some {
                    let i = choose|i: int| 0 <= i < blocks@.len() && blocks@[i] == col_i;
                    assert(false);
                }
            }
        };
    }
    (offsets, stack_log, lanes)
}

/// The stack of the smallest execution of a bytecode of `2^log_bytecode` instructions.
pub fn min_execution_stacked_log(log_bytecode: usize) -> (out: usize)
    requires
        log_bytecode <= MAX_LOG_BYTECODE,
    ensures
        MIN_STACKED_LOG <= out < 60,
{
    let mut floors: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < N_TABLES
        invariant
            0 <= i <= N_TABLES,
            floors.len() == i,
            forall|k: int| 0 <= k < i ==> floors@[k] == TABLE_LOG_FLOORS[k],
        decreases N_TABLES - i,
    {
        floors.push(TABLE_LOG_FLOORS[i]);
        i = i + 1;
    }
    let kappas = column_kappas(MIN_LOG_MEMORY, log_bytecode, floors.as_slice());
    let (_, stack_log, _) = stack_columns(kappas.as_slice());
    stack_log
}

fn build_placements(
    log_memory: usize,
    log_bytecode: usize,
    heights: &[usize],
    kappas: &[usize],
    offsets: &[Option<u64>],
    stack_log: usize,
    qkeccak_offset: u64,
    keccak: KeccakShape,
) -> (placements: Vec<Option<Placement>>)
    requires
        heights.len() == N_TABLES,
        forall|k: int| 0 <= k < N_TABLES ==> TABLE_LOG_FLOORS[k] <= #[trigger] heights@[k] <= MAX_TABLE_LOG,
        kappas.len() == TOTAL_COLUMNS,
        offsets.len() == TOTAL_COLUMNS,
        offsets@[MEMORY_0 as int] is Some,
        offsets@[MEMORY_1 as int] is Some,
        offsets@[MEMORY_FINAL_COUNTERS as int] is Some,
        offsets@[BYTECODE_FINAL_COUNTERS as int] is Some,
        offsets@[QKECCAK as int] is Some,
        MIN_STACKED_LOG <= stack_log < 60,
        qkeccak_offset == offsets@[QKECCAK as int].unwrap(),
        (qkeccak_offset as nat) <= pow2(stack_log as nat),
        kappas@[MEMORY_0 as int] == log_memory,
        kappas@[MEMORY_1 as int] == log_memory,
        kappas@[MEMORY_FINAL_COUNTERS as int] == log_memory,
        kappas@[BYTECODE_FINAL_COUNTERS as int] == log_bytecode,
        kappas@[QKECCAK as int] == heights@[OP_KECCAK as int] + 6,
        keccak.log_steps == heights@[OP_KECCAK as int],
        keccak.depth == KECCAK_DEPTH,
        log2_ceil_keccak_slots(keccak) == 6,
        forall|k: int| 0 <= k < TOTAL_COLUMNS ==> (offsets@[k] is Some ==> kappas@[k] <= stack_log),
        forall|k: int| NUM_GLOBAL_COLUMNS <= k < TOTAL_COLUMNS ==> kappas@[k] == heights@[col_table_owner(k)],
        ({
            let kappas_n = Seq::new(TOTAL_COLUMNS as nat, |i: int| kappas@[i] as nat);
            let block_cols = spec_stacked_block_cols(TOTAL_COLUMNS as nat, 0);
            let block_kappas_n = Seq::new(block_cols.len(), |i: int| kappas_n[block_cols[i] as int]);
            let (block_offsets_n, _, _) = spec_stack_offsets(block_kappas_n);
            forall|col_i: int| 0 <= col_i < TOTAL_COLUMNS ==> (
                if spec_qkeccak_slot(col_i as nat) is None && !spec_is_keccak_output_col(col_i as nat) {
                    let p = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (col_i as nat);
                    offsets@[col_i] is Some && (offsets@[col_i].unwrap() as nat) == block_offsets_n[p]
                } else {
                    offsets@[col_i] is None
                }
            )
        }),
    ensures
        placements.len() == TOTAL_COLUMNS,
        placements@[MEMORY_0 as int] is Some && placements@[MEMORY_0 as int].unwrap().variables == log_memory,
        placements@[MEMORY_1 as int] is Some && placements@[MEMORY_1 as int].unwrap().variables == log_memory,
        placements@[MEMORY_FINAL_COUNTERS as int] is Some && placements@[MEMORY_FINAL_COUNTERS as int].unwrap().variables == log_memory,
        placements@[BYTECODE_FINAL_COUNTERS as int] is Some && placements@[BYTECODE_FINAL_COUNTERS as int].unwrap().variables == log_bytecode,
        placements@[QKECCAK as int] is Some && placements@[QKECCAK as int].unwrap().variables == keccak.log_steps + log2_ceil_keccak_slots(keccak),
        forall|k: int| 0 <= k < TOTAL_COLUMNS ==> (
            (#[trigger] placements@[k]) is Some ==> (
                placements@[k].unwrap().variables <= stack_log &&
                (k >= NUM_GLOBAL_COLUMNS ==> placements@[k].unwrap().variables == heights@[col_table_owner(k)])
            )
        ),
        ({
            let kappas_n = Seq::new(TOTAL_COLUMNS as nat, |i: int| kappas@[i] as nat);
            let block_cols = spec_stacked_block_cols(TOTAL_COLUMNS as nat, 0);
            let block_kappas_n = Seq::new(block_cols.len(), |i: int| kappas_n[block_cols[i] as int]);
            let (block_offsets_n, _, _) = spec_stack_offsets(block_kappas_n);
            let q_pos = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (QKECCAK as nat);
            let q_off_n = block_offsets_n[q_pos];
            let sps = Seq::new(TOTAL_COLUMNS as nat, |col: int| {
                let kappa = kappas_n[col];
                match spec_qkeccak_slot(col as nat) {
                    Some(slot) => Some(SpecPlacement { variables: kappa, index: q_off_n + slot * pow2(kappa) }),
                    None => if spec_is_keccak_output_col(col as nat) {
                        None
                    } else {
                        let p = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (col as nat);
                        Some(SpecPlacement { variables: kappa, index: block_offsets_n[p] })
                    },
                }
            });
            placements_match_spec(placements@, sps)
        }),
{
    let ghost kappas_n = Seq::new(TOTAL_COLUMNS as nat, |i: int| kappas@[i] as nat);
    let ghost block_cols = spec_stacked_block_cols(TOTAL_COLUMNS as nat, 0);
    let ghost block_kappas_n = Seq::new(block_cols.len(), |i: int| kappas_n[block_cols[i] as int]);
    let ghost (block_offsets_n, _tl, _pl) = spec_stack_offsets(block_kappas_n);
    let ghost q_pos = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (QKECCAK as nat);
    let ghost q_off_n = block_offsets_n[q_pos];
    proof {
        assert(qkeccak_offset as nat == q_off_n);
        lemma_pow2_mono(stack_log as nat, 59);
        lemma_pow2_u64_shift(59);
        assert((1u64 << 59u64) == 576_460_752_303_423_488u64) by (bit_vector);
    }

    let mut placements: Vec<Option<Placement>> = Vec::new();
    let mut c: usize = 0;
    while c < TOTAL_COLUMNS
        invariant
            0 <= c <= TOTAL_COLUMNS,
            heights.len() == N_TABLES,
            forall|k: int| 0 <= k < N_TABLES ==> TABLE_LOG_FLOORS[k] <= #[trigger] heights@[k] <= MAX_TABLE_LOG,
            kappas.len() == TOTAL_COLUMNS,
            offsets.len() == TOTAL_COLUMNS,
            offsets@[MEMORY_0 as int] is Some,
            offsets@[MEMORY_1 as int] is Some,
            offsets@[MEMORY_FINAL_COUNTERS as int] is Some,
            offsets@[BYTECODE_FINAL_COUNTERS as int] is Some,
            offsets@[QKECCAK as int] is Some,
            qkeccak_offset as nat == q_off_n,
            qkeccak_offset <= 576_460_752_303_423_488u64,
            kappas_n == Seq::new(TOTAL_COLUMNS as nat, |i: int| kappas@[i] as nat),
            block_cols == spec_stacked_block_cols(TOTAL_COLUMNS as nat, 0),
            block_kappas_n == Seq::new(block_cols.len(), |i: int| kappas_n[block_cols[i] as int]),
            (block_offsets_n, _tl, _pl) == spec_stack_offsets(block_kappas_n),
            forall|col_i: int| 0 <= col_i < TOTAL_COLUMNS ==> (
                if spec_qkeccak_slot(col_i as nat) is None && !spec_is_keccak_output_col(col_i as nat) {
                    let p = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (col_i as nat);
                    offsets@[col_i] is Some && (offsets@[col_i].unwrap() as nat) == block_offsets_n[p]
                } else {
                    offsets@[col_i] is None
                }
            ),
            kappas@[MEMORY_0 as int] == log_memory,
            kappas@[MEMORY_1 as int] == log_memory,
            kappas@[MEMORY_FINAL_COUNTERS as int] == log_memory,
            kappas@[BYTECODE_FINAL_COUNTERS as int] == log_bytecode,
            kappas@[QKECCAK as int] == heights@[OP_KECCAK as int] + 6,
            keccak.log_steps == heights@[OP_KECCAK as int],
            keccak.depth == KECCAK_DEPTH,
            log2_ceil_keccak_slots(keccak) == 6,
            forall|k: int| 0 <= k < TOTAL_COLUMNS ==> (offsets@[k] is Some ==> kappas@[k] <= stack_log),
            forall|k: int| NUM_GLOBAL_COLUMNS <= k < TOTAL_COLUMNS ==> kappas@[k] == heights@[col_table_owner(k)],
            placements.len() == c,
            forall|k: int| 0 <= k < c ==> (
                ((#[trigger] placements@[k]) is Some ==> placements@[k].unwrap().variables == kappas@[k] && placements@[k].unwrap().variables <= stack_log) &&
                (k < NUM_GLOBAL_COLUMNS ==> placements@[k] is Some) &&
                match spec_qkeccak_slot(k as nat) {
                    Some(slot) => placements@[k] is Some && placement_spec_view(placements@[k].unwrap()) == (SpecPlacement {
                        variables: kappas_n[k],
                        index: q_off_n + slot * pow2(kappas_n[k]),
                    }),
                    None => if spec_is_keccak_output_col(k as nat) {
                        placements@[k] is None
                    } else {
                        let p = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (k as nat);
                        placements@[k] is Some && placement_spec_view(placements@[k].unwrap()) == (SpecPlacement {
                            variables: kappas_n[k],
                            index: block_offsets_n[p],
                        })
                    },
                }
            ),
        decreases TOTAL_COLUMNS - c,
    {
        let kappa = kappas[c];
        let p = match qkeccak_slot(c) {
            Some(slot) => {
                proof {
                    assert(c >= GLOBAL_COLUMN_BASES[OP_KECCAK as int]);
                    assert(col_table_owner(c as int) == OP_KECCAK as int);
                    assert(kappa == heights@[OP_KECCAK as int]);
                    assert(kappa <= 30);
                    assert(kappas@[QKECCAK as int] <= stack_log);
                    lemma_pow2_u64_shift(kappa as nat);
                    lemma_pow2_mono(kappa as nat, 30);
                    assert((1u64 << 30u64) == 1_073_741_824u64) by (bit_vector);
                    let su = slot as u64;
                    let ku = kappa as u64;
                    let p2: u64 = 1u64 << ku;
                    let shifted: u64 = su << ku;
                    assert(shifted == mul(su, p2) && shifted <= 64u64 * 1_073_741_824u64 && p2 <= 1_073_741_824u64) by (bit_vector)
                        requires su < 64u64, ku <= 30u64, p2 == (1u64 << ku), shifted == (su << ku);
                    assert((su as nat) * (p2 as nat) < 0x1_0000_0000_0000_0000nat) by (nonlinear_arith)
                        requires su < 64u64, p2 <= 1_073_741_824u64;
                    assert((shifted as nat) == (slot as nat) * pow2(kappa as nat)) by (nonlinear_arith)
                        requires shifted == mul(su, p2), (su as nat) * (p2 as nat) < 0x1_0000_0000_0000_0000nat, (p2 as nat) == pow2(kappa as nat), su == slot as u64;
                    assert(qkeccak_offset.wrapping_add(shifted) as nat == (qkeccak_offset as nat) + (shifted as nat)) by (nonlinear_arith)
                        requires qkeccak_offset <= 576_460_752_303_423_488u64, shifted <= 64u64 * 1_073_741_824u64;
                }
                let index = qkeccak_offset.wrapping_add((slot as u64) << (kappa as u64));
                Some(Placement { variables: kappa, index })
            }
            None => match offsets[c] {
                Some(index) => Some(Placement { variables: kappa, index }),
                None => None,
            },
        };
        let ghost old_pl = placements@;
        placements.push(p);
        proof {
            assert forall|k: int| 0 <= k < c + 1 implies (
                ((#[trigger] placements@[k]) is Some ==> placements@[k].unwrap().variables == kappas@[k] && placements@[k].unwrap().variables <= stack_log) &&
                (k < NUM_GLOBAL_COLUMNS ==> placements@[k] is Some) &&
                match spec_qkeccak_slot(k as nat) {
                    Some(slot) => placements@[k] is Some && placement_spec_view(placements@[k].unwrap()) == (SpecPlacement {
                        variables: kappas_n[k],
                        index: q_off_n + slot * pow2(kappas_n[k]),
                    }),
                    None => if spec_is_keccak_output_col(k as nat) {
                        placements@[k] is None
                    } else {
                        let p_idx = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (k as nat);
                        placements@[k] is Some && placement_spec_view(placements@[k].unwrap()) == (SpecPlacement {
                            variables: kappas_n[k],
                            index: block_offsets_n[p_idx],
                        })
                    },
                }
            ) by {
                if k < c {
                    assert(placements@[k] == old_pl[k]);
                } else {
                    assert(k == c as int && placements@[k] == p);
                    if k < NUM_GLOBAL_COLUMNS {
                        assert(spec_qkeccak_slot(k as nat) is None && !spec_is_keccak_output_col(k as nat));
                    }
                    assert(if spec_qkeccak_slot(k as nat) is None && !spec_is_keccak_output_col(k as nat) {
                        let p_idx = choose|p: int| 0 <= p < block_cols.len() && block_cols[p] == (k as nat);
                        offsets@[k] is Some && (offsets@[k].unwrap() as nat) == block_offsets_n[p_idx]
                    } else {
                        offsets@[k] is None
                    });
                }
            };
        }
        c = c + 1;
    }
    proof {
        assert forall|k: int| 0 <= k < TOTAL_COLUMNS && (#[trigger] placements@[k]) is Some implies (
            placements@[k].unwrap().variables <= stack_log &&
            (k >= NUM_GLOBAL_COLUMNS ==> placements@[k].unwrap().variables == heights@[col_table_owner(k)])
        ) by {
            assert(placements@[k].unwrap().variables == kappas@[k]);
            if k >= NUM_GLOBAL_COLUMNS {
                assert(kappas@[k] == heights@[col_table_owner(k)]);
            }
        };
    }
    placements
}

/// Builds the full verified `Layout` for a proof's announced `(log_memory, table_rows)`.
#[verifier::rlimit(20)]
pub fn build_layout<'a>(
    bytecode: &'a Bytecode,
    log_memory_u64: u64,
    table_rows: &[u64],
) -> (res: Result<Layout<'a>, VerifierError>)
    requires
        bytecode.wf(),
        table_rows.len() == N_TABLES,
    ensures
        res is Ok ==> (res.unwrap().wf() && res.unwrap().bytecode == bytecode),
        ({
            let rows_n = Seq::new(N_TABLES as nat, |i: int| table_rows@[i] as nat);
            match spec_build_layout(bytecode.len as nat, log_memory_u64 as nat, rows_n) {
                None => res is Err,
                Some(sl) => res is Ok && layout_matches_spec(res.unwrap(), sl),
            }
        }),
{
    proof { reveal(spec_build_layout); }
    let log_bc_res = log2_strict(bytecode.len() as u64);
    let log_bc_total = match log_bc_res {
        Ok(k) => {
            proof { lemma_spec_log2_strict_some(bytecode.len as nat, k as nat); }
            k
        }
        Err(e) => {
            proof { lemma_spec_log2_strict_none(bytecode.len as nat); }
            return Err(e);
        }
    };
    let max_rows: u64 = 1u64 << 30u64;
    proof {
        lemma_pow2_u64_shift(30);
    }
    let mut rows_ok = true;
    let mut ri: usize = 0;
    while ri < N_TABLES
        invariant
            0 <= ri <= N_TABLES,
            table_rows.len() == N_TABLES,
            max_rows == (1u64 << 30u64),
            rows_ok <==> forall|k: int| 0 <= k < ri ==> table_rows@[k] <= max_rows,
        decreases N_TABLES - ri,
    {
        if table_rows[ri] > max_rows {
            rows_ok = false;
        }
        ri = ri + 1;
    }
    require(
        log_memory_u64 >= (MIN_LOG_MEMORY as u64)
            && log_memory_u64 <= (MAX_LOG_MEMORY as u64)
            && rows_ok
            && log_bc_total >= BUS_BITS
            && log_bc_total <= MAX_LOG_BYTECODE + BUS_BITS,
        VerifierError::AnnouncedTableSizes,
    )?;
    let log_bytecode = log_bc_total - BUS_BITS;
    let log_memory = log_memory_u64 as usize;
    let heights = compute_table_log_heights(table_rows);
    let tbls = tables();
    let (push, pull, count) = table_bus_blocks(tbls.as_slice(), heights.as_slice(), table_rows);
    let keccak = KeccakShape {
        log_steps: heights[OP_KECCAK],
        depth: KECCAK_DEPTH,
    };
    let kappas = column_kappas(log_memory, log_bytecode, heights.as_slice());
    let (offsets, stack_log, stack_lanes) = stack_columns(kappas.as_slice());
    let qkeccak_offset = match offsets[QKECCAK] {
        Some(off) => off,
        None => 0u64, // unreachable by `stack_columns` postcondition
    };
    let placements = build_placements(
        log_memory,
        log_bytecode,
        heights.as_slice(),
        kappas.as_slice(),
        offsets.as_slice(),
        stack_log,
        qkeccak_offset,
        keccak,
    );
    proof {
        assert(bytecode.len as nat == pow2((log_bytecode + BUS_BITS) as nat));
        let rows_n = Seq::new(N_TABLES as nat, |i: int| table_rows@[i] as nat);
        let h_n = Seq::new(N_TABLES as nat, |i: int| heights@[i] as nat);
        let spec_h = Seq::new(N_TABLES as nat, |i: int| {
            let c = crate::protocol_spec::spec_log2_ceil(rows_n[i]);
            let fl = spec_table_log_floor(i as nat);
            if c >= fl { c } else { fl }
        });
        assert(h_n =~= spec_h);
    }
    Ok(Layout {
        log_memory,
        log_bytecode,
        bytecode,
        tables: tbls,
        push,
        pull,
        count,
        placements,
        stack_log,
        stack_lanes,
        table_log_heights: heights,
        keccak,
    })
}

} // verus!
