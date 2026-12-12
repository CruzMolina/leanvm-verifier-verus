//! Verified bus balance (batched 3-tree GKR grand product + framework/padding decomposition)
//! and back-loaded table sumcheck across all 6 instruction tables.
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/bus.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::error::{VerifierError, require};
use crate::field::{
    E, e_add_spec, e_mul_spec, e_one, e_zero,
    lemma_e_add_assoc, lemma_e_add_comm, lemma_e_add_zero,
    lemma_e_mul_assoc, lemma_e_mul_comm, lemma_e_mul_one, lemma_e_mul_zero, pow2,
};
use crate::layout::{
    BUS_BITS, BYTECODE_FINAL_COUNTERS, BusBlock, Form, KECCAK_MIN_STEPS_LOG, Layout,
    MAX_LOG_BYTECODE, MAX_LOG_MEMORY, MAX_TABLE_LOG, MEMORY_0, MEMORY_1, MEMORY_FINAL_COUNTERS,
    N_TABLES, SEP_BYTECODE, SEP_MEM, SEP_STATE, TABLE_WIDTHS, TOTAL_COLUMNS, Table,
    bus_blocks_equiv, constant, count_block_owner, form_equiv, gpow, layout_matches_spec,
    lemma_form_equiv_add_scaled, lemma_form_equiv_zero, placement_spec_view, push_block_owner,
};
use crate::multilinear::{
    Placement, dot, dot_spec, e_sum_spec, eq_kernel, eq_kernel_spec, index_mle, index_mle_spec,
    lemma_e_sum_concat, lemma_pow2_mono, lemma_pow2_pos, lemma_pow2_u64_shift, mle_eval_spec,
    multilinear_eval, padding_weight, padding_weight_spec, poly_eval, poly_eval_spec,
    stack_offsets_with_total,
};
use crate::protocol_spec::{
    SpecBusBlock, SpecBusLayout, SpecBusResult, SpecColumnClaim, SpecForm, SpecLayout,
    SpecPlacement, SpecStackClaim, SpecStackWeight, SpecState, lemma_sep_bytecode_eq,
    lemma_spec_form_add_scaled_eval, lemma_spec_form_const_eval, lemma_spec_log2_ceil_mono,
    lemma_spec_stack_offsets_eq, lemma_spec_stack_total_eq_sum_pow2, lemma_spec_sum_pow2_concat,
    lemma_u64_shr_eq_div_pow2, spec_accumulate_blocks, spec_accumulate_side, spec_block_form,
    spec_block_form_aux, spec_bus_layout, spec_column_claim_on_stack, spec_fingerprints,
    spec_form_add_scaled, spec_form_const, spec_form_eval, spec_form_zero, spec_gkr_layers,
    spec_gkr_step, spec_gpow, spec_grinding_bits, spec_log2_ceil, spec_max_nat,
    spec_placement_eq_above, spec_placement_stack_point, spec_prod_e, spec_read_scalar,
    spec_read_scalars, spec_sep_bytecode, spec_sep_mem, spec_sep_state, spec_stack_offsets,
    spec_sum_pow2, spec_sumcheck,
    spec_table_constraints, spec_table_n_constraints, spec_table_padding, spec_table_sumcheck,
    spec_table_terms, spec_table_weight_at, spec_table_width, spec_verify_bus_balance,
    spec_verify_gkr_grand_products,
};
use crate::transcript::{Transcript, grinding_bits, sumcheck};
use crate::whir::{StackClaim, StackClaimWeight};

verus! {

/// The trees the bus GKR batches, in its order: push, pull, then the count tree.
pub const N_TREES: usize = 3;

/// The grind before the fingerprint `(weights, beta)`: unequal push and pull multisets pass
/// the product check with probability at most `2^mu / |E|`, `mu` the push depth.
pub fn bus_grinding_bits(mu: usize) -> (out: u32)
    requires
        mu < 64,
    ensures
        out as nat == spec_grinding_bits(pow2(mu as nat)),
{
    proof {
        lemma_pow2_u64_shift(mu as nat);
        let mu128 = mu as u128;
        let mu64 = mu as u64;
        assert((1u128 << mu128) == ((1u64 << mu64) as u128)) by (bit_vector)
            requires mu64 < 64u64, mu128 == (mu64 as u128);
    }
    grinding_bits(1u128 << (mu as u128))
}

fn verify_gkr_step(
    step: usize,
    layer: usize,
    values: &[E],
    point: &[E],
    transcript: &mut Transcript,
) -> (res: Result<(Vec<E>, Vec<E>), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        step == 1 || step == 2,
        step <= layer < 64,
        values.len() == N_TREES,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().0.len() == N_TREES &&
            res.unwrap().1.len() == step + point.len()
        ),
        old(transcript).checked ==> (
            match spec_gkr_step(step as nat, layer == step, values@, point@, old(transcript).spec_state()) {
                None => res is Err,
                Some((exp_v, exp_p, exp_st)) =>
                    res is Ok &&
                    res.unwrap().0@ == exp_v &&
                    res.unwrap().1@ == exp_p &&
                    final(transcript).spec_state() == exp_st,
            }
        ),
{
    proof {
        reveal(spec_gkr_step);
        reveal_with_fuel(pow2, 3);
    }
    let child_len: usize = if step == 1 { 2 } else { 4 };
    transcript.grind_check(grinding_bits((N_TREES - 1) as u128))?;
    let combiner = transcript.sample();
    let claim = poly_eval(values, combiner);

    let mut equalities: Vec<Option<E>> = Vec::new();
    let mut ei: usize = 0;
    while ei < point.len()
        invariant
            0 <= ei <= point.len(),
            equalities.len() == ei,
            forall|k: int| 0 <= k < ei ==> equalities@[k] == Some(point@[k]),
        decreases point.len() - ei,
    {
        equalities.push(Some(point[ei]));
        ei = ei + 1;
    }
    proof {
        assert(equalities@ =~= Seq::new(point@.len(), |i: int| Some(point@[i])));
    }
    let (x, sc_claim) = sumcheck(transcript, claim, child_len + 1, equalities.as_slice())?;

    let c0 = transcript.next_scalars(child_len)?;
    let c1 = transcript.next_scalars(child_len)?;
    let c2 = transcript.next_scalars(child_len)?;
    let mut children: Vec<Vec<E>> = Vec::new();
    children.push(c0);
    children.push(c1);
    children.push(c2);

    if transcript.checked() {
        let mut products: Vec<E> = Vec::new();
        let mut pi: usize = 0;
        while pi < N_TREES
            invariant
                0 <= pi <= N_TREES,
                children.len() == N_TREES,
                forall|k: int| 0 <= k < N_TREES ==> children@[k].len() == child_len,
                products.len() == pi,
                forall|k: int| 0 <= k < pi ==> products@[k] == spec_prod_e(children@[k]@),
            decreases N_TREES - pi,
        {
            let mut prod = E::ONE;
            let mut ci: usize = 0;
            while ci < child_len
                invariant
                    0 <= ci <= child_len,
                    pi < N_TREES,
                    children.len() == N_TREES,
                    children@[pi as int].len() == child_len,
                    prod == spec_prod_e(children@[pi as int]@.subrange(0, ci as int)),
                decreases child_len - ci,
            {
                prod = prod.mul_e(children[pi][ci]);
                proof {
                    let s_next = children@[pi as int]@.subrange(0, (ci + 1) as int);
                    assert(s_next.subrange(0, ci as int) =~= children@[pi as int]@.subrange(0, ci as int));
                }
                ci = ci + 1;
            }
            proof {
                assert(children@[pi as int]@.subrange(0, child_len as int) =~= children@[pi as int]@);
            }
            products.push(prod);
            pi = pi + 1;
        }
        proof {
            assert(products@ =~= seq![
                spec_prod_e(children@[0]@),
                spec_prod_e(children@[1]@),
                spec_prod_e(children@[2]@),
            ]);
        }
        require(
            sc_claim.eq_e(poly_eval(products.as_slice(), combiner)),
            VerifierError::GkrLayer(layer),
        )?;
    }

    let deg: u128 = if layer == step { (step * 2) as u128 } else { step as u128 };
    transcript.grind_check(grinding_bits(deg))?;
    let y = transcript.samples(step);
    let mut next_values: Vec<E> = Vec::new();
    let mut vi: usize = 0;
    while vi < N_TREES
        invariant
            0 <= vi <= N_TREES,
            transcript.wf(),
            transcript.checked == old(transcript).checked,
            transcript.proof == old(transcript).proof,
            transcript.sponge.ground is None,
            children.len() == N_TREES,
            step == 1 || step == 2,
            y.len() == step,
            child_len as nat == pow2(step as nat),
            forall|k: int| 0 <= k < N_TREES ==> children@[k].len() == child_len,
            next_values.len() == vi,
            forall|k: int| 0 <= k < vi ==> next_values@[k] == mle_eval_spec(children@[k]@, y@),
        decreases N_TREES - vi,
    {
        let ev = multilinear_eval(children[vi].as_slice(), y.as_slice())?;
        next_values.push(ev);
        vi = vi + 1;
    }
    let mut next_point: Vec<E> = Vec::new();
    let mut yi: usize = 0;
    while yi < y.len()
        invariant
            0 <= yi <= y.len(),
            next_point.len() == yi,
            next_point@ == y@.subrange(0, yi as int),
        decreases y.len() - yi,
    {
        next_point.push(y[yi]);
        yi = yi + 1;
    }
    let mut xi: usize = 0;
    while xi < x.len()
        invariant
            0 <= xi <= x.len(),
            next_point.len() == y.len() + xi,
            next_point@ == y@ + x@.subrange(0, xi as int),
        decreases x.len() - xi,
    {
        next_point.push(x[xi]);
        xi = xi + 1;
    }
    proof {
        assert(x@.subrange(0, x@.len() as int) =~= x@);
        assert(next_point@ =~= y@ + x@);
        assert(next_values@ =~= seq![
            mle_eval_spec(children@[0]@, y@),
            mle_eval_spec(children@[1]@, y@),
            mle_eval_spec(children@[2]@, y@),
        ]);
    }
    Ok((next_values, next_point))
}

/// The batched GKR over the `N_TREES = 3` grand-product trees.
fn verify_gkr_grand_products(
    depth: usize,
    transcript: &mut Transcript,
) -> (res: Result<(E, Vec<E>, Vec<E>), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        depth < 64,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().1.len() == depth &&
            res.unwrap().2.len() == N_TREES
        ),
        old(transcript).checked ==> (
            match spec_verify_gkr_grand_products(depth as nat, old(transcript).spec_state()) {
                None => res is Err,
                Some((exp_cnt, exp_pt, exp_vals, exp_st)) =>
                    res is Ok &&
                    res.unwrap().0 == exp_cnt &&
                    res.unwrap().1@ == exp_pt &&
                    res.unwrap().2@ == exp_vals &&
                    final(transcript).spec_state() == exp_st,
            }
        ),
{
    proof { reveal(spec_verify_gkr_grand_products); }
    let shared = transcript.next_scalar()?;
    let count = transcript.next_scalar()?;
    let mut values: Vec<E> = Vec::new();
    values.push(shared);
    values.push(shared);
    values.push(count);
    let mut point: Vec<E> = Vec::new();
    let ghost st_gkr = transcript.spec_state();
    proof {
        assert(values@ =~= seq![shared, shared, count]);
        assert(point@ =~= Seq::<E>::empty());
    }

    let mut layer: usize = depth;
    while layer > 0
        invariant
            0 <= layer <= depth < 64,
            transcript.wf(),
            transcript.checked == old(transcript).checked,
            transcript.proof == old(transcript).proof,
            transcript.sponge.ground is None,
            values.len() == N_TREES,
            point.len() == depth - layer,
            old(transcript).checked ==>
                spec_gkr_layers(depth as nat, seq![shared, shared, count], Seq::empty(), st_gkr)
                    == spec_gkr_layers(layer as nat, values@, point@, transcript.spec_state()),
            old(transcript).checked ==> (
                spec_gkr_layers(depth as nat, seq![shared, shared, count], Seq::empty(), st_gkr) is None
                    ==> spec_verify_gkr_grand_products(depth as nat, old(transcript).spec_state()) is None
            ),
        decreases layer,
    {
        let step: usize = if layer % 2 == 1 { 1 } else { 2 };
        let ghost st_before = transcript.spec_state();
        proof {
            if old(transcript).checked {
                assert(spec_gkr_layers(depth as nat, seq![shared, shared, count], Seq::empty(), st_gkr)
                    == spec_gkr_layers(layer as nat, values@, point@, st_before));
            }
        }
        let step_res = verify_gkr_step(step, layer, values.as_slice(), point.as_slice(), transcript);
        match step_res {
            Ok((next_values, next_point)) => {
                values = next_values;
                point = next_point;
                layer = layer - step;
            }
            Err(e) => {
                proof {
                    if old(transcript).checked {
                        assert(spec_gkr_step(step as nat, layer == step, values@, point@, st_before) is None);
                        assert(spec_gkr_layers(layer as nat, values@, point@, st_before) is None);
                        assert(spec_gkr_layers(depth as nat, seq![shared, shared, count], Seq::empty(), st_gkr) is None);
                    }
                }
                return Err(e);
            }
        }
    }

    Ok((count, point, values))
}

struct BusLayout {
    depth: usize,
    total: u64,
    framework: Vec<Placement>,
    tables: Vec<Placement>,
}

impl BusLayout {
    spec fn spec_view(&self) -> SpecBusLayout {
        SpecBusLayout {
            depth: self.depth as nat,
            framework: Seq::new(self.framework.len() as nat, |i: int| placement_spec_view(self.framework@[i])),
            tables: Seq::new(self.tables.len() as nat, |i: int| placement_spec_view(self.tables@[i])),
        }
    }
}

pub fn framework_log_rows(log_memory: usize, log_bytecode: usize) -> (out: Vec<usize>)
    ensures
        out.len() == 3,
        out@[0] == 0,
        out@[1] == log_memory,
        out@[2] == log_bytecode,
{
    let mut out: Vec<usize> = Vec::new();
    out.push(0);
    out.push(log_memory);
    out.push(log_bytecode);
    out
}

proof fn lemma_bus_layout_stack_spec(
    sizes: Seq<usize>,
    offsets: Seq<u64>,
    depth: usize,
    total: u64,
    fw_n: Seq<nat>,
    spec_blocks: Seq<SpecBusBlock>,
)
    requires
        offsets.len() == sizes.len(),
        sizes.len() == fw_n.len() + spec_blocks.len(),
        forall|i: int| 0 <= i < fw_n.len() ==> sizes[i] as nat == fw_n[i],
        forall|j: int| 0 <= j < spec_blocks.len() ==> sizes[fw_n.len() + j] as nat == spec_blocks[j].log_rows,
        exists|ord: Seq<usize>| crate::multilinear::is_canonical_stack_offsets(sizes, offsets, total, ord),
        total <= 1u64 ==> depth == 0,
        total > 1u64 ==> (1 <= depth <= 64 && pow2((depth - 1) as nat) < (total as nat) && (total as nat) <= pow2(depth as nat)),
    ensures
        ({
            let sizes_n = fw_n + Seq::new(spec_blocks.len(), |i: int| spec_blocks[i].log_rows);
            let offsets_n = Seq::new(offsets.len(), |i: int| offsets[i] as nat);
            (offsets_n, depth as nat, total as nat) == crate::protocol_spec::spec_stack_offsets(sizes_n) &&
            total as nat == spec_sum_pow2(sizes_n) &&
            depth as nat == spec_log2_ceil(total as nat)
        }),
{
    let sizes_n = fw_n + Seq::new(spec_blocks.len(), |i: int| spec_blocks[i].log_rows);
    assert(Seq::new(sizes.len(), |i: int| sizes[i] as nat) =~= sizes_n);
    let order = choose|ord: Seq<usize>| crate::multilinear::is_canonical_stack_offsets(sizes, offsets, total, ord);
    lemma_spec_stack_offsets_eq(sizes, offsets, depth, total, order);
    reveal(crate::multilinear::is_canonical_stack_offsets);
    let order_n = Seq::new(order.len(), |i: int| order[i] as nat);
    assert(crate::protocol_spec::spec_is_stack_order(sizes_n, order_n));
    lemma_spec_stack_total_eq_sum_pow2(sizes_n, order_n);
}

fn build_bus_placements(
    sizes: &[usize],
    offsets: &[u64],
    start: usize,
    len: usize,
    depth: usize,
) -> (out: Vec<Placement>)
    requires
        start + len <= sizes.len(),
        offsets.len() == sizes.len(),
        forall|k: int| 0 <= k < len ==> (#[trigger] sizes@[start as int + k]) <= depth,
    ensures
        out.len() == len,
        forall|k: int| 0 <= k < len ==> (
            (#[trigger] out@[k]).variables == sizes@[start as int + k] &&
            out@[k].variables <= depth &&
            out@[k].index == offsets@[start as int + k]
        ),
{
    let mut out: Vec<Placement> = Vec::new();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            start + len <= sizes.len(),
            offsets.len() == sizes.len(),
            forall|k: int| 0 <= k < len ==> (#[trigger] sizes@[start as int + k]) <= depth,
            out.len() == i,
            forall|k: int| 0 <= k < i ==> (
                (#[trigger] out@[k]).variables == sizes@[start as int + k] &&
                out@[k].variables <= depth &&
                out@[k].index == offsets@[start as int + k]
            ),
        decreases len - i,
    {
        let idx = start + i;
        out.push(Placement { variables: sizes[idx], index: offsets[idx] });
        i = i + 1;
    }
    out
}

fn bus_layout(
    framework_rows: &[usize],
    blocks: &[BusBlock],
    Ghost(heights): Ghost<Seq<usize>>,
    Ghost(spec_blocks): Ghost<Seq<SpecBusBlock>>,
) -> (out: BusLayout)
    requires
        framework_rows.len() <= 3,
        blocks.len() <= 60,
        framework_rows.len() + blocks.len() >= 2,
        heights.len() == N_TABLES,
        forall|i: int| 0 <= i < framework_rows@.len() ==> framework_rows@[i] <= MAX_TABLE_LOG,
        forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].wf(heights),
        bus_blocks_equiv(blocks@, spec_blocks),
    ensures
        out.depth <= 44,
        out.depth < 60,
        out.framework.len() == framework_rows.len(),
        out.tables.len() == blocks.len(),
        forall|i: int| 0 <= i < out.framework@.len() ==> (
            (#[trigger] out.framework@[i]).variables == framework_rows@[i] &&
            out.framework@[i].variables <= out.depth
        ),
        forall|i: int| 0 <= i < out.tables@.len() ==> (
            (#[trigger] out.tables@[i]).variables == blocks@[i].log_rows &&
            out.tables@[i].variables <= out.depth
        ),
        ({
            let fw_n = Seq::new(framework_rows.len() as nat, |i: int| framework_rows@[i] as nat);
            let sizes_n = fw_n + Seq::new(spec_blocks.len(), |i: int| spec_blocks[i].log_rows);
            out.spec_view() == spec_bus_layout(fw_n, spec_blocks) &&
            out.total as nat == spec_sum_pow2(sizes_n) &&
            out.depth as nat == spec_log2_ceil(out.total as nat)
        }),
{
    let mut sizes: Vec<usize> = Vec::new();
    let mut fi: usize = 0;
    while fi < framework_rows.len()
        invariant
            0 <= fi <= framework_rows.len(),
            forall|k: int| 0 <= k < framework_rows@.len() ==> framework_rows@[k] <= MAX_TABLE_LOG,
            sizes.len() == fi,
            forall|k: int| 0 <= k < fi ==> sizes@[k] == framework_rows@[k],
            forall|k: int| 0 <= k < fi ==> sizes@[k] <= MAX_TABLE_LOG,
        decreases framework_rows.len() - fi,
    {
        sizes.push(framework_rows[fi]);
        fi = fi + 1;
    }
    let mut bi: usize = 0;
    while bi < blocks.len()
        invariant
            0 <= bi <= blocks.len(),
            forall|k: int| 0 <= k < blocks@.len() ==> blocks@[k].wf(heights),
            sizes.len() == framework_rows.len() + bi,
            forall|k: int| 0 <= k < framework_rows@.len() ==> sizes@[k] == framework_rows@[k],
            forall|k: int| 0 <= k < bi ==> sizes@[framework_rows@.len() + k] == blocks@[k].log_rows,
            forall|k: int| 0 <= k < sizes@.len() ==> sizes@[k] <= MAX_TABLE_LOG,
        decreases blocks.len() - bi,
    {
        sizes.push(blocks[bi].log_rows);
        bi = bi + 1;
    }

    let (offsets, depth, total) = stack_offsets_with_total(sizes.as_slice());
    let ghost fw_n = Seq::new(framework_rows.len() as nat, |i: int| framework_rows@[i] as nat);
    proof {
        assert forall|j: int| 0 <= j < spec_blocks.len() implies sizes@[fw_n.len() + j] as nat == spec_blocks[j].log_rows by {
            assert(crate::layout::bus_block_equiv(blocks@[j], spec_blocks[j]));
        };
        lemma_bus_layout_stack_spec(sizes@, offsets@, depth, total, fw_n, spec_blocks);
    }
    let framework = build_bus_placements(sizes.as_slice(), offsets.as_slice(), 0, framework_rows.len(), depth);
    let tables = build_bus_placements(sizes.as_slice(), offsets.as_slice(), framework_rows.len(), blocks.len(), depth);
    let out = BusLayout { depth, total, framework, tables };
    proof {
        let sbl = spec_bus_layout(fw_n, spec_blocks);
        assert(out.spec_view().framework =~= sbl.framework) by {
            assert forall|i: int| 0 <= i < framework.len() implies out.spec_view().framework[i] == sbl.framework[i] by {
                let _ = framework@[i];
            };
        };
        assert(out.spec_view().tables =~= sbl.tables) by {
            assert forall|i: int| 0 <= i < tables.len() implies out.spec_view().tables[i] == sbl.tables[i] by {
                let _ = tables@[i];
                assert(crate::layout::bus_block_equiv(blocks@[i], spec_blocks[i]));
            };
        };
    }
    out
}

proof fn lemma_bits_e_eq_selector_point(v: nat, n: nat)
    ensures
        crate::multilinear::bits_e_spec(v, n) =~= crate::protocol_spec::spec_selector_point(v, n),
{
    let a = crate::multilinear::bits_e_spec(v, n);
    let b = crate::protocol_spec::spec_selector_point(v, n);
    assert forall|k: int| 0 <= k < n as int implies a[k] == b[k] by {};
}

proof fn lemma_spec_sum_pow2_const(len: nat, h: nat)
    ensures
        spec_sum_pow2(Seq::new(len, |_i: int| h)) == len * pow2(h),
    decreases len,
{
    if len == 0 {
        assert(Seq::new(0, |_i: int| h) =~= Seq::<nat>::empty());
    } else {
        let l1 = (len - 1) as nat;
        lemma_spec_sum_pow2_const(l1, h);
        let s = Seq::new(len, |_i: int| h);
        assert(s.drop_last() =~= Seq::new(l1, |_i: int| h));
        assert(s.last() == h);
        assert(l1 * pow2(h) + pow2(h) == len * pow2(h)) by (nonlinear_arith)
            requires len == l1 + 1;
    }
}

proof fn lemma_bus_count_total_le_push(
    log_memory: nat,
    log_bytecode: nat,
    h: Seq<nat>,
    push_sizes: Seq<nat>,
    count_sizes: Seq<nat>,
)
    requires
        h.len() == N_TABLES,
        push_sizes.len() == 54,
        count_sizes.len() == 45,
        push_sizes[0] == 0 && push_sizes[1] == log_memory && push_sizes[2] == log_bytecode,
        forall|k: int| 0 <= k < 51 ==> push_sizes[3 + k] == h[push_block_owner(k)],
        forall|k: int| 0 <= k < 45 ==> count_sizes[k] == h[count_block_owner(k)],
    ensures
        spec_sum_pow2(count_sizes) <= spec_sum_pow2(push_sizes),
{
    let fw = seq![0nat, log_memory, log_bytecode];
    let p0 = Seq::new(5, |_i: int| h[0]);
    let p1 = Seq::new(5, |_i: int| h[1]);
    let p2 = Seq::new(3, |_i: int| h[2]);
    let p3 = Seq::new(5, |_i: int| h[3]);
    let p4 = Seq::new(5, |_i: int| h[4]);
    let p5 = Seq::new(28, |_i: int| h[5]);
    let p_all = (((((fw + p0) + p1) + p2) + p3) + p4) + p5;
    assert forall|i: int| 0 <= i < 54 implies push_sizes[i] == p_all[i] by {
        if i >= 3 {
            let k = i - 3;
            assert(push_sizes[3 + k] == h[push_block_owner(k)]);
        }
    };
    assert(push_sizes =~= p_all);
    lemma_spec_sum_pow2_concat(((((fw + p0) + p1) + p2) + p3) + p4, p5);
    lemma_spec_sum_pow2_concat((((fw + p0) + p1) + p2) + p3, p4);
    lemma_spec_sum_pow2_concat(((fw + p0) + p1) + p2, p3);
    lemma_spec_sum_pow2_concat((fw + p0) + p1, p2);
    lemma_spec_sum_pow2_concat(fw + p0, p1);
    lemma_spec_sum_pow2_concat(fw, p0);
    lemma_spec_sum_pow2_const(5, h[0]);
    lemma_spec_sum_pow2_const(5, h[1]);
    lemma_spec_sum_pow2_const(3, h[2]);
    lemma_spec_sum_pow2_const(5, h[3]);
    lemma_spec_sum_pow2_const(5, h[4]);
    lemma_spec_sum_pow2_const(28, h[5]);

    let c0 = Seq::new(4, |_i: int| h[0]);
    let c1 = Seq::new(4, |_i: int| h[1]);
    let c2 = Seq::new(2, |_i: int| h[2]);
    let c3 = Seq::new(4, |_i: int| h[3]);
    let c4 = Seq::new(4, |_i: int| h[4]);
    let c5 = Seq::new(27, |_i: int| h[5]);
    let c_all = ((((c0 + c1) + c2) + c3) + c4) + c5;
    assert forall|i: int| 0 <= i < 45 implies count_sizes[i] == c_all[i] by {
        assert(count_sizes[i] == h[count_block_owner(i)]);
    };
    assert(count_sizes =~= c_all);
    lemma_spec_sum_pow2_concat((((c0 + c1) + c2) + c3) + c4, c5);
    lemma_spec_sum_pow2_concat(((c0 + c1) + c2) + c3, c4);
    lemma_spec_sum_pow2_concat((c0 + c1) + c2, c3);
    lemma_spec_sum_pow2_concat(c0 + c1, c2);
    lemma_spec_sum_pow2_concat(c0, c1);
    lemma_spec_sum_pow2_const(4, h[0]);
    lemma_spec_sum_pow2_const(4, h[1]);
    lemma_spec_sum_pow2_const(2, h[2]);
    lemma_spec_sum_pow2_const(4, h[3]);
    lemma_spec_sum_pow2_const(4, h[4]);
    lemma_spec_sum_pow2_const(27, h[5]);
}

pub struct ColumnClaim {
    pub column: usize,
    pub point: Vec<E>,
    pub value: E,
}

impl ColumnClaim {
    pub open spec fn spec_view(&self) -> SpecColumnClaim {
        SpecColumnClaim {
            column: self.column as nat,
            point: self.point@,
            value: self.value,
        }
    }

    pub open spec fn wf(&self, layout: &Layout) -> bool {
        self.column < TOTAL_COLUMNS &&
        (layout.placements@[self.column as int] is Some ==>
            self.point.len() == layout.placements@[self.column as int].unwrap().variables)
    }

    pub fn on_stack(&self, layout: &Layout, Ghost(sl): Ghost<SpecLayout>) -> (out: Option<StackClaim>)
        requires
            layout.wf(),
            self.wf(layout),
            layout_matches_spec(*layout, sl),
        ensures
            out is Some ==> out.unwrap().wf(layout.stack_log),
            match out {
                None => spec_column_claim_on_stack(self.spec_view(), sl) is None,
                Some(sc) => spec_column_claim_on_stack(self.spec_view(), sl) == Some(sc.spec_view()),
            },
    {
        proof {
            assert(crate::layout::placement_opt_match(layout.placements@[self.column as int], sl.placements[self.column as int]));
        }
        match layout.placements[self.column] {
            None => None,
            Some(p) => {
                let pt = p.stack_point(self.point.as_slice(), layout.stack_log);
                proof {
                    lemma_u64_shr_eq_div_pow2(p.index, p.variables as nat);
                    lemma_bits_e_eq_selector_point((p.index as nat) / pow2(p.variables as nat), (layout.stack_log - p.variables) as nat);
                    assert(pt@ == spec_placement_stack_point(placement_spec_view(p), self.point@, layout.stack_log as nat));
                }
                Some(StackClaim {
                    weight: StackClaimWeight::Eq { point: pt },
                    value: self.value,
                })
            }
        }
    }
}

pub open spec fn forms_grid_equiv(forms: Seq<Vec<Form>>, sforms: Seq<Seq<SpecForm>>) -> bool {
    forms.len() == N_TABLES &&
    sforms.len() == N_TABLES &&
    forall|t: int| 0 <= t < N_TABLES ==> (
        forms[t].len() == N_TREES &&
        sforms[t].len() == N_TREES &&
        forall|s: int| 0 <= s < N_TREES ==> #[trigger] form_equiv(forms[t]@[s], sforms[t][s], TABLE_WIDTHS[t] as nat)
    )
}

pub struct BusResult {
    pub claims: Vec<ColumnClaim>,
    pub bytecode_point: Vec<E>,
    pub bytecode_value: E,
    pub point: Vec<E>,
    pub forms: Vec<Vec<Form>>,
    pub totals: Vec<E>,
}

impl BusResult {
    pub open spec fn wf(&self, layout: &Layout) -> bool {
        self.bytecode_point.len() == layout.log_bytecode + BUS_BITS &&
        self.forms.len() == N_TABLES &&
        self.totals.len() == N_TREES &&
        (forall|i: int| 0 <= i < self.claims@.len() ==> self.claims@[i].wf(layout)) &&
        (forall|t: int| 0 <= t < N_TABLES ==> (
            layout.table_log_heights@[t] <= self.point.len() &&
            self.forms@[t].len() == N_TREES &&
            forall|s: int| 0 <= s < N_TREES ==> self.forms@[t]@[s].wf(TABLE_WIDTHS[t])
        ))
    }
}

pub open spec fn bus_result_matches_spec(br: BusResult, sbr: SpecBusResult) -> bool {
    br.claims@.len() == sbr.claims.len() &&
    (forall|i: int| 0 <= i < br.claims@.len() ==> br.claims@[i].spec_view() == sbr.claims[i]) &&
    br.bytecode_point@ == sbr.bytecode_point &&
    br.bytecode_value == sbr.bytecode_value &&
    br.point@ == sbr.point &&
    br.totals@ == sbr.totals &&
    forms_grid_equiv(br.forms@, sbr.forms)
}

fn clone_e_prefix(src: &[E], len: usize) -> (out: Vec<E>)
    requires
        len <= src.len(),
    ensures
        out.len() == len,
        out@ == src@.subrange(0, len as int),
{
    let mut out: Vec<E> = Vec::new();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len <= src.len(),
            out@ == src@.subrange(0, i as int),
        decreases len - i,
    {
        out.push(src[i]);
        i = i + 1;
    }
    out
}

/// Processes one bus tree side (`push`, `pull`, or `count`), accumulating symbolic `Form`s
/// into `forms[owner][side]` and computing the remaining table total for this tree.
fn process_bus_side(
    side: usize,
    blocks: &[BusBlock],
    side_layout: &BusLayout,
    framework_fps: &[E],
    side_weights: &[E],
    side_beta: E,
    point: &[E],
    tree_value: E,
    layout: &Layout,
    forms: &mut Vec<Vec<Form>>,
    Ghost(spec_blocks): Ghost<Seq<SpecBusBlock>>,
    Ghost(spec_forms0): Ghost<Seq<Seq<SpecForm>>>,
    Ghost(sl): Ghost<SpecLayout>,
) -> (total: E)
    requires
        side < N_TREES,
        layout.wf(),
        layout_matches_spec(*layout, sl),
        bus_blocks_equiv(blocks@, spec_blocks),
        side_layout.framework.len() == framework_fps.len(),
        side_layout.tables.len() == blocks.len(),
        point.len() < 64,
        side_layout.depth <= point.len(),
        forall|i: int| 0 <= i < side_layout.framework@.len() ==> side_layout.framework@[i].variables <= side_layout.depth,
        forall|i: int| 0 <= i < side_layout.tables@.len() ==> side_layout.tables@[i].variables <= side_layout.depth,
        forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].wf(layout.table_log_heights@),
        forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].coordinates.len() <= side_weights.len(),
        forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].log_rows <= point.len(),
        old(forms).len() == N_TABLES,
        forall|t: int| 0 <= t < N_TABLES ==> (
            old(forms)@[t].len() == N_TREES &&
            forall|s: int| 0 <= s < N_TREES ==> old(forms)@[t]@[s].wf(TABLE_WIDTHS[t])
        ),
        forms_grid_equiv(old(forms)@, spec_forms0),
    ensures
        final(forms).len() == N_TABLES,
        forall|t: int| 0 <= t < N_TABLES ==> (
            final(forms)@[t].len() == N_TREES &&
            forall|s: int| 0 <= s < N_TREES ==> final(forms)@[t]@[s].wf(TABLE_WIDTHS[t])
        ),
        ({
            let (exp_forms, exp_total) = spec_accumulate_side(
                spec_forms0,
                side as nat,
                spec_blocks,
                side_layout.spec_view(),
                framework_fps@,
                side_weights@,
                side_beta,
                point@,
                tree_value,
            );
            total == exp_total && forms_grid_equiv(final(forms)@, exp_forms)
        }),
{
    proof {
        reveal(spec_accumulate_side);
    }
    let ghost fw_sels = Seq::new(side_layout.framework.len() as nat, |i: int|
        spec_placement_eq_above(side_layout.spec_view().framework[i], point@)
    );
    let ghost tab_sels = Seq::new(side_layout.tables.len() as nat, |i: int|
        spec_placement_eq_above(side_layout.spec_view().tables[i], point@)
    );
    let mut framework_selectors: Vec<E> = Vec::new();
    let mut shifted: Vec<E> = Vec::new();
    let mut sel_sum = E::ZERO;
    let mut fi: usize = 0;
    while fi < side_layout.framework.len()
        invariant
            0 <= fi <= side_layout.framework.len() == framework_fps.len(),
            point.len() < 64,
            side_layout.depth <= point.len(),
            forall|i: int| 0 <= i < side_layout.framework@.len() ==> side_layout.framework@[i].variables <= side_layout.depth,
            fw_sels == Seq::new(side_layout.framework.len() as nat, |i: int|
                spec_placement_eq_above(side_layout.spec_view().framework[i], point@)
            ),
            framework_selectors.len() == fi,
            framework_selectors@ == fw_sels.subrange(0, fi as int),
            shifted.len() == fi,
            forall|i: int| 0 <= i < fi ==> shifted@[i] == e_add_spec(side_beta, framework_fps@[i]),
            sel_sum == e_sum_spec(fw_sels.subrange(0, fi as int)),
        decreases side_layout.framework.len() - fi,
    {
        let p = side_layout.framework[fi];
        let s = p.eq_above(point);
        proof {
            lemma_u64_shr_eq_div_pow2(p.index, p.variables as nat);
            lemma_bits_e_eq_selector_point((p.index as nat) / pow2(p.variables as nat), (point.len() - p.variables) as nat);
            assert(s == fw_sels[fi as int]);
            assert(fw_sels.subrange(0, (fi + 1) as int).drop_last() =~= fw_sels.subrange(0, fi as int));
        }
        framework_selectors.push(s);
        shifted.push(side_beta.add_e(framework_fps[fi]));
        sel_sum = sel_sum.add_e(s);
        fi = fi + 1;
    }
    proof {
        assert(fw_sels.subrange(0, side_layout.framework.len() as int) =~= fw_sels);
        assert(shifted@ =~= Seq::new(framework_fps.len() as nat, |i: int| e_add_spec(side_beta, framework_fps@[i])));
    }
    let known = dot(framework_selectors.as_slice(), shifted.as_slice());

    let mut padding_rows = E::ZERO;
    let ghost mut cur_spec_forms: Seq<Seq<SpecForm>> = spec_forms0;
    let mut bi: usize = 0;
    while bi < blocks.len()
        invariant
            0 <= bi <= blocks.len() == side_layout.tables.len(),
            side < N_TREES,
            layout.wf(),
            layout_matches_spec(*layout, sl),
            bus_blocks_equiv(blocks@, spec_blocks),
            point.len() < 64,
            side_layout.depth <= point.len(),
            fw_sels == Seq::new(side_layout.framework.len() as nat, |i: int|
                spec_placement_eq_above(side_layout.spec_view().framework[i], point@)
            ),
            tab_sels == Seq::new(side_layout.tables.len() as nat, |i: int|
                spec_placement_eq_above(side_layout.spec_view().tables[i], point@)
            ),
            sel_sum == e_sum_spec(fw_sels + tab_sels.subrange(0, bi as int)),
            forall|i: int| 0 <= i < side_layout.tables@.len() ==> side_layout.tables@[i].variables <= side_layout.depth,
            forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].wf(layout.table_log_heights@),
            forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].coordinates.len() <= side_weights.len(),
            forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].log_rows <= point.len(),
            forms.len() == N_TABLES,
            forall|t: int| 0 <= t < N_TABLES ==> (
                forms@[t].len() == N_TREES &&
                forall|s: int| 0 <= s < N_TREES ==> forms@[t]@[s].wf(TABLE_WIDTHS[t])
            ),
            forms_grid_equiv(forms@, cur_spec_forms),
            spec_accumulate_blocks(spec_forms0, side as nat, spec_blocks, tab_sels, side_weights@, side_beta, point@, 0, e_zero())
                == spec_accumulate_blocks(cur_spec_forms, side as nat, spec_blocks, tab_sels, side_weights@, side_beta, point@, bi as nat, padding_rows),
        decreases blocks.len() - bi,
    {
        let tp = side_layout.tables[bi];
        let selector = tp.eq_above(point);
        proof {
            lemma_u64_shr_eq_div_pow2(tp.index, tp.variables as nat);
            lemma_bits_e_eq_selector_point((tp.index as nat) / pow2(tp.variables as nat), (point.len() - tp.variables) as nat);
            assert(selector == tab_sels[bi as int]);
            assert((fw_sels + tab_sels.subrange(0, (bi + 1) as int)).drop_last() =~= fw_sels + tab_sels.subrange(0, bi as int));
            assert((fw_sels + tab_sels.subrange(0, (bi + 1) as int)).last() == selector);
        }
        sel_sum = sel_sum.add_e(selector);
        let block = &blocks[bi];
        let owner = block.owner;
        let ghost sb = spec_blocks[bi as int];
        proof {
            assert(crate::layout::bus_block_equiv(*block, sb));
            assert(TABLE_WIDTHS[owner as int] as nat == spec_table_width(owner as nat));
        }
        let mut block_form = constant(side_beta);
        let ghost mut cur_sbf: SpecForm = spec_form_const(side_beta);
        let mut slot: usize = 0;
        while slot < block.coordinates.len()
            invariant
                0 <= slot <= block.coordinates.len() <= side_weights.len(),
                block.wf(layout.table_log_heights@),
                owner == block.owner,
                crate::layout::bus_block_equiv(*block, sb),
                TABLE_WIDTHS[owner as int] as nat == spec_table_width(owner as nat),
                block_form.wf(TABLE_WIDTHS[owner as int]),
                form_equiv(block_form, cur_sbf, TABLE_WIDTHS[owner as int] as nat),
                spec_block_form(sb, side_weights@, side_beta) == spec_block_form_aux(sb.coordinates, side_weights@, slot as nat, cur_sbf),
            decreases block.coordinates.len() - slot,
        {
            let ghost prev_bf = block_form;
            let ghost prev_sbf = cur_sbf;
            block_form.add_scaled(&block.coordinates[slot], side_weights[slot]);
            proof {
                assert(form_equiv(block.coordinates@[slot as int], sb.coordinates[slot as int], TABLE_WIDTHS[owner as int] as nat));
                let next_sbf = spec_form_add_scaled(prev_sbf, sb.coordinates[slot as int], side_weights@[slot as int]);
                lemma_form_equiv_add_scaled(prev_bf, block_form, block.coordinates@[slot as int], prev_sbf, sb.coordinates[slot as int], side_weights@[slot as int], TABLE_WIDTHS[owner as int] as nat);
                cur_sbf = next_sbf;
            }
            slot = slot + 1;
        }
        // Update `forms[owner][side]`:
        let ghost prev_forms_view = forms@;
        let ghost prev_target = forms@[owner as int]@[side as int];
        let ghost prev_starget = cur_spec_forms[owner as int][side as int];
        let mut row_forms = forms.remove(owner);
        let mut target_form = row_forms.remove(side);
        target_form.add_scaled(&block_form, selector);
        proof {
            assert(form_equiv(prev_target, prev_starget, TABLE_WIDTHS[owner as int] as nat));
            lemma_form_equiv_add_scaled(prev_target, target_form, block_form, prev_starget, cur_sbf, selector, TABLE_WIDTHS[owner as int] as nat);
        }
        row_forms.insert(side, target_form);
        forms.insert(owner, row_forms);

        let pt_prefix = clone_e_prefix(point, block.log_rows);
        let pad_w = padding_weight(pt_prefix.as_slice(), block.rows);
        let pad_eval = block_form.evaluate(layout.tables[owner].padding.as_slice());
        proof {
            assert(layout.tables@[owner as int].padding@ == spec_table_padding(owner as nat));
            assert(pad_eval == spec_form_eval(cur_sbf, spec_table_padding(owner as nat)));
            let updated_row = cur_spec_forms[owner as int].update(
                side as int,
                spec_form_add_scaled(cur_spec_forms[owner as int][side as int], cur_sbf, selector),
            );
            let next_spec_forms = cur_spec_forms.update(owner as int, updated_row);
            assert forall|t: int| 0 <= t < N_TABLES implies (
                forms@[t].len() == N_TREES &&
                next_spec_forms[t].len() == N_TREES &&
                forall|s: int| 0 <= s < N_TREES ==> #[trigger] form_equiv(forms@[t]@[s], next_spec_forms[t][s], TABLE_WIDTHS[t] as nat)
            ) by {
                if t == owner as int {
                    assert forall|s: int| 0 <= s < N_TREES implies #[trigger] form_equiv(forms@[t]@[s], next_spec_forms[t][s], TABLE_WIDTHS[t] as nat) by {
                        if s != side as int {
                            assert(forms@[t]@[s] == prev_forms_view[t]@[s]);
                            assert(next_spec_forms[t][s] == cur_spec_forms[t][s]);
                        }
                    };
                } else {
                    assert(forms@[t] == prev_forms_view[t]);
                    assert(next_spec_forms[t] == cur_spec_forms[t]);
                }
            };
            cur_spec_forms = next_spec_forms;
        }
        padding_rows = padding_rows.add_e(selector.mul_e(pad_w).mul_e(pad_eval.add_e(E::ONE)));
        bi = bi + 1;
    }
    proof {
        assert(tab_sels.subrange(0, blocks.len() as int) =~= tab_sels);
    }
    let ones_padding = sel_sum.add_e(E::ONE);
    tree_value.add_e(known).add_e(ones_padding).add_e(padding_rows)
}

fn init_zero_forms() -> (forms: Vec<Vec<Form>>)
    ensures
        forms.len() == N_TABLES,
        forall|t: int| 0 <= t < N_TABLES ==> (
            forms@[t].len() == N_TREES &&
            forall|s: int| 0 <= s < N_TREES ==> forms@[t]@[s].wf(TABLE_WIDTHS[t])
        ),
        forms_grid_equiv(
            forms@,
            Seq::new(N_TABLES as nat, |_t: int| seq![spec_form_zero(), spec_form_zero(), spec_form_zero()]),
        ),
{
    let ghost forms0 = Seq::new(N_TABLES as nat, |_t: int|
        seq![spec_form_zero(), spec_form_zero(), spec_form_zero()]
    );
    let mut forms: Vec<Vec<Form>> = Vec::new();
    let mut t0: usize = 0;
    while t0 < N_TABLES
        invariant
            0 <= t0 <= N_TABLES,
            forms.len() == t0,
            forall|t: int| 0 <= t < t0 ==> (
                (#[trigger] forms@[t]).len() == N_TREES &&
                forall|s: int| 0 <= s < N_TREES ==> (
                    (#[trigger] forms@[t]@[s]).wf(TABLE_WIDTHS[t]) &&
                    form_equiv(forms@[t]@[s], spec_form_zero(), TABLE_WIDTHS[t] as nat)
                )
            ),
        decreases N_TABLES - t0,
    {
        let mut row: Vec<Form> = Vec::new();
        let f0 = Form::zero();
        let f1 = Form::zero();
        let f2 = Form::zero();
        proof {
            lemma_form_equiv_zero(f0, TABLE_WIDTHS[t0 as int] as nat);
            lemma_form_equiv_zero(f1, TABLE_WIDTHS[t0 as int] as nat);
            lemma_form_equiv_zero(f2, TABLE_WIDTHS[t0 as int] as nat);
        }
        row.push(f0);
        row.push(f1);
        row.push(f2);
        let ghost old_forms = forms@;
        forms.push(row);
        proof {
            assert forall|t: int| 0 <= t < t0 + 1 implies (
                (#[trigger] forms@[t]).len() == N_TREES &&
                forall|s: int| 0 <= s < N_TREES ==> (
                    (#[trigger] forms@[t]@[s]).wf(TABLE_WIDTHS[t]) &&
                    form_equiv(forms@[t]@[s], spec_form_zero(), TABLE_WIDTHS[t] as nat)
                )
            ) by {
                if t < t0 {
                    assert(forms@[t] == old_forms[t]);
                    assert forall|s: int| 0 <= s < N_TREES implies (
                        (#[trigger] forms@[t]@[s]).wf(TABLE_WIDTHS[t]) &&
                        form_equiv(forms@[t]@[s], spec_form_zero(), TABLE_WIDTHS[t] as nat)
                    ) by {
                        assert(forms@[t]@[s] == old_forms[t]@[s]);
                    };
                } else {
                    assert(t == t0);
                    assert(forms@[t]@[0] == f0 && forms@[t]@[1] == f1 && forms@[t]@[2] == f2);
                    assert forall|s: int| 0 <= s < N_TREES implies (
                        (#[trigger] forms@[t]@[s]).wf(TABLE_WIDTHS[t]) &&
                        form_equiv(forms@[t]@[s], spec_form_zero(), TABLE_WIDTHS[t] as nat)
                    ) by {
                        if s == 0 {
                            assert(forms@[t]@[s] == f0);
                        } else if s == 1 {
                            assert(forms@[t]@[s] == f1);
                        } else {
                            assert(s == 2);
                            assert(forms@[t]@[s] == f2);
                        }
                    };
                }
            };
        }
        t0 = t0 + 1;
    }
    proof {
        assert forall|t: int, s: int| 0 <= t < N_TABLES && 0 <= s < N_TREES implies (
            forms@[t].len() == N_TREES &&
            forms0[t].len() == N_TREES &&
            form_equiv(forms@[t]@[s], forms0[t][s], TABLE_WIDTHS[t] as nat)
        ) by {
            assert(forms@[t].len() == N_TREES);
            assert(forms0[t][s] == spec_form_zero());
            let _ = forms@[t]@[s];
        };
    }
    forms
}

fn build_bus_layouts(
    layout: &Layout,
    Ghost(sl): Ghost<SpecLayout>,
) -> (out: (BusLayout, BusLayout, BusLayout))
    requires
        layout.wf(),
        layout_matches_spec(*layout, sl),
    ensures
        ({
            let (push_layout, pull_layout, count_layout) = out;
            let fw_n = seq![0nat, sl.log_memory, sl.log_bytecode];
            push_layout.depth <= 44 &&
            push_layout.depth < 60 &&
            pull_layout.depth <= push_layout.depth &&
            count_layout.depth <= push_layout.depth &&
            push_layout.framework.len() == 3 &&
            pull_layout.framework.len() == 3 &&
            count_layout.framework.len() == 0 &&
            push_layout.tables.len() == layout.push.len() &&
            pull_layout.tables.len() == layout.pull.len() &&
            count_layout.tables.len() == layout.count.len() &&
            (forall|i: int| 0 <= i < push_layout.framework@.len() ==> (#[trigger] push_layout.framework@[i]).variables <= push_layout.depth) &&
            (forall|i: int| 0 <= i < pull_layout.framework@.len() ==> (#[trigger] pull_layout.framework@[i]).variables <= pull_layout.depth) &&
            (forall|i: int| 0 <= i < push_layout.tables@.len() ==> (
                (#[trigger] push_layout.tables@[i]).variables == layout.push@[i].log_rows &&
                push_layout.tables@[i].variables <= push_layout.depth
            )) &&
            (forall|i: int| 0 <= i < pull_layout.tables@.len() ==> (
                (#[trigger] pull_layout.tables@[i]).variables == layout.pull@[i].log_rows &&
                pull_layout.tables@[i].variables <= pull_layout.depth
            )) &&
            (forall|i: int| 0 <= i < count_layout.tables@.len() ==> (
                (#[trigger] count_layout.tables@[i]).variables == layout.count@[i].log_rows &&
                count_layout.tables@[i].variables <= count_layout.depth
            )) &&
            layout.log_memory <= push_layout.depth &&
            layout.log_bytecode <= push_layout.depth &&
            (forall|t: int| 0 <= t < N_TABLES ==> layout.table_log_heights@[t] <= push_layout.depth) &&
            push_layout.spec_view() == spec_bus_layout(fw_n, sl.push) &&
            pull_layout.spec_view() == spec_bus_layout(fw_n, sl.pull) &&
            count_layout.spec_view() == spec_bus_layout(Seq::empty(), sl.count)
        }),
{
    proof {
        assert forall|i: int| 0 <= i < layout.push@.len() implies layout.push@[i].wf(layout.table_log_heights@) by {};
        assert forall|i: int| 0 <= i < layout.pull@.len() implies layout.pull@[i].wf(layout.table_log_heights@) by {};
        assert forall|i: int| 0 <= i < layout.count@.len() implies layout.count@[i].wf(layout.table_log_heights@) by {};
    }
    let fw_rows = framework_log_rows(layout.log_memory, layout.log_bytecode);
    let push_layout = bus_layout(fw_rows.as_slice(), layout.push.as_slice(), Ghost(layout.table_log_heights@), Ghost(sl.push));
    let pull_layout = bus_layout(fw_rows.as_slice(), layout.pull.as_slice(), Ghost(layout.table_log_heights@), Ghost(sl.pull));
    let empty_fw: [usize; 0] = [];
    let count_layout = bus_layout(empty_fw.as_slice(), layout.count.as_slice(), Ghost(layout.table_log_heights@), Ghost(sl.count));
    proof {
        let fw_n = seq![0nat, layout.log_memory as nat, layout.log_bytecode as nat];
        assert(Seq::new(fw_rows.len() as nat, |i: int| fw_rows@[i] as nat) =~= fw_n);
        assert(Seq::new(empty_fw.len() as nat, |i: int| empty_fw@[i] as nat) =~= Seq::<nat>::empty());
        let push_sizes = fw_n + Seq::new(sl.push.len(), |i: int| sl.push[i].log_rows);
        let pull_sizes = fw_n + Seq::new(sl.pull.len(), |i: int| sl.pull[i].log_rows);
        let count_sizes = Seq::<nat>::empty() + Seq::new(sl.count.len(), |i: int| sl.count[i].log_rows);
        assert(push_sizes =~= pull_sizes) by {
            assert forall|i: int| 0 <= i < 51 implies sl.push[i].log_rows == sl.pull[i].log_rows by {
                assert(crate::layout::bus_block_equiv(layout.push@[i], sl.push[i]));
                assert(crate::layout::bus_block_equiv(layout.pull@[i], sl.pull[i]));
            };
        };
        assert(pull_layout.depth == push_layout.depth);
        assert forall|k: int| 0 <= k < 51 implies push_sizes[3 + k] == sl.table_log_heights[push_block_owner(k)] by {
            assert(crate::layout::bus_block_equiv(layout.push@[k], sl.push[k]));
        };
        assert forall|k: int| 0 <= k < 45 implies count_sizes[k] == sl.table_log_heights[count_block_owner(k)] by {
            assert(crate::layout::bus_block_equiv(layout.count@[k], sl.count[k]));
        };
        lemma_bus_count_total_le_push(
            layout.log_memory as nat,
            layout.log_bytecode as nat,
            sl.table_log_heights,
            push_sizes,
            count_sizes,
        );
        lemma_spec_log2_ceil_mono(count_layout.total as nat, push_layout.total as nat);
        assert(push_layout.framework@[1].variables == layout.log_memory && push_layout.framework@[1].variables <= push_layout.depth);
        assert(push_layout.framework@[2].variables == layout.log_bytecode && push_layout.framework@[2].variables <= push_layout.depth);
        assert(push_layout.tables@[0].variables == layout.table_log_heights@[0] && push_layout.tables@[0].variables <= push_layout.depth);
        assert(push_layout.tables@[5].variables == layout.table_log_heights@[1] && push_layout.tables@[5].variables <= push_layout.depth);
        assert(push_layout.tables@[10].variables == layout.table_log_heights@[2] && push_layout.tables@[10].variables <= push_layout.depth);
        assert(push_layout.tables@[13].variables == layout.table_log_heights@[3] && push_layout.tables@[13].variables <= push_layout.depth);
        assert(push_layout.tables@[18].variables == layout.table_log_heights@[4] && push_layout.tables@[18].variables <= push_layout.depth);
        assert(push_layout.tables@[23].variables == layout.table_log_heights@[5] && push_layout.tables@[23].variables <= push_layout.depth);
    }
    (push_layout, pull_layout, count_layout)
}

fn verify_bytecode_share_sumcheck(
    transcript: &mut Transcript,
    weights: &[E],
    bytecode_low: &[E],
) -> (res: Result<(E, Vec<E>, E), VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        weights.len() == 16,
        bytecode_low.len() <= MAX_LOG_BYTECODE,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().1@ .len() == bytecode_low.len() + BUS_BITS
        ),
        old(transcript).checked ==> ({
            let st0 = old(transcript).spec_state();
            let spec_out = match spec_read_scalar(st0) {
                None => None,
                Some((bc_share, st1)) => match spec_sumcheck(st1, bc_share, 3, Seq::new(BUS_BITS as nat, |_i: int| None::<E>)) {
                    None => None,
                    Some((slot_pt, sc_claim, st2)) => match spec_read_scalar(st2) {
                        None => None,
                        Some((bc_val, st3)) => {
                            if sc_claim == e_mul_spec(dot_spec(eq_kernel_spec(slot_pt), weights@), bc_val) {
                                Some(((bc_share, bytecode_low@ + slot_pt, bc_val), st3))
                            } else {
                                None
                            }
                        }
                    },
                },
            };
            match spec_out {
                None => res is Err,
                Some(((exp_share, exp_pt, exp_val), exp_st)) =>
                    res is Ok &&
                    res.unwrap().0 == exp_share &&
                    res.unwrap().1@ == exp_pt &&
                    res.unwrap().2 == exp_val &&
                    final(transcript).spec_state() == exp_st,
            }
        }),
{
    let bytecode_share = transcript.next_scalar()?;
    let slot_eqs: [Option<E>; BUS_BITS] = [None; BUS_BITS];
    proof {
        assert(slot_eqs@ =~= Seq::new(BUS_BITS as nat, |_i: int| None::<E>));
    }
    let (slot_point, sc_claim) = sumcheck(transcript, bytecode_share, 3, slot_eqs.as_slice())?;
    let bytecode_value = transcript.next_scalar()?;
    let mut bytecode_point = clone_e_prefix(bytecode_low, bytecode_low.len());
    let mut si: usize = 0;
    while si < slot_point.len()
        invariant
            0 <= si <= slot_point.len() == BUS_BITS,
            bytecode_point.len() == bytecode_low.len() + si,
            bytecode_point@ == bytecode_low@ + slot_point@.subrange(0, si as int),
        decreases slot_point.len() - si,
    {
        bytecode_point.push(slot_point[si]);
        si = si + 1;
    }
    proof {
        assert(slot_point@.subrange(0, BUS_BITS as int) =~= slot_point@);
        assert(bytecode_point@ =~= bytecode_low@ + slot_point@);
    }
    if transcript.checked() {
        let slot_eq = eq_kernel(slot_point.as_slice());
        proof {
            lemma_pow2_u64_shift(BUS_BITS as nat);
            assert((1u64 << 4u64) == 16u64) by (bit_vector);
        }
        require(
            sc_claim.eq_e(dot(slot_eq.as_slice(), weights).mul_e(bytecode_value)),
            VerifierError::BytecodeShare,
        )?;
    }
    Ok((bytecode_share, bytecode_point, bytecode_value))
}

fn build_bus_fingerprints(
    weights: &[E],
    memory: &[E],
    memory_low: &[E],
    bytecode_low: &[E],
    bytecode_share: E,
    log_bytecode: usize,
    memory_final: E,
    bytecode_final: E,
) -> (out: (Vec<E>, Vec<E>))
    requires
        weights.len() == 16,
        memory.len() == 2,
        log_bytecode <= MAX_LOG_BYTECODE,
    ensures
        out.0.len() == 3,
        out.1.len() == 3,
        out.0@ == spec_fingerprints(weights@, memory@, memory_low@, bytecode_low@, bytecode_share, spec_gpow(0), e_one(), e_one()),
        out.1@ == spec_fingerprints(
            weights@,
            memory@,
            memory_low@,
            bytecode_low@,
            bytecode_share,
            spec_gpow((pow2(log_bytecode as nat) - 1) as nat),
            memory_final,
            bytecode_final,
        ),
{
    let memory_index = index_mle(memory_low);
    let bytecode_index = index_mle(bytecode_low);
    let w3 = clone_e_prefix(weights, 3);
    let w5 = clone_e_prefix(weights, 5);
    let mut push_fw: Vec<E> = Vec::new();
    let s_push: [E; 3] = [SEP_STATE, gpow(0), gpow(0)];
    let m_push: [E; 5] = [SEP_MEM, memory_index, E::ONE, memory[0], memory[1]];
    let b_push: [E; 3] = [SEP_BYTECODE, bytecode_index, E::ONE];
    push_fw.push(dot(w3.as_slice(), s_push.as_slice()));
    push_fw.push(dot(w5.as_slice(), m_push.as_slice()));
    push_fw.push(dot(w3.as_slice(), b_push.as_slice()).add_e(bytecode_share));

    proof {
        lemma_pow2_u64_shift(log_bytecode as nat);
        lemma_pow2_pos(log_bytecode as nat);
        lemma_sep_bytecode_eq();
    }
    let final_pc = gpow((1u64 << (log_bytecode as u64)) - 1u64);
    let mut pull_fw: Vec<E> = Vec::new();
    let s_pull: [E; 3] = [SEP_STATE, final_pc, gpow(0)];
    let m_pull: [E; 5] = [SEP_MEM, memory_index, memory_final, memory[0], memory[1]];
    let b_pull: [E; 3] = [SEP_BYTECODE, bytecode_index, bytecode_final];
    pull_fw.push(dot(w3.as_slice(), s_pull.as_slice()));
    pull_fw.push(dot(w5.as_slice(), m_pull.as_slice()));
    pull_fw.push(dot(w3.as_slice(), b_pull.as_slice()).add_e(bytecode_share));
    proof {
        assert(s_push@ =~= seq![spec_sep_state(), spec_gpow(0), spec_gpow(0)]);
        assert(m_push@ =~= seq![spec_sep_mem(), index_mle_spec(memory_low@), e_one(), memory@[0], memory@[1]]);
        assert(b_push@ =~= seq![spec_sep_bytecode(), index_mle_spec(bytecode_low@), e_one()]);
        assert(push_fw@ =~= spec_fingerprints(weights@, memory@, memory_low@, bytecode_low@, bytecode_share, spec_gpow(0), e_one(), e_one()));
        let pc_final = spec_gpow((pow2(log_bytecode as nat) - 1) as nat);
        assert(final_pc == pc_final);
        assert(s_pull@ =~= seq![spec_sep_state(), pc_final, spec_gpow(0)]);
        assert(m_pull@ =~= seq![spec_sep_mem(), index_mle_spec(memory_low@), memory_final, memory@[0], memory@[1]]);
        assert(b_pull@ =~= seq![spec_sep_bytecode(), index_mle_spec(bytecode_low@), bytecode_final]);
        assert(pull_fw@ =~= spec_fingerprints(weights@, memory@, memory_low@, bytecode_low@, bytecode_share, pc_final, memory_final, bytecode_final));
    }
    (push_fw, pull_fw)
}

fn check_heights_fit(table_log_heights: &[usize], depth: usize) -> (ok: bool)
    requires
        table_log_heights.len() == N_TABLES,
        forall|t: int| 0 <= t < N_TABLES ==> table_log_heights@[t] <= depth,
    ensures
        ok == true,
{
    let mut heights_fit = true;
    let mut hi: usize = 0;
    while hi < N_TABLES
        invariant
            0 <= hi <= N_TABLES,
            table_log_heights.len() == N_TABLES,
            forall|t: int| 0 <= t < N_TABLES ==> table_log_heights@[t] <= depth,
            heights_fit == true,
        decreases N_TABLES - hi,
    {
        if table_log_heights[hi] > depth {
            heights_fit = false;
        }
        hi = hi + 1;
    }
    heights_fit
}

#[verifier::rlimit(20)]
fn accumulate_all_bus_sides(
    layout: &Layout,
    push_layout: &BusLayout,
    pull_layout: &BusLayout,
    count_layout: &BusLayout,
    push_fw: &[E],
    pull_fw: &[E],
    weights: &[E],
    beta: E,
    point: &[E],
    tree_values: &[E],
    Ghost(sl): Ghost<SpecLayout>,
) -> (out: (Vec<Vec<Form>>, Vec<E>))
    requires
        layout.wf(),
        layout_matches_spec(*layout, sl),
        point.len() < 64,
        push_layout.depth == point.len(),
        pull_layout.depth <= point.len(),
        count_layout.depth <= point.len(),
        push_layout.framework.len() == 3,
        pull_layout.framework.len() == 3,
        count_layout.framework.len() == 0,
        push_layout.tables.len() == layout.push.len(),
        pull_layout.tables.len() == layout.pull.len(),
        count_layout.tables.len() == layout.count.len(),
        forall|i: int| 0 <= i < push_layout.framework@.len() ==> (#[trigger] push_layout.framework@[i]).variables <= push_layout.depth,
        forall|i: int| 0 <= i < pull_layout.framework@.len() ==> (#[trigger] pull_layout.framework@[i]).variables <= pull_layout.depth,
        forall|i: int| 0 <= i < push_layout.tables@.len() ==> (
            (#[trigger] push_layout.tables@[i]).variables == layout.push@[i].log_rows &&
            push_layout.tables@[i].variables <= push_layout.depth
        ),
        forall|i: int| 0 <= i < pull_layout.tables@.len() ==> (
            (#[trigger] pull_layout.tables@[i]).variables == layout.pull@[i].log_rows &&
            pull_layout.tables@[i].variables <= pull_layout.depth
        ),
        forall|i: int| 0 <= i < count_layout.tables@.len() ==> (
            (#[trigger] count_layout.tables@[i]).variables == layout.count@[i].log_rows &&
            count_layout.tables@[i].variables <= count_layout.depth
        ),
        push_fw.len() == 3,
        pull_fw.len() == 3,
        weights.len() == 16,
        tree_values.len() == N_TREES,
    ensures
        out.0.len() == N_TABLES,
        out.1.len() == N_TREES,
        forall|t: int| 0 <= t < N_TABLES ==> (
            out.0@[t].len() == N_TREES &&
            forall|s: int| 0 <= s < N_TREES ==> out.0@[t]@[s].wf(TABLE_WIDTHS[t])
        ),
        ({
            let forms0 = Seq::new(N_TABLES as nat, |_t: int|
                seq![spec_form_zero(), spec_form_zero(), spec_form_zero()]
            );
            let (forms1, tot0) = spec_accumulate_side(forms0, 0, sl.push, push_layout.spec_view(), push_fw@, weights@, beta, point@, tree_values@[0]);
            let (forms2, tot1) = spec_accumulate_side(forms1, 1, sl.pull, pull_layout.spec_view(), pull_fw@, weights@, beta, point@, tree_values@[1]);
            let (forms3, tot2) = spec_accumulate_side(forms2, 2, sl.count, count_layout.spec_view(), Seq::empty(), seq![e_one()], e_zero(), point@, tree_values@[2]);
            forms_grid_equiv(out.0@, forms3) &&
            out.1@ == seq![tot0, tot1, tot2]
        }),
{
    let ghost forms0 = Seq::new(N_TABLES as nat, |_t: int|
        seq![spec_form_zero(), spec_form_zero(), spec_form_zero()]
    );
    proof {
        assert forall|i: int| 0 <= i < layout.push@.len() implies layout.push@[i].log_rows <= point.len() by {
            let _ = push_layout.tables@[i];
        };
        assert forall|i: int| 0 <= i < layout.pull@.len() implies layout.pull@[i].log_rows <= point.len() by {
            let _ = pull_layout.tables@[i];
        };
        assert forall|i: int| 0 <= i < layout.count@.len() implies layout.count@[i].log_rows <= point.len() by {
            let _ = count_layout.tables@[i];
        };
    }
    let mut forms = init_zero_forms();
    let mut totals: Vec<E> = Vec::new();
    let ghost (forms1, _tot0) = spec_accumulate_side(forms0, 0, sl.push, push_layout.spec_view(), push_fw@, weights@, beta, point@, tree_values@[0]);
    let t_push = process_bus_side(
        0, layout.push.as_slice(), push_layout, push_fw, weights, beta, point, tree_values[0], layout, &mut forms,
        Ghost(sl.push), Ghost(forms0), Ghost(sl),
    );
    totals.push(t_push);
    let ghost (forms2, _tot1) = spec_accumulate_side(forms1, 1, sl.pull, pull_layout.spec_view(), pull_fw@, weights@, beta, point@, tree_values@[1]);
    let t_pull = process_bus_side(
        1, layout.pull.as_slice(), pull_layout, pull_fw, weights, beta, point, tree_values[1], layout, &mut forms,
        Ghost(sl.pull), Ghost(forms1), Ghost(sl),
    );
    totals.push(t_pull);
    let empty_e: [E; 0] = [];
    let count_w: [E; 1] = [E::ONE];
    proof {
        assert(empty_e@ =~= Seq::<E>::empty());
        assert(count_w@ =~= seq![e_one()]);
    }
    let t_count = process_bus_side(
        2, layout.count.as_slice(), count_layout, empty_e.as_slice(), count_w.as_slice(), E::ZERO, point, tree_values[2], layout, &mut forms,
        Ghost(sl.count), Ghost(forms2), Ghost(sl),
    );
    totals.push(t_count);
    proof {
        assert(totals@ =~= seq![t_push, t_pull, t_count]);
    }
    (forms, totals)
}

/// The bus verifier: fingerprint `(weights, beta)`, batched GKR, framework columns at `zeta`,
/// bytecode share sumcheck, and per-table symbolic form assembly.
#[verifier::rlimit(20)]
pub fn verify_bus_balance(
    layout: &Layout,
    transcript: &mut Transcript,
    Ghost(sl): Ghost<SpecLayout>,
) -> (res: Result<BusResult, VerifierError>)
    requires
        layout.wf(),
        layout_matches_spec(*layout, sl),
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().wf(layout)
        ),
        old(transcript).checked ==> (
            match spec_verify_bus_balance(sl, old(transcript).spec_state()) {
                None => res is Err,
                Some((sbr, exp_st)) =>
                    res is Ok &&
                    bus_result_matches_spec(res.unwrap(), sbr) &&
                    final(transcript).spec_state() == exp_st,
            }
        ),
{
    proof {
        reveal(spec_verify_bus_balance);
    }
    let (push_layout, pull_layout, count_layout) = build_bus_layouts(layout, Ghost(sl));
    require(
        push_layout.depth < 64 && pull_layout.depth <= push_layout.depth && count_layout.depth <= push_layout.depth,
        VerifierError::AnnouncedTableSizes,
    )?;

    transcript.grind_check(bus_grinding_bits(push_layout.depth))?;
    let weights = transcript.samples(16); // 1 << BUS_BITS
    proof {
        reveal_with_fuel(pow2, 5);
        assert(pow2(BUS_BITS as nat) == 16);
    }
    let beta = transcript.sample();
    let (count_root, point, tree_values) = verify_gkr_grand_products(push_layout.depth, transcript)?;
    if transcript.checked() {
        require(!count_root.eq_e(E::ZERO), VerifierError::BusCountZero)?;
    }

    let heights_fit = check_heights_fit(layout.table_log_heights.as_slice(), point.len());
    require(heights_fit, VerifierError::AnnouncedTableSizes)?;

    let memory_low = clone_e_prefix(point.as_slice(), layout.log_memory);
    let bytecode_low = clone_e_prefix(point.as_slice(), layout.log_bytecode);
    let memory = transcript.next_scalars(2)?;
    let memory_final = transcript.next_scalar()?;
    let bytecode_final = transcript.next_scalar()?;

    let mut claims: Vec<ColumnClaim> = Vec::new();
    claims.push(ColumnClaim { column: MEMORY_0, point: clone_e_prefix(memory_low.as_slice(), layout.log_memory), value: memory[0] });
    claims.push(ColumnClaim { column: MEMORY_1, point: clone_e_prefix(memory_low.as_slice(), layout.log_memory), value: memory[1] });
    claims.push(ColumnClaim { column: MEMORY_FINAL_COUNTERS, point: clone_e_prefix(memory_low.as_slice(), layout.log_memory), value: memory_final });
    claims.push(ColumnClaim { column: BYTECODE_FINAL_COUNTERS, point: clone_e_prefix(bytecode_low.as_slice(), layout.log_bytecode), value: bytecode_final });

    let (bytecode_share, bytecode_point, bytecode_value) =
        verify_bytecode_share_sumcheck(transcript, weights.as_slice(), bytecode_low.as_slice())?;

    let (push_fw, pull_fw) = build_bus_fingerprints(
        weights.as_slice(),
        memory.as_slice(),
        memory_low.as_slice(),
        bytecode_low.as_slice(),
        bytecode_share,
        layout.log_bytecode,
        memory_final,
        bytecode_final,
    );

    let (forms, totals) = accumulate_all_bus_sides(
        layout,
        &push_layout,
        &pull_layout,
        &count_layout,
        push_fw.as_slice(),
        pull_fw.as_slice(),
        weights.as_slice(),
        beta,
        point.as_slice(),
        tree_values.as_slice(),
        Ghost(sl),
    );

    proof {
        assert(claims@[0].point@ =~= memory_low@);
        assert(claims@[1].point@ =~= memory_low@);
        assert(claims@[2].point@ =~= memory_low@);
        assert(claims@[3].point@ =~= bytecode_low@);
        if old(transcript).checked {
            let sbr = spec_verify_bus_balance(sl, old(transcript).spec_state()).unwrap().0;
            assert forall|i: int| 0 <= i < claims@.len() implies claims@[i].spec_view() == sbr.claims[i] by {
                if i == 0 {
                    assert(claims@[0].spec_view() == sbr.claims[0]);
                } else if i == 1 {
                    assert(claims@[1].spec_view() == sbr.claims[1]);
                } else if i == 2 {
                    assert(claims@[2].spec_view() == sbr.claims[2]);
                } else {
                    assert(i == 3);
                    assert(claims@[3].spec_view() == sbr.claims[3]);
                }
            };
        }
    }
    Ok(BusResult {
        claims,
        bytecode_point,
        bytecode_value,
        point,
        forms,
        totals,
    })
}

fn compute_table_weights(
    table_log_heights: &[usize],
    equality_point: &[E],
    point: &[E],
) -> (weights: Vec<E>)
    requires
        table_log_heights.len() == N_TABLES,
        point.len() <= equality_point.len(),
    ensures
        weights.len() == N_TABLES,
        forall|ti: int| 0 <= ti < N_TABLES ==>
            weights@[ti] == spec_table_weight_at(table_log_heights@[ti] as nat, equality_point@, point@),
{
    let n_rounds = point.len();
    let mut weights: Vec<E> = Vec::new();
    let mut wi: usize = 0;
    while wi < N_TABLES
        invariant
            0 <= wi <= N_TABLES,
            weights.len() == wi,
            forall|ti: int| 0 <= ti < wi ==> weights@[ti] == e_one(),
        decreases N_TABLES - wi,
    {
        weights.push(E::ONE);
        wi = wi + 1;
    }
    let mut var: usize = 0;
    while var < n_rounds
        invariant
            0 <= var <= n_rounds == point.len() <= equality_point.len(),
            table_log_heights.len() == N_TABLES,
            weights.len() == N_TABLES,
            forall|ti: int| 0 <= ti < N_TABLES ==>
                weights@[ti] == spec_table_weight_at(table_log_heights@[ti] as nat, equality_point@, point@.subrange(0, var as int)),
        decreases n_rounds - var,
    {
        let ch = point[var];
        let equality = E::ONE.add_e(equality_point[var]).add_e(ch);
        let ghost w_before = weights@;
        let mut ti: usize = 0;
        while ti < N_TABLES
            invariant
                0 <= ti <= N_TABLES,
                var < n_rounds == point.len() <= equality_point.len(),
                table_log_heights.len() == N_TABLES,
                weights.len() == N_TABLES,
                w_before.len() == N_TABLES,
                ch == point@[var as int],
                equality == e_add_spec(e_add_spec(e_one(), equality_point@[var as int]), ch),
                forall|k: int| 0 <= k < N_TABLES ==> w_before[k] == spec_table_weight_at(table_log_heights@[k] as nat, equality_point@, point@.subrange(0, var as int)),
                forall|k: int| ti <= k < N_TABLES ==> weights@[k] == w_before[k],
                forall|k: int| 0 <= k < ti ==> weights@[k] == spec_table_weight_at(table_log_heights@[k] as nat, equality_point@, point@.subrange(0, (var + 1) as int)),
            decreases N_TABLES - ti,
        {
            let factor = if table_log_heights[ti] > var { equality } else { ch };
            let cur = weights[ti];
            weights.set(ti, cur.mul_e(factor));
            proof {
                let p_next = point@.subrange(0, (var + 1) as int);
                assert(p_next.subrange(0, var as int) =~= point@.subrange(0, var as int));
                assert(p_next[var as int] == ch);
                assert(cur == w_before[ti as int]);
                assert(weights@[ti as int] == spec_table_weight_at(table_log_heights@[ti as int] as nat, equality_point@, p_next));
            }
            ti = ti + 1;
        }
        var = var + 1;
    }
    proof {
        assert(point@.subrange(0, n_rounds as int) =~= point@);
    }
    weights
}

fn read_table_rows(
    tables: &[Table],
    table_log_heights: &[usize],
    point: &[E],
    transcript: &mut Transcript,
    Ghost(spec_bus_forms): Ghost<Seq<Seq<SpecForm>>>,
    Ghost(constraint_powers): Ghost<Seq<E>>,
    Ghost(form_powers): Ghost<Seq<E>>,
    Ghost(equality_point): Ghost<Seq<E>>,
) -> (res: Result<Vec<(Vec<E>, Vec<E>)>, VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        tables.len() == N_TABLES,
        table_log_heights.len() == N_TABLES,
        constraint_powers.len() == 2,
        form_powers.len() == N_TREES,
        forall|i: int| 0 <= i < N_TABLES ==> (
            tables@[i].wf() &&
            tables@[i].opcode == i &&
            table_log_heights@[i] <= point.len()
        ),
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().len() == N_TABLES &&
            forall|i: int| 0 <= i < N_TABLES ==> (
                res.unwrap()@[i].0@ == point@.subrange(0, table_log_heights@[i] as int) &&
                res.unwrap()@[i].1.len() == tables@[i].width
            )
        ),
        old(transcript).checked ==> ({
            let h_n = Seq::new(N_TABLES as nat, |i: int| table_log_heights@[i] as nat);
            match spec_table_terms(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point@, 0, 0, e_zero(), old(transcript).spec_state()) {
                None => res is Err,
                Some((_fin, exp_rows, exp_st)) =>
                    res is Ok &&
                    final(transcript).spec_state() == exp_st &&
                    exp_rows.len() == N_TABLES &&
                    forall|i: int| 0 <= i < N_TABLES ==> (
                        res.unwrap()@[i].0@ == exp_rows[i].0 &&
                        res.unwrap()@[i].1@ == exp_rows[i].1
                    ),
            }
        }),
{
    let ghost h_n = Seq::new(N_TABLES as nat, |i: int| table_log_heights@[i] as nat);
    let mut rows: Vec<(Vec<E>, Vec<E>)> = Vec::new();
    let ghost mut cur_acc = e_zero();
    let ghost mut cur_cursor: nat = 0;
    let mut ti: usize = 0;
    while ti < N_TABLES
        invariant
            0 <= ti <= N_TABLES,
            tables.len() == N_TABLES,
            table_log_heights.len() == N_TABLES,
            h_n == Seq::new(N_TABLES as nat, |i: int| table_log_heights@[i] as nat),
            transcript.wf(),
            transcript.checked == old(transcript).checked,
            transcript.proof == old(transcript).proof,
            transcript.sponge.ground is None,
            forall|k: int| 0 <= k < N_TABLES ==> (
                tables@[k].wf() &&
                tables@[k].opcode == k &&
                table_log_heights@[k] <= point.len()
            ),
            rows.len() == ti,
            forall|k: int| 0 <= k < ti ==> (
                rows@[k].0@ == point@.subrange(0, table_log_heights@[k] as int) &&
                rows@[k].1.len() == tables@[k].width
            ),
            old(transcript).checked ==> (
                match spec_table_terms(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point@, ti as nat, cur_cursor, cur_acc, transcript.spec_state()) {
                    None => spec_table_terms(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point@, 0, 0, e_zero(), old(transcript).spec_state()) is None,
                    Some((fin, tail, end_st)) =>
                        spec_table_terms(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point@, 0, 0, e_zero(), old(transcript).spec_state())
                            == Some((fin, Seq::new(ti as nat, |k: int| (rows@[k].0@, rows@[k].1@)) + tail, end_st)),
                }
            ),
        decreases N_TABLES - ti,
    {
        let h = table_log_heights[ti];
        let pt = clone_e_prefix(point, h);
        let w = tables[ti].width();
        proof {
            assert(w as nat == spec_table_width(ti as nat));
        }
        let ghost st_before = transcript.spec_state();
        let ev_res = transcript.next_scalars(w);
        let evals = match ev_res {
            Ok(ev) => ev,
            Err(e) => {
                proof {
                    if old(transcript).checked {
                        assert(spec_read_scalars(st_before, w as nat) is None);
                        assert(spec_table_terms(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point@, ti as nat, cur_cursor, cur_acc, st_before) is None);
                    }
                }
                return Err(e);
            }
        };
        let ghost old_rows = rows@;
        rows.push((pt, evals));
        proof {
            if old(transcript).checked {
                let nc = spec_table_n_constraints(ti as nat);
                let c_vals = spec_table_constraints(ti as nat, evals@);
                let c_pows = constraint_powers.subrange(cur_cursor as int, (cur_cursor + nc) as int);
                let summand = dot_spec(c_pows, c_vals);
                let f_evals = Seq::new(N_TREES as nat, |s: int| spec_form_eval(spec_bus_forms[ti as int][s], evals@));
                let tw = spec_table_weight_at(h_n[ti as int], equality_point, point@);
                let next_acc = e_add_spec(cur_acc, e_mul_spec(tw, e_add_spec(summand, dot_spec(form_powers, f_evals))));
                let next_cursor = cur_cursor + nc;
                match spec_table_terms(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point@, (ti + 1) as nat, next_cursor, next_acc, transcript.spec_state()) {
                    None => {}
                    Some((fin, tail, end_st)) => {
                        let old_seq = Seq::new(ti as nat, |k: int| (old_rows[k].0@, old_rows[k].1@));
                        let new_seq = Seq::new((ti + 1) as nat, |k: int| (rows@[k].0@, rows@[k].1@));
                        assert(old_seq + (seq![(pt@, evals@)] + tail) =~= new_seq + tail);
                    }
                }
                cur_acc = next_acc;
                cur_cursor = next_cursor;
            }
        }
        ti = ti + 1;
    }
    proof {
        if old(transcript).checked {
            let final_seq = Seq::new(N_TABLES as nat, |k: int| (rows@[k].0@, rows@[k].1@));
            assert(final_seq + Seq::<(Seq<E>, Seq<E>)>::empty() =~= final_seq);
        }
    }
    Ok(rows)
}

proof fn lemma_spec_table_terms_fin(
    h_n: Seq<nat>,
    spec_bus_forms: Seq<Seq<SpecForm>>,
    constraint_powers: Seq<E>,
    form_powers: Seq<E>,
    equality_point: Seq<E>,
    point: Seq<E>,
    op: nat,
    cursor: nat,
    acc: E,
    st: SpecState,
    fin: E,
    rows: Seq<(Seq<E>, Seq<E>)>,
    st_end: SpecState,
)
    requires
        op <= N_TABLES,
        spec_table_terms(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point, op, cursor, acc, st)
            == Some((fin, rows, st_end)),
    ensures
        rows.len() == (N_TABLES as nat) - op,
        op == N_TABLES ==> fin == acc,
        op < N_TABLES ==> ({
            let evals = rows[0].1;
            let nc = spec_table_n_constraints(op);
            let c_vals = spec_table_constraints(op, evals);
            let c_pows = constraint_powers.subrange(cursor as int, (cursor + nc) as int);
            let summand = dot_spec(c_pows, c_vals);
            let f_evals = Seq::new(N_TREES as nat, |s: int| spec_form_eval(spec_bus_forms[op as int][s], evals));
            let tw = spec_table_weight_at(h_n[op as int], equality_point, point);
            let next_acc = e_add_spec(acc, e_mul_spec(tw, e_add_spec(summand, dot_spec(form_powers, f_evals))));
            exists|st1: SpecState| #[trigger] spec_table_terms(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point, op + 1, cursor + nc, next_acc, st1)
                == Some((fin, rows.subrange(1, rows.len() as int), st_end))
        }),
    decreases (N_TABLES as nat) - op,
{
    if op < N_TABLES {
        let w = spec_table_width(op);
        let (evals, st1) = spec_read_scalars(st, w).unwrap();
        let nc = spec_table_n_constraints(op);
        let c_vals = spec_table_constraints(op, evals);
        let c_pows = constraint_powers.subrange(cursor as int, (cursor + nc) as int);
        let summand = dot_spec(c_pows, c_vals);
        let f_evals = Seq::new(N_TREES as nat, |s: int| spec_form_eval(spec_bus_forms[op as int][s], evals));
        let tw = spec_table_weight_at(h_n[op as int], equality_point, point);
        let next_acc = e_add_spec(acc, e_mul_spec(tw, e_add_spec(summand, dot_spec(form_powers, f_evals))));
        let (fin2, tail, st2) = spec_table_terms(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point, op + 1, cursor + nc, next_acc, st1).unwrap();
        lemma_spec_table_terms_fin(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point, op + 1, cursor + nc, next_acc, st1, fin2, tail, st2);
        assert(rows == seq![(point.subrange(0, h_n[op as int] as int), evals)] + tail);
        assert(rows[0].1 == evals);
        assert(rows.subrange(1, rows.len() as int) =~= tail);
        assert(spec_table_terms(h_n, spec_bus_forms, constraint_powers, form_powers, equality_point, point, op + 1, cursor + nc, next_acc, st1)
            == Some((fin, rows.subrange(1, rows.len() as int), st_end)));
    }
}

fn check_table_terminal(
    tables: &[Table],
    table_log_heights: &[usize],
    rows: &[(Vec<E>, Vec<E>)],
    bus_forms: &[Vec<Form>],
    weights: &[E],
    constraint_powers: &[E],
    form_powers: &[E],
    claim: E,
    Ghost(spec_bus_forms): Ghost<Seq<Seq<SpecForm>>>,
    Ghost(equality_point): Ghost<Seq<E>>,
    Ghost(point): Ghost<Seq<E>>,
    Ghost(st_rows): Ghost<SpecState>,
    Ghost(spec_fin): Ghost<E>,
    Ghost(spec_end_st): Ghost<SpecState>,
) -> (res: Result<(), VerifierError>)
    requires
        tables.len() == N_TABLES,
        table_log_heights.len() == N_TABLES,
        rows.len() == N_TABLES,
        bus_forms.len() == N_TABLES,
        weights.len() == N_TABLES,
        constraint_powers.len() == 2,
        form_powers.len() == N_TREES,
        forms_grid_equiv(bus_forms@, spec_bus_forms),
        forall|k: int| 0 <= k < N_TABLES ==> (
            (#[trigger] tables@[k]).wf() &&
            tables@[k].opcode == k &&
            rows@[k].1.len() == tables@[k].width &&
            weights@[k] == spec_table_weight_at(table_log_heights@[k] as nat, equality_point, point) &&
            bus_forms@[k].len() == N_TREES &&
            forall|s: int| 0 <= s < N_TREES ==> bus_forms@[k]@[s].wf(TABLE_WIDTHS[k])
        ),
        spec_table_terms(
            Seq::new(N_TABLES as nat, |i: int| table_log_heights@[i] as nat),
            spec_bus_forms,
            constraint_powers@,
            form_powers@,
            equality_point,
            point,
            0,
            0,
            e_zero(),
            st_rows,
        ) == Some((spec_fin, Seq::new(N_TABLES as nat, |k: int| (rows@[k].0@, rows@[k].1@)), spec_end_st)),
    ensures
        res is Ok <==> spec_fin == claim,
{
    let ghost h_n = Seq::new(N_TABLES as nat, |i: int| table_log_heights@[i] as nat);
    let ghost all_rows = Seq::new(N_TABLES as nat, |k: int| (rows@[k].0@, rows@[k].1@));
    let mut terminal = E::ZERO;
    let mut cursor: usize = 0;
    let ghost mut cur_st: SpecState = st_rows;
    let mut idx: usize = 0;
    while idx < N_TABLES
        invariant
            0 <= idx <= N_TABLES,
            tables.len() == N_TABLES,
            table_log_heights.len() == N_TABLES,
            h_n == Seq::new(N_TABLES as nat, |i: int| table_log_heights@[i] as nat),
            all_rows == Seq::new(N_TABLES as nat, |k: int| (rows@[k].0@, rows@[k].1@)),
            rows.len() == N_TABLES,
            bus_forms.len() == N_TABLES,
            weights.len() == N_TABLES,
            constraint_powers.len() == 2,
            form_powers.len() == N_TREES,
            forms_grid_equiv(bus_forms@, spec_bus_forms),
            cursor == (if idx <= 4 { 0usize } else { 2usize }),
            forall|k: int| 0 <= k < N_TABLES ==> (
                (#[trigger] tables@[k]).wf() &&
                tables@[k].opcode == k &&
                rows@[k].1.len() == tables@[k].width &&
                weights@[k] == spec_table_weight_at(table_log_heights@[k] as nat, equality_point, point) &&
                bus_forms@[k].len() == N_TREES &&
                forall|s: int| 0 <= s < N_TREES ==> bus_forms@[k]@[s].wf(TABLE_WIDTHS[k])
            ),
            spec_table_terms(
                h_n, spec_bus_forms, constraint_powers@, form_powers@, equality_point, point,
                idx as nat, cursor as nat, terminal, cur_st,
            ) == Some((spec_fin, all_rows.subrange(idx as int, N_TABLES as int), spec_end_st)),
        decreases N_TABLES - idx,
    {
        let table = &tables[idx];
        let evals = &rows[idx].1;
        let nc = table.n_constraints();
        let cvals = table.eval_constraints(evals.as_slice());
        let mut summand = E::ZERO;
        let mut ci: usize = 0;
        while ci < nc
            invariant
                0 <= ci <= nc == cvals.len(),
                cursor + nc <= constraint_powers.len(),
                summand == dot_spec(
                    constraint_powers@.subrange(cursor as int, (cursor + ci) as int),
                    cvals@.subrange(0, ci as int),
                ),
            decreases nc - ci,
        {
            summand = summand.add_e(constraint_powers[cursor + ci].mul_e(cvals[ci]));
            proof {
                let p_next = constraint_powers@.subrange(cursor as int, (cursor + ci + 1) as int);
                let v_next = cvals@.subrange(0, (ci + 1) as int);
                assert(p_next.drop_last() =~= constraint_powers@.subrange(cursor as int, (cursor + ci) as int));
                assert(v_next.drop_last() =~= cvals@.subrange(0, ci as int));
            }
            ci = ci + 1;
        }
        proof {
            assert(cvals@.subrange(0, nc as int) =~= cvals@);
        }
        let mut form_vals: Vec<E> = Vec::new();
        let mut fi: usize = 0;
        while fi < N_TREES
            invariant
                0 <= fi <= N_TREES,
                idx < N_TABLES,
                bus_forms.len() == N_TABLES,
                forms_grid_equiv(bus_forms@, spec_bus_forms),
                evals.len() == TABLE_WIDTHS[idx as int],
                bus_forms@[idx as int].len() == N_TREES,
                forall|s: int| 0 <= s < N_TREES ==> bus_forms@[idx as int]@[s].wf(TABLE_WIDTHS[idx as int]),
                form_vals.len() == fi,
                forall|s: int| 0 <= s < fi ==> form_vals@[s] == spec_form_eval(spec_bus_forms[idx as int][s], evals@),
            decreases N_TREES - fi,
        {
            let ev_f = bus_forms[idx][fi].evaluate(evals.as_slice());
            proof {
                assert(form_equiv(bus_forms@[idx as int]@[fi as int], spec_bus_forms[idx as int][fi as int], TABLE_WIDTHS[idx as int] as nat));
            }
            form_vals.push(ev_f);
            fi = fi + 1;
        }
        let ghost f_evals_spec = Seq::new(N_TREES as nat, |s: int| spec_form_eval(spec_bus_forms[idx as int][s], evals@));
        let next_terminal = terminal.add_e(weights[idx].mul_e(summand.add_e(dot(form_powers, form_vals.as_slice()))));
        proof {
            assert(form_vals@ =~= f_evals_spec);
            assert(nc as nat == spec_table_n_constraints(idx as nat));
            assert(all_rows.subrange(idx as int, N_TABLES as int)[0].1 == evals@);
            lemma_spec_table_terms_fin(
                h_n, spec_bus_forms, constraint_powers@, form_powers@, equality_point, point,
                idx as nat, cursor as nat, terminal, cur_st, spec_fin, all_rows.subrange(idx as int, N_TABLES as int), spec_end_st,
            );
            assert(all_rows.subrange(idx as int, N_TABLES as int).subrange(1, (N_TABLES - idx) as int) =~= all_rows.subrange((idx + 1) as int, N_TABLES as int));
            let st1 = choose|s1: SpecState| #[trigger] spec_table_terms(
                h_n, spec_bus_forms, constraint_powers@, form_powers@, equality_point, point,
                (idx + 1) as nat, (cursor + nc) as nat, next_terminal, s1,
            ) == Some((spec_fin, all_rows.subrange((idx + 1) as int, N_TABLES as int), spec_end_st));
            cur_st = st1;
        }
        terminal = next_terminal;
        cursor = cursor + nc;
        idx = idx + 1;
    }
    proof {
        lemma_spec_table_terms_fin(
            h_n, spec_bus_forms, constraint_powers@, form_powers@, equality_point, point,
            N_TABLES as nat, cursor as nat, terminal, cur_st, spec_fin, all_rows.subrange(N_TABLES as int, N_TABLES as int), spec_end_st,
        );
    }
    require(terminal.eq_e(claim), VerifierError::TableSumcheckTerminal)
}

/// One batched (back-loaded) table sumcheck over all six instruction tables.
pub fn table_sumcheck(
    tables: &[Table],
    table_log_heights: &[usize],
    bus_forms: &[Vec<Form>],
    constraint_powers: &[E],
    form_powers: &[E],
    equality_point: &[E],
    target: E,
    transcript: &mut Transcript,
    Ghost(spec_bus_forms): Ghost<Seq<Seq<SpecForm>>>,
) -> (res: Result<Vec<(Vec<E>, Vec<E>)>, VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        tables.len() == N_TABLES,
        table_log_heights.len() == N_TABLES,
        bus_forms.len() == N_TABLES,
        constraint_powers.len() == 2, // only OP_JUMP has 2 constraints
        form_powers.len() == N_TREES,
        old(transcript).checked ==> forms_grid_equiv(bus_forms@, spec_bus_forms),
        forall|i: int| 0 <= i < N_TABLES ==> (
            tables@[i].wf() &&
            tables@[i].opcode == i &&
            table_log_heights@[i] <= equality_point.len() &&
            bus_forms@[i].len() == N_TREES &&
            forall|s: int| 0 <= s < N_TREES ==> bus_forms@[i]@[s].wf(TABLE_WIDTHS[i])
        ),
    ensures
        final(transcript).wf(),
        final(transcript).checked == old(transcript).checked,
        final(transcript).proof == old(transcript).proof,
        res is Ok ==> (
            final(transcript).sponge.ground is None &&
            res.unwrap().len() == N_TABLES &&
            forall|i: int| 0 <= i < N_TABLES ==> (
                res.unwrap()@[i].0.len() == table_log_heights@[i] &&
                res.unwrap()@[i].1.len() == tables@[i].width
            )
        ),
        old(transcript).checked ==> ({
            let h_n = Seq::new(N_TABLES as nat, |i: int| table_log_heights@[i] as nat);
            match spec_table_sumcheck(h_n, spec_bus_forms, constraint_powers@, form_powers@, equality_point@, target, old(transcript).spec_state()) {
                None => res is Err,
                Some((exp_rows, exp_st)) =>
                    res is Ok &&
                    final(transcript).spec_state() == exp_st &&
                    exp_rows.len() == N_TABLES &&
                    forall|i: int| 0 <= i < N_TABLES ==> (
                        res.unwrap()@[i].0@ == exp_rows[i].0 &&
                        res.unwrap()@[i].1@ == exp_rows[i].1
                    ),
            }
        }),
{
    proof { reveal(spec_table_sumcheck); }
    let ghost h_n = Seq::new(N_TABLES as nat, |i: int| table_log_heights@[i] as nat);
    let mut n_rounds: usize = 0;
    let mut mi: usize = 0;
    while mi < N_TABLES
        invariant
            0 <= mi <= N_TABLES,
            table_log_heights.len() == N_TABLES,
            h_n == Seq::new(N_TABLES as nat, |i: int| table_log_heights@[i] as nat),
            forall|k: int| 0 <= k < N_TABLES ==> table_log_heights@[k] <= equality_point.len(),
            n_rounds <= equality_point.len(),
            n_rounds as nat == spec_max_nat(h_n.subrange(0, mi as int)),
            forall|k: int| 0 <= k < mi ==> table_log_heights@[k] <= n_rounds,
        decreases N_TABLES - mi,
    {
        if table_log_heights[mi] > n_rounds {
            n_rounds = table_log_heights[mi];
        }
        proof {
            let s_next = h_n.subrange(0, (mi + 1) as int);
            assert(s_next.subrange(0, mi as int) =~= h_n.subrange(0, mi as int));
        }
        mi = mi + 1;
    }
    proof {
        assert(h_n.subrange(0, N_TABLES as int) =~= h_n);
    }

    let mut round_eqs: Vec<Option<E>> = Vec::new();
    let mut ri: usize = 0;
    while ri < n_rounds
        invariant
            0 <= ri <= n_rounds,
            round_eqs.len() == ri,
            forall|k: int| 0 <= k < ri ==> round_eqs@[k] is None,
        decreases n_rounds - ri,
    {
        round_eqs.push(None);
        ri = ri + 1;
    }
    proof {
        assert(round_eqs@ =~= Seq::new(n_rounds as nat, |_i: int| None::<E>));
    }
    let (challenges, claim) = sumcheck(transcript, target, 4, round_eqs.as_slice())?;

    // Reverse `challenges` into `point`.
    let mut point: Vec<E> = Vec::new();
    let mut rev_i: usize = 0;
    while rev_i < n_rounds
        invariant
            0 <= rev_i <= n_rounds == challenges.len(),
            point.len() == rev_i,
            forall|k: int| 0 <= k < rev_i ==> point@[k] == challenges@[(n_rounds - 1 - k) as int],
        decreases n_rounds - rev_i,
    {
        point.push(challenges[n_rounds - 1 - rev_i]);
        rev_i = rev_i + 1;
    }
    proof {
        assert(point@ =~= Seq::new(challenges@.len(), |i: int| challenges@[challenges@.len() - 1 - i]));
    }

    let weights = compute_table_weights(table_log_heights, equality_point, point.as_slice());
    let ghost st_rows = transcript.spec_state();
    let rows = read_table_rows(
        tables,
        table_log_heights,
        point.as_slice(),
        transcript,
        Ghost(spec_bus_forms),
        Ghost(constraint_powers@),
        Ghost(form_powers@),
        Ghost(equality_point@),
    )?;

    if transcript.checked() {
        let ghost (spec_fin, _spec_rows, spec_end_st) = spec_table_terms(
            h_n, spec_bus_forms, constraint_powers@, form_powers@, equality_point@, point@, 0, 0, e_zero(), st_rows,
        ).unwrap();
        proof {
            assert(_spec_rows =~= Seq::new(N_TABLES as nat, |k: int| (rows@[k].0@, rows@[k].1@)));
        }
        check_table_terminal(
            tables,
            table_log_heights,
            rows.as_slice(),
            bus_forms,
            weights.as_slice(),
            constraint_powers,
            form_powers,
            claim,
            Ghost(spec_bus_forms),
            Ghost(equality_point@),
            Ghost(point@),
            Ghost(st_rows),
            Ghost(spec_fin),
            Ghost(spec_end_st),
        )?;
    }

    Ok(rows)
}

} // verus!
