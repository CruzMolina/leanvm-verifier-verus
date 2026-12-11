//! Verified bus balance (batched 3-tree GKR grand product + framework/padding decomposition)
//! and back-loaded table sumcheck across all 6 instruction tables.
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/bus.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::error::{VerifierError, require};
use crate::field::{E, pow2};
use crate::layout::{
    BUS_BITS, BYTECODE_FINAL_COUNTERS, BusBlock, Form, KECCAK_MIN_STEPS_LOG, Layout,
    MAX_LOG_BYTECODE, MAX_LOG_MEMORY, MAX_TABLE_LOG, MEMORY_0, MEMORY_1, MEMORY_FINAL_COUNTERS,
    N_TABLES, SEP_BYTECODE, SEP_MEM, SEP_STATE, TABLE_WIDTHS, TOTAL_COLUMNS, Table, constant, gpow,
};
use crate::multilinear::{
    Placement, dot, eq_kernel, index_mle, lemma_pow2_mono, lemma_pow2_pos, lemma_pow2_u64_shift,
    multilinear_eval, padding_weight, poly_eval, stack_offsets,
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
{
    grinding_bits(1u128 << (mu as u128))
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
{
    let shared = transcript.next_scalar()?;
    let count = transcript.next_scalar()?;
    let mut values: Vec<E> = Vec::new();
    values.push(shared);
    values.push(shared);
    values.push(count);
    let mut point: Vec<E> = Vec::new();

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
        decreases layer,
    {
        let step: usize = if layer % 2 == 1 { 1 } else { 2 };
        let child_len: usize = if step == 1 { 2 } else { 4 };
        transcript.grind_check(grinding_bits((N_TREES - 1) as u128))?;
        let combiner = transcript.sample();
        let claim = poly_eval(values.as_slice(), combiner);

        let mut equalities: Vec<Option<E>> = Vec::new();
        let mut ei: usize = 0;
        while ei < point.len()
            invariant
                0 <= ei <= point.len(),
                equalities.len() == ei,
            decreases point.len() - ei,
        {
            equalities.push(Some(point[ei]));
            ei = ei + 1;
        }
        let (x, sc_claim) = sumcheck(transcript, claim, child_len + 1, equalities.as_slice())?;

        let mut children: Vec<Vec<E>> = Vec::new();
        let mut ti: usize = 0;
        while ti < N_TREES
            invariant
                0 <= ti <= N_TREES,
                transcript.wf(),
                transcript.checked == old(transcript).checked,
                transcript.proof == old(transcript).proof,
                transcript.sponge.ground is None,
                children.len() == ti,
                forall|k: int| 0 <= k < ti ==> children@[k].len() == child_len,
            decreases N_TREES - ti,
        {
            let ch = transcript.next_scalars(child_len)?;
            children.push(ch);
            ti = ti + 1;
        }
        if transcript.checked() {
            let mut products: Vec<E> = Vec::new();
            let mut pi: usize = 0;
            while pi < N_TREES
                invariant
                    0 <= pi <= N_TREES,
                    children.len() == N_TREES,
                    forall|k: int| 0 <= k < N_TREES ==> children@[k].len() == child_len,
                    products.len() == pi,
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
                    decreases child_len - ci,
                {
                    prod = prod.mul_e(children[pi][ci]);
                    ci = ci + 1;
                }
                products.push(prod);
                pi = pi + 1;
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
                y.len() == step,
                forall|k: int| 0 <= k < N_TREES ==> children@[k].len() == child_len,
                next_values.len() == vi,
            decreases N_TREES - vi,
        {
            let ev = multilinear_eval(children[vi].as_slice(), y.as_slice())?;
            next_values.push(ev);
            vi = vi + 1;
        }
        values = next_values;
        let mut next_point: Vec<E> = Vec::new();
        let mut yi: usize = 0;
        while yi < y.len()
            invariant
                0 <= yi <= y.len(),
                next_point.len() == yi,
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
            decreases x.len() - xi,
        {
            next_point.push(x[xi]);
            xi = xi + 1;
        }
        point = next_point;
        layer = layer - step;
    }

    Ok((count, point, values))
}

struct BusLayout {
    depth: usize,
    framework: Vec<Placement>,
    tables: Vec<Placement>,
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

fn bus_layout(framework_rows: &[usize], blocks: &[BusBlock], Ghost(heights): Ghost<Seq<usize>>) -> (out: BusLayout)
    requires
        framework_rows.len() <= 3,
        blocks.len() <= 60,
        framework_rows.len() + blocks.len() >= 2,
        heights.len() == N_TABLES,
        forall|i: int| 0 <= i < framework_rows@.len() ==> framework_rows@[i] <= MAX_TABLE_LOG,
        forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].wf(heights),
    ensures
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

    let (offsets, depth) = stack_offsets(sizes.as_slice());
    let mut framework: Vec<Placement> = Vec::new();
    let mut i1: usize = 0;
    while i1 < framework_rows.len()
        invariant
            0 <= i1 <= framework_rows.len() <= sizes.len(),
            offsets.len() == sizes.len(),
            forall|k: int| 0 <= k < framework_rows@.len() ==> sizes@[k] == framework_rows@[k] && sizes@[k] <= depth,
            framework.len() == i1,
            forall|k: int| 0 <= k < i1 ==> framework@[k].variables == framework_rows@[k] && framework@[k].variables <= depth,
        decreases framework_rows.len() - i1,
    {
        proof {
            assert(sizes@[i1 as int] == framework_rows@[i1 as int] && sizes@[i1 as int] <= depth);
        }
        framework.push(Placement { variables: sizes[i1], index: offsets[i1] });
        i1 = i1 + 1;
    }
    let mut tables: Vec<Placement> = Vec::new();
    let mut i2: usize = 0;
    while i2 < blocks.len()
        invariant
            0 <= i2 <= blocks.len(),
            sizes.len() == framework_rows.len() + blocks.len(),
            offsets.len() == sizes.len(),
            forall|k: int| 0 <= k < blocks@.len() ==> sizes@[framework_rows@.len() + k] == blocks@[k].log_rows && sizes@[framework_rows@.len() + k] <= depth,
            tables.len() == i2,
            forall|k: int| 0 <= k < i2 ==> tables@[k].variables == blocks@[k].log_rows && tables@[k].variables <= depth,
        decreases blocks.len() - i2,
    {
        let idx = framework_rows.len() + i2;
        proof {
            assert(0 <= idx && idx < sizes.len());
            assert(sizes@[framework_rows@.len() + i2 as int] == blocks@[i2 as int].log_rows);
            assert(sizes@[idx as int] <= depth);
        }
        tables.push(Placement { variables: sizes[idx], index: offsets[idx] });
        i2 = i2 + 1;
    }
    BusLayout { depth, framework, tables }
}

pub struct ColumnClaim {
    pub column: usize,
    pub point: Vec<E>,
    pub value: E,
}

impl ColumnClaim {
    pub open spec fn wf(&self, layout: &Layout) -> bool {
        self.column < TOTAL_COLUMNS &&
        (layout.placements@[self.column as int] is Some ==>
            self.point.len() == layout.placements@[self.column as int].unwrap().variables)
    }

    pub fn on_stack(&self, layout: &Layout) -> (out: Option<StackClaim>)
        requires
            layout.wf(),
            self.wf(layout),
        ensures
            out is Some ==> out.unwrap().wf(layout.stack_log),
    {
        match layout.placements[self.column] {
            None => None,
            Some(p) => {
                let pt = p.stack_point(self.point.as_slice(), layout.stack_log);
                Some(StackClaim {
                    weight: StackClaimWeight::Eq { point: pt },
                    value: self.value,
                })
            }
        }
    }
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
) -> (total: E)
    requires
        side < N_TREES,
        layout.wf(),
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
    ensures
        final(forms).len() == N_TABLES,
        forall|t: int| 0 <= t < N_TABLES ==> (
            final(forms)@[t].len() == N_TREES &&
            forall|s: int| 0 <= s < N_TREES ==> final(forms)@[t]@[s].wf(TABLE_WIDTHS[t])
        ),
{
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
            framework_selectors.len() == fi,
            shifted.len() == fi,
        decreases side_layout.framework.len() - fi,
    {
        let s = side_layout.framework[fi].eq_above(point);
        framework_selectors.push(s);
        shifted.push(side_beta.add_e(framework_fps[fi]));
        sel_sum = sel_sum.add_e(s);
        fi = fi + 1;
    }
    let known = dot(framework_selectors.as_slice(), shifted.as_slice());

    let mut padding_rows = E::ZERO;
    let mut bi: usize = 0;
    while bi < blocks.len()
        invariant
            0 <= bi <= blocks.len() == side_layout.tables.len(),
            side < N_TREES,
            layout.wf(),
            point.len() < 64,
            side_layout.depth <= point.len(),
            forall|i: int| 0 <= i < side_layout.tables@.len() ==> side_layout.tables@[i].variables <= side_layout.depth,
            forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].wf(layout.table_log_heights@),
            forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].coordinates.len() <= side_weights.len(),
            forall|i: int| 0 <= i < blocks@.len() ==> blocks@[i].log_rows <= point.len(),
            forms.len() == N_TABLES,
            forall|t: int| 0 <= t < N_TABLES ==> (
                forms@[t].len() == N_TREES &&
                forall|s: int| 0 <= s < N_TREES ==> forms@[t]@[s].wf(TABLE_WIDTHS[t])
            ),
        decreases blocks.len() - bi,
    {
        let selector = side_layout.tables[bi].eq_above(point);
        sel_sum = sel_sum.add_e(selector);
        let block = &blocks[bi];
        let owner = block.owner;
        let mut block_form = constant(side_beta);
        let mut slot: usize = 0;
        while slot < block.coordinates.len()
            invariant
                0 <= slot <= block.coordinates.len() <= side_weights.len(),
                block.wf(layout.table_log_heights@),
                owner == block.owner,
                block_form.wf(TABLE_WIDTHS[owner as int]),
            decreases block.coordinates.len() - slot,
        {
            block_form.add_scaled(&block.coordinates[slot], side_weights[slot]);
            slot = slot + 1;
        }
        // Update `forms[owner][side]`:
        let mut row_forms = forms.remove(owner);
        let mut target_form = row_forms.remove(side);
        target_form.add_scaled(&block_form, selector);
        row_forms.insert(side, target_form);
        forms.insert(owner, row_forms);

        let pt_prefix = clone_e_prefix(point, block.log_rows);
        let pad_w = padding_weight(pt_prefix.as_slice(), block.rows);
        let pad_eval = block_form.evaluate(layout.tables[owner].padding.as_slice());
        padding_rows = padding_rows.add_e(selector.mul_e(pad_w).mul_e(pad_eval.add_e(E::ONE)));
        bi = bi + 1;
    }
    let ones_padding = sel_sum.add_e(E::ONE);
    tree_value.add_e(known).add_e(ones_padding).add_e(padding_rows)
}

/// The bus verifier: fingerprint `(weights, beta)`, batched GKR, framework columns at `zeta`,
/// bytecode share sumcheck, and per-table symbolic form assembly.
pub fn verify_bus_balance(layout: &Layout, transcript: &mut Transcript) -> (res: Result<BusResult, VerifierError>)
    requires
        layout.wf(),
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
{
    let fw_rows = framework_log_rows(layout.log_memory, layout.log_bytecode);
    let push_layout = bus_layout(fw_rows.as_slice(), layout.push.as_slice(), Ghost(layout.table_log_heights@));
    let pull_layout = bus_layout(fw_rows.as_slice(), layout.pull.as_slice(), Ghost(layout.table_log_heights@));
    let empty_fw: [usize; 0] = [];
    let count_layout = bus_layout(empty_fw.as_slice(), layout.count.as_slice(), Ghost(layout.table_log_heights@));
    require(
        push_layout.depth < 64 && pull_layout.depth <= push_layout.depth && count_layout.depth <= push_layout.depth,
        VerifierError::AnnouncedTableSizes,
    )?;

    transcript.grind_check(bus_grinding_bits(push_layout.depth))?;
    let weights = transcript.samples(16); // 1 << BUS_BITS
    let beta = transcript.sample();
    let (count_root, point, tree_values) = verify_gkr_grand_products(push_layout.depth, transcript)?;
    if transcript.checked() {
        require(!count_root.eq_e(E::ZERO), VerifierError::BusCountZero)?;
    }

    // Prove every table's `log_rows <= push_layout.depth`!
    // Notice `layout.push` contains flushes from EVERY table `0..6` (indices 0, 5, 10, 13, 18, 23):
    // We check explicitly for safety and Verus completeness!
    let mut heights_fit = true;
    let mut hi: usize = 0;
    while hi < N_TABLES
        invariant
            0 <= hi <= N_TABLES,
            layout.wf(),
            heights_fit ==> forall|t: int| 0 <= t < hi ==> layout.table_log_heights@[t] <= point.len(),
        decreases N_TABLES - hi,
    {
        if layout.table_log_heights[hi] > point.len() {
            heights_fit = false;
        }
        hi = hi + 1;
    }
    require(heights_fit, VerifierError::AnnouncedTableSizes)?;

    proof {
        assert(push_layout.framework@[1].variables == layout.log_memory && push_layout.framework@[1].variables <= push_layout.depth);
        assert(push_layout.framework@[2].variables == layout.log_bytecode && push_layout.framework@[2].variables <= push_layout.depth);
    }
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

    let memory_index = index_mle(memory_low.as_slice());
    let bytecode_index = index_mle(bytecode_low.as_slice());

    // Bytecode share sumcheck over `BUS_BITS = 4` slot variables.
    let bytecode_share = transcript.next_scalar()?;
    let slot_eqs: [Option<E>; BUS_BITS] = [None; BUS_BITS];
    let (slot_point, sc_claim) = sumcheck(transcript, bytecode_share, 3, slot_eqs.as_slice())?;
    let bytecode_value = transcript.next_scalar()?;
    let mut bytecode_point = clone_e_prefix(bytecode_low.as_slice(), layout.log_bytecode);
    let mut si: usize = 0;
    while si < slot_point.len()
        invariant
            0 <= si <= slot_point.len() == BUS_BITS,
            bytecode_point.len() == layout.log_bytecode + si,
        decreases slot_point.len() - si,
    {
        bytecode_point.push(slot_point[si]);
        si = si + 1;
    }
    if transcript.checked() {
        let slot_eq = eq_kernel(slot_point.as_slice());
        proof {
            lemma_pow2_u64_shift(BUS_BITS as nat);
            assert((1u64 << 4u64) == 16u64) by (bit_vector);
        }
        require(
            sc_claim.eq_e(dot(slot_eq.as_slice(), weights.as_slice()).mul_e(bytecode_value)),
            VerifierError::BytecodeShare,
        )?;
    }

    // Build framework fingerprints for push & pull.
    let w3 = clone_e_prefix(weights.as_slice(), 3);
    let w5 = clone_e_prefix(weights.as_slice(), 5);
    let mut push_fw: Vec<E> = Vec::new();
    let s_push: [E; 3] = [SEP_STATE, gpow(0), gpow(0)];
    let m_push: [E; 5] = [SEP_MEM, memory_index, E::ONE, memory[0], memory[1]];
    let b_push: [E; 3] = [SEP_BYTECODE, bytecode_index, E::ONE];
    push_fw.push(dot(w3.as_slice(), s_push.as_slice()));
    push_fw.push(dot(w5.as_slice(), m_push.as_slice()));
    push_fw.push(dot(w3.as_slice(), b_push.as_slice()).add_e(bytecode_share));

    proof {
        lemma_pow2_u64_shift(layout.log_bytecode as nat);
        lemma_pow2_pos(layout.log_bytecode as nat);
    }
    let final_pc = gpow((1u64 << (layout.log_bytecode as u64)) - 1u64);
    let mut pull_fw: Vec<E> = Vec::new();
    let s_pull: [E; 3] = [SEP_STATE, final_pc, gpow(0)];
    let m_pull: [E; 5] = [SEP_MEM, memory_index, memory_final, memory[0], memory[1]];
    let b_pull: [E; 3] = [SEP_BYTECODE, bytecode_index, bytecode_final];
    pull_fw.push(dot(w3.as_slice(), s_pull.as_slice()));
    pull_fw.push(dot(w5.as_slice(), m_pull.as_slice()));
    pull_fw.push(dot(w3.as_slice(), b_pull.as_slice()).add_e(bytecode_share));

    // Initialize `forms[N_TABLES][N_TREES] = Form::zero()`.
    let mut forms: Vec<Vec<Form>> = Vec::new();
    let mut t0: usize = 0;
    while t0 < N_TABLES
        invariant
            0 <= t0 <= N_TABLES,
            forms.len() == t0,
            forall|t: int| 0 <= t < t0 ==> (
                forms@[t].len() == N_TREES &&
                forall|s: int| 0 <= s < N_TREES ==> forms@[t]@[s].wf(TABLE_WIDTHS[t])
            ),
        decreases N_TABLES - t0,
    {
        let mut row: Vec<Form> = Vec::new();
        row.push(Form::zero());
        row.push(Form::zero());
        row.push(Form::zero());
        forms.push(row);
        t0 = t0 + 1;
    }

    let mut totals: Vec<E> = Vec::new();
    let t_push = process_bus_side(0, layout.push.as_slice(), &push_layout, push_fw.as_slice(), weights.as_slice(), beta, point.as_slice(), tree_values[0], layout, &mut forms);
    totals.push(t_push);
    let t_pull = process_bus_side(1, layout.pull.as_slice(), &pull_layout, pull_fw.as_slice(), weights.as_slice(), beta, point.as_slice(), tree_values[1], layout, &mut forms);
    totals.push(t_pull);
    let empty_e: [E; 0] = [];
    let count_w: [E; 1] = [E::ONE];
    let t_count = process_bus_side(2, layout.count.as_slice(), &count_layout, empty_e.as_slice(), count_w.as_slice(), E::ZERO, point.as_slice(), tree_values[2], layout, &mut forms);
    totals.push(t_count);

    Ok(BusResult {
        claims,
        bytecode_point,
        bytecode_value,
        point,
        forms,
        totals,
    })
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
) -> (res: Result<Vec<(Vec<E>, Vec<E>)>, VerifierError>)
    requires
        old(transcript).wf(),
        old(transcript).sponge.ground is None,
        tables.len() == N_TABLES,
        table_log_heights.len() == N_TABLES,
        bus_forms.len() == N_TABLES,
        constraint_powers.len() == 2, // only OP_JUMP has 2 constraints
        form_powers.len() == N_TREES,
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
{
    let mut n_rounds: usize = 0;
    let mut mi: usize = 0;
    while mi < N_TABLES
        invariant
            0 <= mi <= N_TABLES,
            table_log_heights.len() == N_TABLES,
            forall|k: int| 0 <= k < N_TABLES ==> table_log_heights@[k] <= equality_point.len(),
            n_rounds <= equality_point.len(),
            forall|k: int| 0 <= k < mi ==> table_log_heights@[k] <= n_rounds,
        decreases N_TABLES - mi,
    {
        if table_log_heights[mi] > n_rounds {
            n_rounds = table_log_heights[mi];
        }
        mi = mi + 1;
    }

    let mut round_eqs: Vec<Option<E>> = Vec::new();
    let mut ri: usize = 0;
    while ri < n_rounds
        invariant
            0 <= ri <= n_rounds,
            round_eqs.len() == ri,
        decreases n_rounds - ri,
    {
        round_eqs.push(None);
        ri = ri + 1;
    }
    let (challenges, claim) = sumcheck(transcript, target, 4, round_eqs.as_slice())?;

    // Reverse `challenges` into `point`.
    let mut point: Vec<E> = Vec::new();
    let mut rev_i: usize = 0;
    while rev_i < n_rounds
        invariant
            0 <= rev_i <= n_rounds == challenges.len(),
            point.len() == rev_i,
        decreases n_rounds - rev_i,
    {
        point.push(challenges[n_rounds - 1 - rev_i]);
        rev_i = rev_i + 1;
    }

    let mut weights: Vec<E> = Vec::new();
    let mut wi: usize = 0;
    while wi < N_TABLES
        invariant
            0 <= wi <= N_TABLES,
            weights.len() == wi,
        decreases N_TABLES - wi,
    {
        weights.push(E::ONE);
        wi = wi + 1;
    }
    let mut var: usize = 0;
    while var < n_rounds
        invariant
            0 <= var <= n_rounds <= equality_point.len(),
            point.len() == n_rounds,
            table_log_heights.len() == N_TABLES,
            weights.len() == N_TABLES,
        decreases n_rounds - var,
    {
        let ch = point[var];
        let equality = E::ONE.add_e(equality_point[var]).add_e(ch);
        let mut ti: usize = 0;
        while ti < N_TABLES
            invariant
                0 <= ti <= N_TABLES,
                table_log_heights.len() == N_TABLES,
                weights.len() == N_TABLES,
            decreases N_TABLES - ti,
        {
            let factor = if table_log_heights[ti] > var { equality } else { ch };
            let cur = weights[ti];
            weights.set(ti, cur.mul_e(factor));
            ti = ti + 1;
        }
        var = var + 1;
    }

    let mut rows: Vec<(Vec<E>, Vec<E>)> = Vec::new();
    let mut ti: usize = 0;
    while ti < N_TABLES
        invariant
            0 <= ti <= N_TABLES,
            tables.len() == N_TABLES,
            table_log_heights.len() == N_TABLES,
            transcript.wf(),
            transcript.checked == old(transcript).checked,
            transcript.proof == old(transcript).proof,
            transcript.sponge.ground is None,
            point.len() == n_rounds,
            forall|k: int| 0 <= k < N_TABLES ==> table_log_heights@[k] <= n_rounds,
            rows.len() == ti,
            forall|k: int| 0 <= k < ti ==> (
                rows@[k].0.len() == table_log_heights@[k] &&
                rows@[k].1.len() == tables@[k].width
            ),
        decreases N_TABLES - ti,
    {
        let h = table_log_heights[ti];
        let pt = clone_e_prefix(point.as_slice(), h);
        let evals = transcript.next_scalars(tables[ti].width())?;
        rows.push((pt, evals));
        ti = ti + 1;
    }

    if transcript.checked() {
        let mut terminal = E::ZERO;
        let mut cursor: usize = 0;
        let mut idx: usize = 0;
        while idx < N_TABLES
            invariant
                0 <= idx <= N_TABLES,
                tables.len() == N_TABLES,
                rows.len() == N_TABLES,
                bus_forms.len() == N_TABLES,
                weights.len() == N_TABLES,
                constraint_powers.len() == 2,
                form_powers.len() == N_TREES,
                cursor == (if idx <= 4 { 0usize } else { 2usize }),
                forall|k: int| 0 <= k < N_TABLES ==> (
                    tables@[k].wf() &&
                    tables@[k].opcode == k &&
                    rows@[k].1.len() == tables@[k].width &&
                    bus_forms@[k].len() == N_TREES &&
                    forall|s: int| 0 <= s < N_TREES ==> bus_forms@[k]@[s].wf(TABLE_WIDTHS[k])
                ),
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
                decreases nc - ci,
            {
                summand = summand.add_e(constraint_powers[cursor + ci].mul_e(cvals[ci]));
                ci = ci + 1;
            }
            let mut form_vals: Vec<E> = Vec::new();
            let mut fi: usize = 0;
            while fi < N_TREES
                invariant
                    0 <= fi <= N_TREES,
                    idx < N_TABLES,
                    bus_forms.len() == N_TABLES,
                    evals.len() == TABLE_WIDTHS[idx as int],
                    bus_forms@[idx as int].len() == N_TREES,
                    forall|s: int| 0 <= s < N_TREES ==> bus_forms@[idx as int]@[s].wf(TABLE_WIDTHS[idx as int]),
                    form_vals.len() == fi,
                decreases N_TREES - fi,
            {
                form_vals.push(bus_forms[idx][fi].evaluate(evals.as_slice()));
                fi = fi + 1;
            }
            terminal = terminal.add_e(weights[idx].mul_e(summand.add_e(dot(form_powers, form_vals.as_slice()))));
            cursor = cursor + nc;
            idx = idx + 1;
        }
        require(terminal.eq_e(claim), VerifierError::TableSumcheckTerminal)?;
    }

    Ok(rows)
}

} // verus!
