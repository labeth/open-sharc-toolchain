// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Intra-block register-pressure reduction (`crate::cmpremat`, docs/faust.md):
//!
//! 1. **Short-distance local CSE**: removes duplicate pure scalar instructions within
//!    [`CSE_WINDOW`] instructions in the same block without stretching live ranges.
//! 2. **Tree-cone live-range sinking**: in large high-pressure blocks, moves an exclusive
//!    single-use cone of pure operations and provably non-aliasing loads right before its
//!    root's first use when net R-class live-range span strictly shrinks (zero extra
//!    instructions).
//! 3. **High-pressure home-reload splitting**: in large high-pressure blocks, reloads values
//!    already held in an unmodified invariant memory home across a high-pressure gap instead
//!    of spilling them to a stack slot.
//!
//! `SIR_REGPRESS=0` disables all three; `SIR_NO_CSE=1`, `SIR_NO_CONESINK=1`,
//! `SIR_NO_HOMESPLIT=1` disable each individually for A/B measurements.

use crate::ir::*;
use crate::loopcopy::innermost_loops;
use crate::opt::{apply_subst, AddrFacts, Assumed, Root};
use std::collections::{BTreeMap, BTreeSet};

/// Maximum instruction distance for short-distance local CSE (within a store-free segment).
const CSE_WINDOW: usize = 8;
/// Minimum block size (instructions) for cone sinking and home-reload splitting.
const MIN_BLOCK: usize = 48;
/// Maximum cone-sinking rounds per block.
const MAX_SINK_ROUNDS: usize = 40;
/// Minimum net R-live span reduction (instructions) to sink a cone.
const MIN_SINK_GAIN: usize = 5;
/// Local R-register pressure threshold above which cone sinking and home splitting fire.
const SPLIT_BUDGET: usize = 14;
/// Minimum gap (instructions) between a memory access and a late use to split via reload.
const SPLIT_GAP: usize = 24;
/// Maximum home-reload splits per block.
const MAX_SPLITS: usize = 32;
/// Largest non-negative bitmask treated as a bounded span (`0..=mask`).
const MAX_MASK: i64 = 1 << 20;

/// Local analysis of one basic block for sinking and splitting.
struct BlkInfo {
    def_pos: BTreeMap<Value, usize>,
    uses: BTreeMap<Value, Vec<usize>>,
    used_outside: BTreeSet<Value>,
    consts: BTreeSet<Value>,
}

/// Memory-disjointness context for one basic block: global address facts, masked spans
/// `(root, lo, hi)` for `ptradd base, (x & mask)`, and enclosing loop `private` words.
struct MemCx {
    facts: AddrFacts,
    spans: BTreeMap<Value, (Root, i64, i64)>,
    private: BTreeSet<(Value, i64)>,
}

/// One candidate home-reload split: `v` held in invariant `addr` from `pos`, first late use
/// at `split_at` (`split_at >= pos + SPLIT_GAP`).
struct SplitCand {
    v: Value,
    addr: Value,
    split_at: usize,
    span: usize,
}

// TRLC-LINKS: REQ-TC-582
fn off(var: &str, val: &str) -> bool {
    std::env::var(var).is_ok_and(|v| v == val)
}

// TRLC-LINKS: REQ-TC-582
/// Whether `f` contains a slow fallback copy of a versioned loop (in large two-copy
/// functions, skipping intra-block rewrites keeps SHARC+ multi-trial allocation within its
/// convergence budget).
fn has_fallback_loop(f: &Function) -> bool {
    innermost_loops(f)
        .into_iter()
        .any(|l| crate::latch::ver::is_fallback(f, &l))
}

// TRLC-LINKS: REQ-TC-582
/// Runs short-distance local CSE, cone sinking, and high-pressure home-reload splitting on
/// `f`; returns whether anything changed.
pub(super) fn reduce_pressure(f: &mut Function) -> bool {
    if off("SIR_REGPRESS", "0") || has_fallback_loop(f) {
        return false;
    }
    let mut any = false;
    if !off("SIR_NO_CSE", "1") {
        any |= local_cse(f);
    }
    if !off("SIR_NO_CONESINK", "1") {
        if f.attrs.opt_size {
            any |= reduce_entry_loads(f);
        }
        any |= cone_sink_fn(f);
    }
    if !off("SIR_NO_HOMESPLIT", "1") {
        any |= split_home_reloads_fn(f);
    }
    any
}

// TRLC-LINKS: REQ-TC-582
/// The plain float loads of a block and their positions.
fn float_loads(b: &BlockData) -> BTreeMap<Value, usize> {
    b.insts
        .iter()
        .enumerate()
        .filter(|(_, i)| i.op == Opcode::Load && i.ty == Some(Type::F32) && !i.flags.vol)
        .map(|(k, i)| (i.result.unwrap(), k))
        .collect()
}

// TRLC-LINKS: REQ-TC-582
/// A compare, or a pure float operation that reduces loaded words.
fn reduces(i: &Inst) -> bool {
    use Opcode::*;
    i.op == Cmp || (matches!(i.op, Add | Sub | Mul | Select) && i.ty == Some(Type::F32))
}

// TRLC-LINKS: REQ-TC-582
/// The position after which `i` can run in the block whose values are `ready`, if it reduces
/// only those.
fn ready_after(i: &Inst, ready: &BTreeMap<Value, usize>) -> Option<usize> {
    if !reduces(i) {
        return None;
    }
    i.args
        .iter()
        .try_fold(0, |k, v| Some(k.max(*ready.get(v)?)))
}

// TRLC-LINKS: REQ-TC-582
/// Reduce a group of entry loads before carrying it across a loop or call.
/// Only move pure operations on already loaded words. Keep the original
/// expression tree and insert each operation after its last operand.
fn reduce_entry_loads(f: &mut Function) -> bool {
    let Some(entry) = f.blocks.first() else {
        return false;
    };
    let mut ready = float_loads(entry);
    if ready.len() < 4 {
        return false;
    }
    let Term::Br(start) = &entry.term else {
        return false;
    };
    let Term::CondBr(_, yes, no) = &f.block(start.block).term else {
        return false;
    };
    let targets = [yes.block, no.block];
    let mut moved = BTreeMap::<usize, Vec<Inst>>::new();
    for target in targets.into_iter().filter(|t| t.0 != 0) {
        f.blocks[target.0 as usize].insts.retain(|i| {
            let Some(pos) = ready_after(i, &ready) else {
                return true;
            };
            ready.insert(i.result.unwrap(), pos);
            moved.entry(pos).or_default().push(i.clone());
            false
        });
    }
    if moved.is_empty() {
        return false;
    }
    for (k, chain) in moved.into_iter().rev() {
        f.blocks[0].insts.splice(k + 1..k + 1, chain);
    }
    true
}

// TRLC-LINKS: REQ-TC-582
fn is_r_val(t: Type) -> bool {
    matches!(
        t,
        Type::I1 | Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::F32 | Type::F40
    )
}

// TRLC-LINKS: REQ-TC-582
fn plain_home_r(t: Type) -> bool {
    matches!(
        t,
        Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::F32
    )
}

// TRLC-LINKS: REQ-TC-582
fn is_cse_op(i: &Inst) -> bool {
    i.result.is_some()
        && !i.op.has_side_effects()
        && matches!(
            i.op,
            Opcode::Add
                | Opcode::Sub
                | Opcode::Mul
                | Opcode::And
                | Opcode::Or
                | Opcode::Xor
                | Opcode::Shl
                | Opcode::Shr
                | Opcode::Neg
                | Opcode::Abs
                | Opcode::Min
                | Opcode::Max
                | Opcode::Conv
                | Opcode::Cmp
                | Opcode::Select
        )
}

// TRLC-LINKS: REQ-TC-582
/// Eliminates identical pure scalar ops within [`CSE_WINDOW`] instructions in each block.
fn local_cse(f: &mut Function) -> bool {
    let mut subst: BTreeMap<Value, Value> = BTreeMap::new();
    for b in 0..f.blocks.len() {
        cse_block(&mut f.blocks[b], &mut subst);
    }
    if subst.is_empty() {
        return false;
    }
    apply_subst(f, &subst);
    true
}

// TRLC-LINKS: REQ-TC-582
fn cse_block(blk: &mut BlockData, subst: &mut BTreeMap<Value, Value>) {
    let mut drop = BTreeSet::new();
    let mut local: BTreeMap<Value, Value> = BTreeMap::new();
    for k in 0..blk.insts.len() {
        rewrite_args(&mut blk.insts[k].args, &local);
        if let Some(prev) = find_dup(&blk.insts, &drop, k) {
            let r = blk.insts[k].result.unwrap();
            local.insert(r, prev);
            subst.insert(r, prev);
            drop.insert(k);
        }
    }
    retain_not_dropped(&mut blk.insts, &drop);
}

// TRLC-LINKS: REQ-TC-582
fn rewrite_args(args: &mut [Value], map: &BTreeMap<Value, Value>) {
    for a in args {
        if let Some(&r) = map.get(a) {
            *a = r;
        }
    }
}

// TRLC-LINKS: REQ-TC-582
fn find_dup(insts: &[Inst], drop: &BTreeSet<usize>, k: usize) -> Option<Value> {
    if !is_cse_op(&insts[k]) {
        return None;
    }
    let lo = k.saturating_sub(CSE_WINDOW);
    (lo..k)
        .rev()
        .take_while(|&j| !cse_barrier(&insts[j]))
        .find(|&j| !drop.contains(&j) && same_expr(&insts[j], &insts[k]))
        .and_then(|j| insts[j].result)
}

// TRLC-LINKS: REQ-TC-582
fn cse_barrier(i: &Inst) -> bool {
    matches!(i.op, Opcode::Store | Opcode::Call | Opcode::CallInd)
}

// TRLC-LINKS: REQ-TC-582
fn retain_not_dropped(insts: &mut Vec<Inst>, drop: &BTreeSet<usize>) {
    if drop.is_empty() {
        return;
    }
    let mut idx = 0;
    insts.retain(|_| {
        let keep = !drop.contains(&idx);
        idx += 1;
        keep
    });
}

// TRLC-LINKS: REQ-TC-582
fn same_expr(a: &Inst, b: &Inst) -> bool {
    (a.op, a.ty, a.flags) == (b.op, b.ty, b.flags) && (&a.imm, &a.args) == (&b.imm, &b.args)
}

// TRLC-LINKS: REQ-TC-582
/// Builds local def/use tables, outside-block use set, and constant set for block `b`.
fn block_info(f: &Function, b: usize) -> BlkInfo {
    let consts: BTreeSet<Value> = f
        .blocks
        .iter()
        .flat_map(|bd| &bd.insts)
        .filter(|i| i.op == Opcode::Const)
        .filter_map(|i| i.result)
        .collect();
    let used_outside = outside_uses(f, b);
    let mut def_pos = BTreeMap::new();
    let mut uses: BTreeMap<Value, Vec<usize>> = BTreeMap::new();
    let bd = &f.blocks[b];
    for (k, i) in bd.insts.iter().enumerate() {
        i.args
            .iter()
            .for_each(|&a| uses.entry(a).or_default().push(k));
        if let Some(r) = i.result {
            def_pos.insert(r, k);
        }
    }
    let end = bd.insts.len();
    for a in bd.term.uses() {
        uses.entry(a).or_default().push(end);
    }
    BlkInfo {
        def_pos,
        uses,
        used_outside,
        consts,
    }
}

// TRLC-LINKS: REQ-TC-582
fn outside_uses(f: &Function, b: usize) -> BTreeSet<Value> {
    let mut out = BTreeSet::new();
    for (bi, bd) in f.blocks.iter().enumerate() {
        if bi == b {
            continue;
        }
        out.extend(bd.insts.iter().flat_map(|i| i.args.iter().copied()));
        out.extend(bd.term.uses());
    }
    out
}

// TRLC-LINKS: REQ-TC-582
/// Builds [`MemCx`] for block `b`, including masked-index spans and enclosing loop `private`
/// words.
fn mem_cx(f: &Function, b: usize) -> MemCx {
    let facts = AddrFacts::new(f);
    let spans = masked_spans(f, &facts);
    let private = enclosing_private(f, b);
    MemCx {
        facts,
        spans,
        private,
    }
}

// TRLC-LINKS: REQ-TC-582
/// Maps each `ptradd base, idx` with bounded non-negative `idx` (`x & mask` or
/// `min(x & mask, c)`) to `(root, lo, hi)`.
fn masked_spans(f: &Function, facts: &AddrFacts) -> BTreeMap<Value, (Root, i64, i64)> {
    let insts: Vec<&Inst> = f.blocks.iter().flat_map(|bd| &bd.insts).collect();
    let consts: BTreeMap<Value, i64> = insts
        .iter()
        .filter_map(|i| match (i.result, i.op, &i.imm) {
            (Some(r), Opcode::Const, Imm::Int(v)) => Some((r, *v)),
            _ => None,
        })
        .collect();
    let mut masks: BTreeMap<Value, i64> =
        insts.iter().filter_map(|i| mask_of(i, &consts)).collect();
    let mins: Vec<(Value, i64)> = insts
        .iter()
        .filter_map(|i| min_mask_of(i, &masks, &consts))
        .collect();
    masks.extend(mins);
    insts
        .iter()
        .filter_map(|i| ptr_span(i, facts, &masks))
        .collect()
}

// TRLC-LINKS: REQ-TC-582
fn min_mask_of(
    i: &Inst,
    masks: &BTreeMap<Value, i64>,
    consts: &BTreeMap<Value, i64>,
) -> Option<(Value, i64)> {
    if i.op != Opcode::Min {
        return None;
    }
    let m = i.args.iter().filter_map(|a| masks.get(a).copied()).next()?;
    let c = i
        .args
        .iter()
        .filter_map(|a| consts.get(a).copied())
        .find(|&v| (0..=MAX_MASK).contains(&v))?;
    Some((i.result?, m.min(c)))
}

// TRLC-LINKS: REQ-TC-582
fn mask_of(i: &Inst, consts: &BTreeMap<Value, i64>) -> Option<(Value, i64)> {
    if i.op != Opcode::And {
        return None;
    }
    let m = i
        .args
        .iter()
        .filter_map(|a| consts.get(a).copied())
        .find(|&v| (0..=MAX_MASK).contains(&v))?;
    Some((i.result?, m))
}

// TRLC-LINKS: REQ-TC-582
fn ptr_span(
    i: &Inst,
    facts: &AddrFacts,
    masks: &BTreeMap<Value, i64>,
) -> Option<(Value, (Root, i64, i64))> {
    if i.op != Opcode::PtrAdd {
        return None;
    }
    let m = *masks.get(&i.args[1])?;
    let (root, base_off) = facts.key_of(i.args[0]);
    Some((i.result?, (root, base_off, base_off + m)))
}

// TRLC-LINKS: REQ-TC-582
fn enclosing_private(f: &Function, b: usize) -> BTreeSet<(Value, i64)> {
    innermost_loops(f)
        .into_iter()
        .filter(|l| l.body.contains(&b))
        .flat_map(|l| f.blocks[l.header].private.iter().copied())
        .filter(|w| w.loads)
        .map(|w| (w.root, w.off))
        .collect()
}

impl MemCx {
    // TRLC-LINKS: REQ-TC-582
    /// Symmetric disjointness between `(a, ta)` and `(b, tb)`: `AddrFacts` in both
    /// directions, span-vs-span / span-vs-static checks, and enclosing `private` words.
    fn disjoint(&self, (a, ta): (Value, Type), (b, tb): (Value, Type)) -> bool {
        let none = Assumed::new();
        if self.facts.disjoint((&none, 0), (a, ta), (b, tb))
            || self.facts.disjoint((&none, 0), (b, tb), (a, ta))
        {
            return true;
        }
        self.span_disjoint((a, ta), (b, tb)) || self.private_disjoint(a, b)
    }

    // TRLC-LINKS: REQ-TC-582
    fn span_disjoint(&self, (a, ta): (Value, Type), (b, tb): (Value, Type)) -> bool {
        let (ra, loa, hia) = self.range_of(a, ta);
        let (rb, lob, hib) = self.range_of(b, tb);
        ra == rb && (hia <= lob || hib <= loa)
    }

    // TRLC-LINKS: REQ-TC-582
    fn range_of(&self, v: Value, ty: Type) -> (Root, i64, i64) {
        let w = ty.words() as i64;
        if let Some((r, lo, hi)) = self.spans.get(&v) {
            return (r.clone(), *lo, *hi + w);
        }
        let (r, off) = self.facts.key_of(v);
        (r, off, off + w)
    }

    // TRLC-LINKS: REQ-TC-582
    fn private_disjoint(&self, a: Value, b: Value) -> bool {
        let ka = self.facts.key_of(a);
        let kb = self.facts.key_of(b);
        if ka == kb {
            return false;
        }
        let is_priv = |k: &(Root, i64)| match k.0 {
            Root::Val(r) => self.private.contains(&(r, k.1)),
            Root::Sym(_) => false,
        };
        is_priv(&ka) || is_priv(&kb)
    }
}

// TRLC-LINKS: REQ-TC-582
/// Whether no instruction in `insts` may modify the word `(addr, ty)`.
fn unwritten_in((f, mem): (&Function, &MemCx), insts: &[Inst], (addr, ty): (Value, Type)) -> bool {
    insts.iter().all(|i| match i.op {
        Opcode::Store => !i.flags.vol && mem.disjoint((addr, ty), (i.args[0], f.ty(i.args[1]))),
        Opcode::Call => i.flags.nomem,
        o => !o.has_side_effects(),
    })
}

// TRLC-LINKS: REQ-TC-582
fn cone_sink_fn(f: &mut Function) -> bool {
    let mut any = false;
    for b in 0..f.blocks.len() {
        if f.blocks[b].insts.len() < MIN_BLOCK {
            continue;
        }
        any |= cone_sink_block(f, b);
    }
    any
}

// TRLC-LINKS: REQ-TC-582
fn cone_sink_block(f: &mut Function, b: usize) -> bool {
    let mem = mem_cx(f, b);
    let init = block_info(f, b);
    let peak = local_r_pressure(f, &init, f.blocks[b].insts.len())
        .into_iter()
        .max()
        .unwrap_or(0);
    if peak <= SPLIT_BUDGET {
        return false;
    }
    let mut any = false;
    for _ in 0..MAX_SINK_ROUNDS {
        let info = block_info(f, b);
        let Some((cone, target)) = best_cone(f, (&mem, &info), b) else {
            break;
        };
        move_cone(&mut f.blocks[b].insts, &cone, target);
        any = true;
    }
    any
}

// TRLC-LINKS: REQ-TC-582
fn can_sink_to(
    (f, mem): (&Function, &MemCx),
    insts: &[Inst],
    (idx, target): (usize, usize),
) -> bool {
    let i = &insts[idx];
    let fixed = matches!(
        i.op,
        Opcode::Stack
            | Opcode::Const
            | Opcode::Call
            | Opcode::CallInd
            | Opcode::CircNew
            | Opcode::CircAdd
            | Opcode::CircPtr
    );
    if i.result.is_none() || fixed || i.op.has_side_effects() {
        return false;
    }
    if i.op == Opcode::Load {
        return !i.flags.vol
            && i.ty
                .is_some_and(|t| unwritten_in((f, mem), &insts[idx + 1..target], (i.args[0], t)));
    }
    true
}

// TRLC-LINKS: REQ-TC-582
/// Finds the exclusive single-use cone in block `b` with the largest net R-live reduction.
fn best_cone(
    f: &Function,
    (mem, info): (&MemCx, &BlkInfo),
    b: usize,
) -> Option<(Vec<usize>, usize)> {
    let insts = &f.blocks[b].insts;
    (0..insts.len())
        .filter_map(|idx| eval_cone(f, (mem, info, insts), idx))
        .max_by_key(|(gain, ..)| *gain)
        .map(|(_, cone, fu)| (cone, fu))
}

// TRLC-LINKS: REQ-TC-582
fn eval_cone(
    f: &Function,
    (mem, info, insts): (&MemCx, &BlkInfo, &[Inst]),
    idx: usize,
) -> Option<(usize, Vec<usize>, usize)> {
    let res = insts[idx].result?;
    if !is_r_val(f.ty(res)) || info.consts.contains(&res) {
        return None;
    }
    let fu = *info.uses.get(&res)?.first()?;
    if fu <= idx + MIN_SINK_GAIN || !can_sink_to((f, mem), insts, (idx, fu)) {
        return None;
    }
    let cone = collect_cone(f, (mem, info, insts), (idx, fu));
    let gain = cone_gain(f, (info, insts), (&cone, idx, fu));
    (gain >= MIN_SINK_GAIN).then_some((gain, cone, fu))
}

// TRLC-LINKS: REQ-TC-582
/// Collects `root` and all local exclusive single-use producers that may sink to `fu`.
fn collect_cone(
    f: &Function,
    (mem, info, insts): (&MemCx, &BlkInfo, &[Inst]),
    (root, fu): (usize, usize),
) -> Vec<usize> {
    let mut cone = BTreeSet::from([root]);
    let mut work = vec![root];
    while let Some(x) = work.pop() {
        let preds: Vec<usize> = insts[x]
            .args
            .iter()
            .filter_map(|&a| exclusive_prod(f, (mem, info, insts), (&cone, a, fu)))
            .collect();
        work.extend(preds.into_iter().filter(|&p| cone.insert(p)));
    }
    cone.into_iter().collect()
}

// TRLC-LINKS: REQ-TC-582
fn exclusive_prod(
    f: &Function,
    (mem, info, insts): (&MemCx, &BlkInfo, &[Inst]),
    (cone, a, fu): (&BTreeSet<usize>, Value, usize),
) -> Option<usize> {
    let p = *info.def_pos.get(&a)?;
    let skip = cone.contains(&p) || info.consts.contains(&a) || info.used_outside.contains(&a);
    if skip {
        return None;
    }
    let exclusive = info
        .uses
        .get(&a)
        .is_some_and(|us| us.iter().all(|u| cone.contains(u)));
    (exclusive && can_sink_to((f, mem), insts, (p, fu))).then_some(p)
}

// TRLC-LINKS: REQ-TC-582
/// Net R-class live-range span saved by moving `cone` (rooted at `root`) right before `fu`.
fn cone_gain(
    f: &Function,
    (info, insts): (&BlkInfo, &[Inst]),
    (cone, root, fu): (&[usize], usize, usize),
) -> usize {
    let ext_r = cone_ext_r(f, (info, insts), cone);
    let ext_cost: usize = ext_r
        .into_iter()
        .filter(|a| !info.used_outside.contains(a))
        .map(|a| ext_delta(info, a, fu))
        .sum();
    (fu - root).saturating_sub(ext_cost)
}

// TRLC-LINKS: REQ-TC-582
fn cone_ext_r(f: &Function, (info, insts): (&BlkInfo, &[Inst]), cone: &[usize]) -> BTreeSet<Value> {
    let set: BTreeSet<usize> = cone.iter().copied().collect();
    cone.iter()
        .flat_map(|&x| insts[x].args.iter().copied())
        .filter(|&a| is_ext_local_r(f, (info, &set), a))
        .collect()
}

// TRLC-LINKS: REQ-TC-582
fn is_ext_local_r(f: &Function, (info, set): (&BlkInfo, &BTreeSet<usize>), a: Value) -> bool {
    info.def_pos
        .get(&a)
        .is_some_and(|dp| !set.contains(dp) && is_r_val(f.ty(a)) && !info.consts.contains(&a))
}

// TRLC-LINKS: REQ-TC-582
fn ext_delta(info: &BlkInfo, a: Value, fu: usize) -> usize {
    let prev_end = info
        .uses
        .get(&a)
        .and_then(|u| u.last().copied())
        .unwrap_or(0);
    fu.saturating_sub(prev_end)
}

// TRLC-LINKS: REQ-TC-582
fn move_cone(insts: &mut Vec<Inst>, cone: &[usize], target: usize) {
    let set: BTreeSet<usize> = cone.iter().copied().collect();
    let old = std::mem::take(insts);
    let mut moved = Vec::with_capacity(cone.len());
    let mut prefix = Vec::with_capacity(old.len());
    let mut suffix = Vec::new();
    for (k, i) in old.into_iter().enumerate() {
        if set.contains(&k) {
            moved.push(i);
        } else if k < target {
            prefix.push(i);
        } else {
            suffix.push(i);
        }
    }
    prefix.extend(moved);
    prefix.extend(suffix);
    *insts = prefix;
}

// TRLC-LINKS: REQ-TC-582
fn split_home_reloads_fn(f: &mut Function) -> bool {
    let mut any = false;
    for b in 0..f.blocks.len() {
        if f.blocks[b].insts.len() < MIN_BLOCK {
            continue;
        }
        any |= split_home_reloads_block(f, b);
    }
    any
}

// TRLC-LINKS: REQ-TC-582
fn split_home_reloads_block(f: &mut Function, b: usize) -> bool {
    let mem = mem_cx(f, b);
    let mut any = false;
    for _ in 0..MAX_SPLITS {
        let info = block_info(f, b);
        let live = local_r_pressure(f, &info, f.blocks[b].insts.len());
        if live.iter().copied().max().unwrap_or(0) <= SPLIT_BUDGET {
            break;
        }
        let Some(cand) = best_split(f, (&mem, &info, &live), b) else {
            break;
        };
        apply_split(f, b, &cand);
        any = true;
    }
    any
}

// TRLC-LINKS: REQ-TC-582
/// Intra-block local R-register live count at each instruction point `0..len` (excluding
/// values live out of the block, which are governed by inter-block allocation).
fn local_r_pressure(f: &Function, info: &BlkInfo, len: usize) -> Vec<usize> {
    let mut diff = vec![0isize; len + 2];
    for (&v, &dp) in &info.def_pos {
        if !is_r_val(f.ty(v)) || info.consts.contains(&v) || info.used_outside.contains(&v) {
            continue;
        }
        let end = info
            .uses
            .get(&v)
            .and_then(|u| u.last().copied())
            .unwrap_or(dp);
        if end > dp {
            diff[dp] += 1;
            diff[end] -= 1;
        }
    }
    prefix_pressure(diff, len)
}

// TRLC-LINKS: REQ-TC-582
fn prefix_pressure(diff: Vec<isize>, len: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(len);
    let mut cur = 0isize;
    for d in diff.into_iter().take(len) {
        cur += d;
        out.push(cur.max(0) as usize);
    }
    out
}

// TRLC-LINKS: REQ-TC-582
/// Finds the longest-span high-pressure value already held in an invariant memory home.
fn best_split(
    f: &Function,
    (mem, info, live): (&MemCx, &BlkInfo, &[usize]),
    b: usize,
) -> Option<SplitCand> {
    let insts = &f.blocks[b].insts;
    insts
        .iter()
        .enumerate()
        .filter_map(|(p, i)| {
            let (v, addr) = home_anchor(f, info, i)?;
            check_split_cand(f, (mem, info, live, insts), (v, addr, p))
        })
        .max_by_key(|c| c.span)
}

// TRLC-LINKS: REQ-TC-582
/// `(v, addr)` if `i` is a non-volatile `v = load addr` or `store addr, v` of a plain R value
/// at an address defined outside the block, where `v` is not used outside the block.
fn home_anchor(f: &Function, info: &BlkInfo, i: &Inst) -> Option<(Value, Value)> {
    if i.flags.vol {
        return None;
    }
    let (v, addr) = match i.op {
        Opcode::Load => (i.result?, i.args[0]),
        Opcode::Store => (i.args[1], i.args[0]),
        _ => return None,
    };
    if !plain_home_r(f.ty(v)) || info.def_pos.contains_key(&addr) {
        return None;
    }
    (!info.used_outside.contains(&v) && info.def_pos.contains_key(&v)).then_some((v, addr))
}

// TRLC-LINKS: REQ-TC-582
fn check_split_cand(
    f: &Function,
    (mem, info, live, insts): (&MemCx, &BlkInfo, &[usize], &[Inst]),
    (v, addr, p): (Value, Value, usize),
) -> Option<SplitCand> {
    let us = info.uses.get(&v)?;
    let last_u = *us.last()?;
    if last_u >= insts.len() {
        return None;
    }
    let split_at = us.iter().copied().find(|&u| u >= p + SPLIT_GAP)?;
    let high = live[p + 1..split_at].iter().any(|&c| c > SPLIT_BUDGET);
    let clean = high && unwritten_in((f, mem), &insts[p + 1..split_at], (addr, f.ty(v)));
    clean.then_some(SplitCand {
        v,
        addr,
        split_at,
        span: last_u - p,
    })
}

// TRLC-LINKS: REQ-TC-582
fn apply_split(f: &mut Function, b: usize, c: &SplitCand) {
    let ty = f.ty(c.v);
    let r = f.new_value(ty);
    let bd = &mut f.blocks[b];
    bd.insts[c.split_at..]
        .iter_mut()
        .flat_map(|i| i.args.iter_mut())
        .filter(|a| **a == c.v)
        .for_each(|a| *a = r);
    bd.insts.insert(
        c.split_at,
        Inst {
            result: Some(r),
            ty: Some(ty),
            op: Opcode::Load,
            flags: Flags::default(),
            imm: Imm::None,
            args: vec![c.addr],
        },
    );
}
