// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Event-held derived value hoisting (docs/faust.md, event regions; GAP2 row E1).
//!
//! When a loop header parameter `p` is updated only along conditional event paths and passed
//! unchanged into a post-event join block `J(x)` (where `x` carries `p` back to the latch),
//! any pure, total expression `E(x)` whose only loop-variant input is `x` produces the exact
//! same bit pattern on every iteration where `p` did not change:
//!
//! ```text
//! pre:       m_init = E(p_init) ; br H(.., p_init, m_init)
//! H(p, m):   ...
//! cold_pred: m_new = E(v)       ; br J(.., v, m_new)
//! hot_pred:                       br J(.., p, m)
//! J(x, m_j): (E(x) replaced by m_j) ... br H(.., x, m_j)
//! ```
//!
//! Because `E` is deterministic, pure and trap-free, `m == E(p)` holds inductively at every
//! iteration for every IEEE 754 bit pattern (including NaNs and signed zeros) and every
//! 32-bit integer, with zero instructions on the hot path.
//!
//! `SIR_EVHOIST=0` turns the pass off for A/B measurements.

use crate::ir::*;
use crate::loopcopy::{self, Loop};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// Fewest non-constant instructions in a hoisted cone.
pub const MIN_WORK: usize = 2;
/// Largest cone (instructions) cloned into preheader and event predecessors.
pub const MAX_CONE: usize = 48;
/// Most non-pass-through predecessors of `J` into which a cone may be cloned.
const MAX_UPDATES: usize = 2;
/// Most hoisted roots per function.
const MAX_HOISTS: usize = 16;

/// One hoisting candidate inside innermost loop `l`.
struct Plan {
    header: usize,
    pre: usize,
    latches: Vec<usize>,
    join: usize,
    /// Header parameter `p`.
    param: Value,
    /// Block parameter `x` of `J` and its index in `J.params`.
    join_param: Value,
    join_idx: usize,
    /// Entry argument `p_init` passed from `pre` to `H` for `param`.
    p_init: Value,
    /// Instruction indices in `join` forming the cone (ascending), ending at `root`.
    cone: Vec<usize>,
    /// Result value of the cone's root instruction.
    root: Value,
}

/// Per-function analysis context shared across candidate searches.
struct Cx<'a> {
    f: &'a Function,
    idom: Vec<Option<Block>>,
    preds: Vec<Vec<Block>>,
    def_blk: BTreeMap<Value, usize>,
}

/// Join-block search context for one innermost loop.
struct LoopSearch<'a> {
    cx: &'a Cx<'a>,
    l: &'a Loop,
    latches: &'a [usize],
    entry_args: &'a [Value],
}

/// Cone-search state for one `(join, join_param)` candidate.
struct ConeCx<'a> {
    cx: &'a Cx<'a>,
    join: usize,
    x: Value,
    pure_idx: BTreeMap<Value, usize>,
    uses: BTreeMap<Value, Vec<(usize, usize)>>,
}

/// Shared data for wiring cloned cones onto `join` predecessors.
struct Wire<'a> {
    plan: &'a Plan,
    cone: &'a [Inst],
    carried: Value,
}

/// Destination block and root substitution for cloning a cone.
struct CloneDst {
    block: usize,
    from: Value,
    to: Value,
}

// TRLC-LINKS: REQ-TC-611
/// Hoists pure total expressions of event-held loop parameters out of join blocks onto
/// loop entry and update edges; returns whether anything changed.
pub fn hoist_event_held(f: &mut Function) -> bool {
    if f.attrs.opt_size || std::env::var("SIR_EVHOIST").is_ok_and(|v| v == "0") {
        return false;
    }
    let mut any = false;
    for _ in 0..MAX_HOISTS {
        let Some(plan) = find_plan(f) else {
            break;
        };
        apply(f, &plan);
        any = true;
    }
    any
}

// TRLC-LINKS: REQ-TC-611
/// Finds the first profitable hoisting plan across all innermost loops of `f`.
fn find_plan(f: &Function) -> Option<Plan> {
    let cx = Cx {
        f,
        idom: idoms(f),
        preds: f.preds(),
        def_blk: def_blocks(f),
    };
    for l in loopcopy::innermost_loops(f) {
        if let Some(p) = find_in_loop(&cx, &l) {
            return Some(p);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-611
/// Searches innermost loop `l` for a held header parameter and hoistable cone.
fn find_in_loop(cx: &Cx, l: &Loop) -> Option<Plan> {
    let latches = loop_latches(cx.f, l);
    if latches.is_empty() || !single_preheader(&cx.preds, l) {
        return None;
    }
    let entry_args = edge_args(&cx.f.blocks[l.pre], l.header)?;
    let ls = LoopSearch {
        cx,
        l,
        latches: &latches,
        entry_args,
    };
    for &j in &l.body {
        if let Some(plan) = find_in_join(&ls, j) {
            return Some(plan);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-611
/// Searches candidate join block `j` in `ls.l` for a hoistable expression cone.
fn find_in_join(ls: &LoopSearch, j: usize) -> Option<Plan> {
    if j == ls.l.header || !dom_all(&ls.cx.idom, j, ls.latches) {
        return None;
    }
    if !all_preds_in_loop(&ls.cx.preds, j, &ls.l.body) {
        return None;
    }
    for (j_idx, &x) in ls.cx.f.blocks[j].params.iter().enumerate() {
        if let Some(plan) = try_join_param(ls, j, (j_idx, x)) {
            return Some(plan);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-611
/// Checks whether join parameter `(j_idx, x)` of block `j` carries a held header parameter
/// with a hoistable cone.
fn try_join_param(ls: &LoopSearch, j: usize, (j_idx, x): (usize, Value)) -> Option<Plan> {
    let hp = &ls.cx.f.blocks[ls.l.header].params;
    let (p_idx, &p) = hp
        .iter()
        .enumerate()
        .find(|&(k, _)| latches_pass(ls, k, x))?;
    if !held_join(ls.cx, j, (j_idx, p)) {
        return None;
    }
    let cone = best_cone(ls.cx, j, (x, ls.l.pre))?;
    let root = ls.cx.f.blocks[j].insts[*cone.last()?].result?;
    Some(Plan {
        header: ls.l.header,
        pre: ls.l.pre,
        latches: ls.latches.to_vec(),
        join: j,
        param: p,
        join_param: x,
        join_idx: j_idx,
        p_init: ls.entry_args[p_idx],
        cone,
        root,
    })
}

// TRLC-LINKS: REQ-TC-611
/// Blocks in `l.body` that branch back to `l.header`.
fn loop_latches(f: &Function, l: &Loop) -> Vec<usize> {
    let h = Block(l.header as u32);
    l.body
        .iter()
        .copied()
        .filter(|b| f.blocks[*b].term.targets().iter().any(|t| t.block == h))
        .collect()
}

// TRLC-LINKS: REQ-TC-611
/// Whether `l.pre` is the sole predecessor of `l.header` from outside `l.body`.
fn single_preheader(preds: &[Vec<Block>], l: &Loop) -> bool {
    let out: Vec<usize> = preds[l.header]
        .iter()
        .map(|b| b.0 as usize)
        .filter(|b| !l.body.contains(b))
        .collect();
    out == [l.pre]
}

// TRLC-LINKS: REQ-TC-611
/// Arguments passed on the unique edge from `src` to `dst`, if any.
fn edge_args(src: &BlockData, dst: usize) -> Option<&[Value]> {
    let mut it = src
        .term
        .targets()
        .into_iter()
        .filter(|t| t.block.0 as usize == dst);
    let first = it.next()?;
    it.next().is_none().then_some(first.args.as_slice())
}

// TRLC-LINKS: REQ-TC-611
/// Whether block `a` dominates every block in `bs`.
fn dom_all(idom: &[Option<Block>], a: usize, bs: &[usize]) -> bool {
    let ab = Block(a as u32);
    bs.iter().all(|&b| dominates(idom, ab, Block(b as u32)))
}

// TRLC-LINKS: REQ-TC-611
/// Whether every predecessor of `j` lies inside `body`.
fn all_preds_in_loop(preds: &[Vec<Block>], j: usize, body: &BTreeSet<usize>) -> bool {
    preds[j].len() >= 2 && preds[j].iter().all(|p| body.contains(&(p.0 as usize)))
}

// TRLC-LINKS: REQ-TC-611
/// Whether every latch edge to `ls.l.header` passes `x` for header parameter `k`.
fn latches_pass(ls: &LoopSearch, k: usize, x: Value) -> bool {
    let h = Block(ls.l.header as u32);
    ls.latches.iter().all(|&lb| {
        ls.cx.f.blocks[lb]
            .term
            .targets()
            .into_iter()
            .filter(|t| t.block == h)
            .all(|t| t.args.get(k) == Some(&x))
    })
}

// TRLC-LINKS: REQ-TC-611
/// Checks that `j`'s parameter `j_idx` receives `p` unchanged on at least one incoming edge
/// and a different value on between `1` and [`MAX_UPDATES`] edges.
fn held_join(cx: &Cx, j: usize, (j_idx, p): (usize, Value)) -> bool {
    let (mut kept, mut updates) = (0usize, 0usize);
    for &pr in &cx.preds[j] {
        let (k, u) = count_edge_matches(&cx.f.blocks[pr.0 as usize], j, (j_idx, p));
        kept += k;
        updates += u;
    }
    kept >= 1 && (1..=MAX_UPDATES).contains(&updates)
}

// TRLC-LINKS: REQ-TC-611
/// Counts `(kept, updates)` edges from `src` to `j` for parameter `(j_idx, p)`.
fn count_edge_matches(src: &BlockData, j: usize, (j_idx, p): (usize, Value)) -> (usize, usize) {
    let (mut kept, mut updates) = (0usize, 0usize);
    for t in src.term.targets() {
        if t.block.0 as usize != j {
            continue;
        }
        if t.args.get(j_idx) == Some(&p) {
            kept += 1;
        } else {
            updates += 1;
        }
    }
    (kept, updates)
}

// TRLC-LINKS: REQ-TC-611
/// Finds the largest pure, total cone inside block `j` depending solely on `x` and
/// `pre`-dominating values, whose root has a use outside the cone.
fn best_cone(cx: &Cx, j: usize, (x, pre): (Value, usize)) -> Option<Vec<usize>> {
    let pure_idx = collect_pure_insts(cx, j, (x, pre));
    if pure_idx.is_empty() {
        return None;
    }
    let cc = ConeCx {
        cx,
        join: j,
        x,
        pure_idx,
        uses: all_uses(cx.f),
    };
    pick_best_cone(&cc)
}

// TRLC-LINKS: REQ-TC-611
/// Maps each pure, total instruction result in `j` depending only on `x` and `pre`-invariant
/// values to its index in `j`.
fn collect_pure_insts(cx: &Cx, j: usize, (x, pre): (Value, usize)) -> BTreeMap<Value, usize> {
    let mut pure_vals: BTreeSet<Value> = [x].into_iter().collect();
    let mut pure_idx: BTreeMap<Value, usize> = BTreeMap::new();
    for (k, i) in cx.f.blocks[j].insts.iter().enumerate() {
        let Some(r) = i.result else { continue };
        let args_ok = i
            .args
            .iter()
            .all(|a| pure_vals.contains(a) || dom_pre(cx, *a, pre));
        if is_total_pure(cx.f, i) && args_ok {
            pure_vals.insert(r);
            pure_idx.insert(r, k);
        }
    }
    pure_idx
}

// TRLC-LINKS: REQ-TC-611
/// Selects the highest-work qualifying cone from `cc.pure_idx`.
fn pick_best_cone(cc: &ConeCx) -> Option<Vec<usize>> {
    let mut best: Option<(usize, Vec<usize>)> = None;
    for (&r, &rk) in &cc.pure_idx {
        let Some((work, cone)) = evaluate_cone(cc, r, rk) else {
            continue;
        };
        if best.as_ref().is_none_or(|(bw, _)| work > *bw) {
            best = Some((work, cone));
        }
    }
    best.map(|(_, c)| c)
}

// TRLC-LINKS: REQ-TC-611
/// Evaluates candidate root `(r, rk)` in `cc`, returning `(work, cone)` when hoistable.
fn evaluate_cone(cc: &ConeCx, r: Value, rk: usize) -> Option<(usize, Vec<usize>)> {
    if !selectable(cc.cx.f.ty(r)) || !escapes_pure(cc, r) {
        return None;
    }
    let bd = &cc.cx.f.blocks[cc.join];
    let cone = extract_cone(bd, rk, &cc.pure_idx);
    let work = cone
        .iter()
        .filter(|&&k| bd.insts[k].op != Opcode::Const)
        .count();
    let has_x = cone.iter().any(|&k| bd.insts[k].args.contains(&cc.x));
    let size_ok = work >= MIN_WORK && cone.len() <= MAX_CONE;
    let excl_ok = has_x && exclusive_work(cc, &cone, rk) >= MIN_WORK;
    (size_ok && excl_ok).then_some((work, cone))
}

// TRLC-LINKS: REQ-TC-611
/// Whether `v` is defined in a block that dominates `pre`.
fn dom_pre(cx: &Cx, v: Value, pre: usize) -> bool {
    cx.def_blk
        .get(&v)
        .is_some_and(|&db| dominates(&cx.idom, Block(db as u32), Block(pre as u32)))
}

// TRLC-LINKS: REQ-TC-611
/// Total, side-effect-free scalar instructions safe to compute speculatively in `pre`.
fn is_total_pure(f: &Function, i: &Inst) -> bool {
    let ok_op = matches!(
        i.op,
        Opcode::Const
            | Opcode::Add
            | Opcode::Sub
            | Opcode::Mul
            | Opcode::Neg
            | Opcode::Abs
            | Opcode::Min
            | Opcode::Max
            | Opcode::And
            | Opcode::Or
            | Opcode::Xor
            | Opcode::Not
            | Opcode::Shl
            | Opcode::Shr
            | Opcode::Cmp
            | Opcode::Select
            | Opcode::Bitcast
            | Opcode::Conv
    );
    let res_ok = i.result.is_some() && i.ty.is_some_and(selectable);
    let args_ok = i.args.iter().all(|a| selectable(f.ty(*a)));
    ok_op && res_ok && args_ok
}

// TRLC-LINKS: REQ-TC-611
/// Types that may be carried as a loop header parameter by `evhoist`.
fn selectable(t: Type) -> bool {
    matches!(
        t,
        Type::I1 | Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::F32 | Type::F40
    )
}

// TRLC-LINKS: REQ-TC-611
/// Whether `r` is read by something outside the pure-of-`x` set of block `cc.join`.
fn escapes_pure(cc: &ConeCx, r: Value) -> bool {
    let pure_set: BTreeSet<usize> = cc.pure_idx.values().copied().collect();
    let Some(us) = cc.uses.get(&r) else {
        return false;
    };
    us.iter()
        .any(|&(ub, uk)| ub != cc.join || !pure_set.contains(&uk))
}

// TRLC-LINKS: REQ-TC-611
/// Collects all instructions in `pure_idx` transitively feeding instruction `rk`, ascending.
fn extract_cone(bd: &BlockData, rk: usize, pure_idx: &BTreeMap<Value, usize>) -> Vec<usize> {
    let mut set = BTreeSet::new();
    let mut work = vec![rk];
    while let Some(k) = work.pop() {
        if set.insert(k) {
            push_pure_args(&bd.insts[k], pure_idx, &mut work);
        }
    }
    set.into_iter().collect()
}

// TRLC-LINKS: REQ-TC-611
/// Appends indices of `inst`'s arguments that belong to `pure_idx` onto `work`.
fn push_pure_args(inst: &Inst, pure_idx: &BTreeMap<Value, usize>, work: &mut Vec<usize>) {
    for a in &inst.args {
        if let Some(&dk) = pure_idx.get(a) {
            work.push(dk);
        }
    }
}

// TRLC-LINKS: REQ-TC-611
/// Counts non-constant instructions in `cone` that become dead in `cc.join` once `rk` is
/// replaced.
fn exclusive_work(cc: &ConeCx, cone: &[usize], rk: usize) -> usize {
    let bd = &cc.cx.f.blocks[cc.join];
    let mut dead: BTreeSet<usize> = [rk].into_iter().collect();
    for &k in cone.iter().rev() {
        if k != rk && all_uses_dead(cc, k, &dead) {
            dead.insert(k);
        }
    }
    dead.iter()
        .filter(|&&k| bd.insts[k].op != Opcode::Const)
        .count()
}

// TRLC-LINKS: REQ-TC-611
/// Whether instruction `k` in `cc.join` has uses and all of them lie in `dead`.
fn all_uses_dead(cc: &ConeCx, k: usize, dead: &BTreeSet<usize>) -> bool {
    let Some(r) = cc.cx.f.blocks[cc.join].insts[k].result else {
        return false;
    };
    let us = cc.uses.get(&r).map(Vec::as_slice).unwrap_or(&[]);
    !us.is_empty()
        && us
            .iter()
            .all(|&(ub, uk)| ub == cc.join && dead.contains(&uk))
}

// TRLC-LINKS: REQ-TC-611
/// Maps each value to its defining block index.
fn def_blocks(f: &Function) -> BTreeMap<Value, usize> {
    let mut m = BTreeMap::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        let res = b.insts.iter().filter_map(|i| i.result);
        for v in b.params.iter().copied().chain(res) {
            m.insert(v, bi);
        }
    }
    m
}

// TRLC-LINKS: REQ-TC-611
/// Maps each value to `(block, inst_idx)` uses (`usize::MAX` for terminator uses).
fn all_uses(f: &Function) -> BTreeMap<Value, Vec<(usize, usize)>> {
    let mut m: BTreeMap<Value, Vec<(usize, usize)>> = BTreeMap::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        record_block_uses(bi, b, &mut m);
    }
    m
}

// TRLC-LINKS: REQ-TC-611
/// Records all instruction and terminator uses of block `bi` into `m`.
fn record_block_uses(bi: usize, b: &BlockData, m: &mut BTreeMap<Value, Vec<(usize, usize)>>) {
    for (k, i) in b.insts.iter().enumerate() {
        for a in &i.args {
            m.entry(*a).or_default().push((bi, k));
        }
    }
    for u in b.term.uses() {
        m.entry(u).or_default().push((bi, usize::MAX));
    }
}

// TRLC-LINKS: REQ-TC-611
/// Materialises `plan`: clones the cone into `pre` and update predecessors, wires the new
/// carried parameter `m` and join parameter `m_j`, and substitutes `root -> m_j`.
fn apply(f: &mut Function, p: &Plan) {
    let cone_insts: Vec<Inst> = p
        .cone
        .iter()
        .map(|&k| f.blocks[p.join].insts[k].clone())
        .collect();
    let ty = f.ty(p.root);
    let dst = CloneDst {
        block: p.pre,
        from: p.join_param,
        to: p.p_init,
    };
    let m_init = emit_clone(f, &dst, &cone_insts);
    let m = f.add_param(Block(p.header as u32), ty);
    let m_j = f.add_param(Block(p.join as u32), ty);
    push_edge_arg(f, (p.pre, p.header), m_init);
    for &lb in &p.latches {
        push_edge_arg(f, (lb, p.header), m_j);
    }
    let wire = Wire {
        plan: p,
        cone: &cone_insts,
        carried: m,
    };
    wire_join_preds(f, &wire);
    let subst: BTreeMap<Value, Value> = [(p.root, m_j)].into_iter().collect();
    for b in &mut f.blocks {
        loopcopy::subst_in(b, &subst);
    }
}

// TRLC-LINKS: REQ-TC-611
/// Appends a fresh copy of `cone` (with `dst.from` replaced by `dst.to`) to `dst.block` and
/// returns the new value of the cone's root.
fn emit_clone(f: &mut Function, dst: &CloneDst, cone: &[Inst]) -> Value {
    let mut map: BTreeMap<Value, Value> = [(dst.from, dst.to)].into_iter().collect();
    let mut last = dst.to;
    let mut out = Vec::with_capacity(cone.len());
    for i in cone {
        let (ni, res) = clone_inst(f, i, &mut map);
        if let Some(nr) = res {
            last = nr;
        }
        out.push(ni);
    }
    f.blocks[dst.block].insts.extend(out);
    last
}

// TRLC-LINKS: REQ-TC-611
/// Clones a single instruction, remapping arguments and allocating a fresh result value.
fn clone_inst(
    f: &mut Function,
    i: &Inst,
    map: &mut BTreeMap<Value, Value>,
) -> (Inst, Option<Value>) {
    let mut ni = i.clone();
    for a in &mut ni.args {
        if let Some(&nv) = map.get(a) {
            *a = nv;
        }
    }
    let res = ni.result.map(|old_r| {
        let nr = f.new_value(f.ty(old_r));
        map.insert(old_r, nr);
        ni.result = Some(nr);
        nr
    });
    (ni, res)
}

// TRLC-LINKS: REQ-TC-611
/// Appends `arg` to every edge from `src` to `dst`.
fn push_edge_arg(f: &mut Function, (src, dst): (usize, usize), arg: Value) {
    for t in f.blocks[src].term.targets_mut() {
        if t.block.0 as usize == dst {
            t.args.push(arg);
        }
    }
}

// TRLC-LINKS: REQ-TC-611
/// Updates every incoming edge to `wire.plan.join` to pass `wire.carried` (when it passes
/// `plan.param`) or a freshly cloned `E(v)` (splitting conditional edges when needed).
fn wire_join_preds(f: &mut Function, wire: &Wire) {
    let preds: Vec<usize> = f.preds()[wire.plan.join]
        .iter()
        .map(|b| b.0 as usize)
        .collect();
    for pr in preds {
        wire_one_pred(f, pr, wire);
    }
}

// TRLC-LINKS: REQ-TC-611
/// Wires edges from a single predecessor `pr` into `wire.plan.join`.
fn wire_one_pred(f: &mut Function, pr: usize, wire: &Wire) {
    let p = wire.plan;
    let is_uncond = matches!(f.blocks[pr].term, Term::Br(_));
    let targets: Vec<Target> = f.blocks[pr].term.targets().into_iter().cloned().collect();
    if is_uncond && targets[0].block.0 as usize == p.join {
        let arg = targets[0].args[p.join_idx];
        let mv = if arg == p.param {
            wire.carried
        } else {
            let dst = CloneDst {
                block: pr,
                from: p.join_param,
                to: arg,
            };
            emit_clone(f, &dst, wire.cone)
        };
        push_edge_arg(f, (pr, p.join), mv);
        return;
    }
    rewrite_multi_target(f, pr, wire);
}

// TRLC-LINKS: REQ-TC-611
/// Handles a multi-target predecessor `pr` branching into `wire.plan.join`, splitting any
/// edge that passes a modified value `v != wire.plan.param`.
fn rewrite_multi_target(f: &mut Function, pr: usize, wire: &Wire) {
    let n_targets = f.blocks[pr].term.targets().len();
    for ti in 0..n_targets {
        wire_target(f, (pr, ti), wire);
    }
}

// TRLC-LINKS: REQ-TC-611
/// Wires target index `ti` of predecessor `pr` when it targets `wire.plan.join`.
fn wire_target(f: &mut Function, (pr, ti): (usize, usize), wire: &Wire) {
    let p = wire.plan;
    let t = f.blocks[pr].term.targets()[ti].clone();
    if t.block.0 as usize != p.join {
        return;
    }
    let arg = t.args[p.join_idx];
    if arg == p.param {
        f.blocks[pr].term.targets_mut()[ti].args.push(wire.carried);
        return;
    }
    let split = f.add_block().0 as usize;
    let dst = CloneDst {
        block: split,
        from: p.join_param,
        to: arg,
    };
    let mv = emit_clone(f, &dst, wire.cone);
    let mut nt = t;
    nt.args.push(mv);
    f.blocks[split].term = Term::Br(nt);
    *f.blocks[pr].term.targets_mut()[ti] = Target {
        block: Block(split as u32),
        args: Vec::new(),
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::Interp;
    use crate::{parse_module, verify_module, Val};

    const LOOP: &str = "func @t(i32, f32, f32, f32) -> f32 export {
bb0(%0: i32, %1: f32, %2: f32, %3: f32):
  %4: i32 = const 0
  %5: i32 = const 1
  %6: f32 = const 0
  br bb1(%4, %1, %6)
bb1(%7: i32, %8: f32, %9: f32):
  %10: i1 = cmp.lt %7, %0
  cbr %10, bb2(), bb6()
bb2():
  %11: i32 = and %7, %5
  %12: i1 = cmp.eq %11, %5
  cbr.p50 %12, bb3(), bb4()
bb3():
  %13: f32 = add %8, %2
  br bb5(%13)
bb4():
  br bb5(%8)
bb5(%14: f32):
  %15: f32 = max %2, %14
  %16: f32 = min %3, %15
  %17: f32 = add %9, %16
  %18: i32 = add %7, %5
  br bb1(%18, %14, %17)
bb6():
  ret %9
}
";

    // TRLC-LINKS: REQ-TC-611
    #[test]
    fn hoists_clamp_of_event_held_state() {
        let m = parse_module(LOOP).unwrap();
        let mut m2 = m.clone();
        assert!(hoist_event_held(&mut m2.funcs[0]));
        crate::opt::dce(&mut m2.funcs[0]);
        verify_module(&m2).unwrap();
        // bb5 no longer computes max or min on the hot path
        let ops: Vec<Opcode> = m2.funcs[0].blocks[5].insts.iter().map(|i| i.op).collect();
        assert!(
            !ops.contains(&Opcode::Max) && !ops.contains(&Opcode::Min),
            "{ops:?}"
        );
        for n in [0u32, 1, 5, 16] {
            let args = [
                Val::W(n),
                Val::W(1.5f32.to_bits()),
                Val::W(0.25f32.to_bits()),
                Val::W(3.0f32.to_bits()),
            ];
            let a = Interp::new(&m).call("t", &args).unwrap();
            let b = Interp::new(&m2).call("t", &args).unwrap();
            assert_eq!(a, b, "n={n}");
        }
    }
}
