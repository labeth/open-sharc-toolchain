// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Region formation for [`crate::sink`]: in one block, the selects whose condition implies
//! `C` (`C` itself, or a term of `C = c1 | c2 | ...`, as [`crate::memo`] builds them), and
//! the pure work only they need, move into a block `R` that runs only when `C` holds:
//!
//! ```text
//! B1: everything the region does not need to precede ; cbr C, R(), J(skip values)
//! R:  the work and the selects (a select on C itself becomes its true operand) ; br J(..)
//! J(exported select results): the instructions that use them, in order ; B's terminator
//! ```
//!
//! On the skipping path `C` is false, so every moved select would have picked its false
//! operand: that is the value `J` receives (for a select whose false operand is another
//! moved select, that one's false operand, and so on). The work moved is pure and touches
//! no memory, so the region only removes computation. The instructions that stay keep their
//! order except that those using region results move after the region; a plan is refused
//! when that would reorder a memory access with a store or call, or when an instruction
//! the region needs uses a region result. Inside a DO loop the region stays in the loop
//! range and is entered by a conditional jump, which the sequencer allows (PGR 4-44); the
//! skipping path pays a taken jump (PGR 4-16).

use crate::ir::*;
use crate::sink::{cost, movable};
use std::collections::{BTreeMap, BTreeSet};

/// Uses of values: (block, instruction index; `usize::MAX` for the terminator).
pub(crate) type Uses = BTreeMap<Value, Vec<(usize, usize)>>;

/// A region to form in one block (instruction indices of that block).
#[derive(Clone, Debug)]
pub(crate) struct Plan {
    pub cond: Value,
    /// Moved selects and work, ascending.
    pub inside: BTreeSet<usize>,
    /// Moved selects whose results are used after the region.
    pub exported: Vec<usize>,
    /// Instructions that stay but move after the region.
    pub after: BTreeSet<usize>,
    /// Estimated cycles of the moved work (selects not counted).
    pub work: u32,
    /// Selects on `cond` itself (removed: the region knows `cond`).
    pub removed: usize,
}

/// Uses of every value in `f`.
// TRLC-LINKS: REQ-TC-178
pub(crate) fn uses_map(f: &Function) -> Uses {
    let mut m: Uses = BTreeMap::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        let insts = b.insts.iter().enumerate();
        let args = insts.flat_map(|(k, i)| i.args.iter().map(move |a| (*a, k)));
        let term = b.term.uses().into_iter().map(|u| (u, usize::MAX));
        for (v, k) in args.chain(term) {
            m.entry(v).or_default().push((bi, k));
        }
    }
    m
}

/// `C` and the terms of the `or` tree that defines it.
// TRLC-LINKS: REQ-TC-178
fn implying(f: &Function, c: Value) -> BTreeSet<Value> {
    let defs: BTreeMap<Value, &Inst> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| i.result.map(|r| (r, i)))
        .collect();
    let mut out: BTreeSet<Value> = BTreeSet::new();
    let mut work = vec![c];
    while let Some(v) = work.pop() {
        if !out.insert(v) {
            continue;
        }
        if let Some(i) = defs
            .get(&v)
            .filter(|i| i.op == Opcode::Or && f.ty(v) == Type::I1)
        {
            work.extend(i.args.iter().copied());
        }
    }
    out
}

/// The region for condition `c` in block `b`, if one can be formed.
// TRLC-LINKS: REQ-TC-178
pub(crate) fn plan(f: &Function, (b, uses): (usize, &Uses), c: Value) -> Option<Plan> {
    let bd = &f.blocks[b];
    let leaves = implying(f, c);
    let mut sels: BTreeSet<usize> = (0..bd.insts.len())
        .filter(|k| bd.insts[*k].op == Opcode::Select && leaves.contains(&bd.insts[*k].args[0]))
        .collect();
    // A select whose own inputs use another moved select's result cannot move with it:
    // drop such selects and plan again.
    for _ in 0..4 {
        let p = attempt(f, (b, uses), (c, &leaves, &sels))?;
        let bad: BTreeSet<usize> = needed_by(bd, &p.inside)
            .intersection(&p.after)
            .copied()
            .collect();
        if bad.is_empty() {
            return memory_order_kept(bd, &p.inside, &p.after).then_some(p);
        }
        let keep: BTreeSet<usize> = sels
            .iter()
            .copied()
            .filter(|k| !reaches(bd, *k, &bad))
            .collect();
        if keep.len() == sels.len() {
            return None;
        }
        sels = keep;
    }
    None
}

/// The plan that moves exactly `sels` (and the work only they need), if any.
// TRLC-LINKS: REQ-TC-178
fn attempt(
    f: &Function,
    (b, uses): (usize, &Uses),
    (c, leaves, sels): (Value, &BTreeSet<Value>, &BTreeSet<usize>),
) -> Option<Plan> {
    if sels.is_empty() {
        return None;
    }
    let bd = &f.blocks[b];
    let inside = work_of(f, (b, uses), (sels, leaves));
    let exported: Vec<usize> = sels
        .iter()
        .copied()
        .filter(|k| escapes(bd, (b, uses), (&inside, *k)))
        .collect();
    let after = after_of(bd, &inside, &exported);
    // The branch into the region needs its condition before it.
    if after.iter().any(|k| bd.insts[*k].result == Some(c)) {
        return None;
    }
    let work = inside
        .iter()
        .filter(|k| !sels.contains(k))
        .map(|k| cost(&bd.insts[*k]))
        .sum();
    let removed = sels.iter().filter(|k| bd.insts[**k].args[0] == c).count();
    Some(Plan {
        cond: c,
        inside,
        exported,
        after,
        work,
        removed,
    })
}

/// Instruction `k` depends, through instructions of its block, on one in `bad`.
// TRLC-LINKS: REQ-TC-178
fn reaches(bd: &BlockData, k: usize, bad: &BTreeSet<usize>) -> bool {
    let one: BTreeSet<usize> = [k].into_iter().collect();
    !needed_by(bd, &one).is_disjoint(bad)
}

/// The selects and every movable instruction of block `b` whose uses all lie in the region
/// (never as the false operand of a moved select: the skipping path needs that value), other
/// than the condition's own `or` tree (`fixed`), which the branch needs.
// TRLC-LINKS: REQ-TC-178
fn work_of(
    f: &Function,
    (b, uses): (usize, &Uses),
    (sels, fixed): (&BTreeSet<usize>, &BTreeSet<Value>),
) -> BTreeSet<usize> {
    let bd = &f.blocks[b];
    let mut inside = sels.clone();
    for k in (0..bd.insts.len()).rev().filter(|k| !sels.contains(k)) {
        let i = &bd.insts[k];
        if !movable(f, i) || i.result.is_some_and(|r| fixed.contains(&r)) {
            continue;
        }
        let r = i.result.unwrap();
        let us = uses.get(&r).map(|v| v.as_slice()).unwrap_or(&[]);
        let falls = |u: usize| sels.contains(&u) && bd.insts[u].args[2] == r;
        let ok = |(ub, uk): &(usize, usize)| *ub == b && inside.contains(uk) && !falls(*uk);
        if !us.is_empty() && us.iter().all(ok) {
            inside.insert(k);
        }
    }
    inside
}

/// Moved select `k` has a use outside the region.
// TRLC-LINKS: REQ-TC-178
fn escapes(
    bd: &BlockData,
    (b, uses): (usize, &Uses),
    (inside, k): (&BTreeSet<usize>, usize),
) -> bool {
    let r = bd.insts[k].result.unwrap();
    let us = uses.get(&r).map(|v| v.as_slice()).unwrap_or(&[]);
    us.iter().any(|(ub, uk)| *ub != b || !inside.contains(uk))
}

/// Instructions outside the region that use, directly or through each other, an exported
/// result: they follow the region.
// TRLC-LINKS: REQ-TC-178
fn after_of(bd: &BlockData, inside: &BTreeSet<usize>, exported: &[usize]) -> BTreeSet<usize> {
    let mut late: BTreeSet<Value> = exported
        .iter()
        .map(|k| bd.insts[*k].result.unwrap())
        .collect();
    let mut after = BTreeSet::new();
    for (k, i) in bd
        .insts
        .iter()
        .enumerate()
        .filter(|(k, _)| !inside.contains(k))
    {
        if i.args.iter().any(|a| late.contains(a)) {
            after.insert(k);
            late.extend(i.result);
        }
    }
    after
}

/// Instructions outside the region that region instructions use, transitively.
// TRLC-LINKS: REQ-TC-178
fn needed_by(bd: &BlockData, inside: &BTreeSet<usize>) -> BTreeSet<usize> {
    let pos: BTreeMap<Value, usize> = bd
        .insts
        .iter()
        .enumerate()
        .filter_map(|(k, i)| i.result.map(|r| (r, k)))
        .collect();
    let mut need = BTreeSet::new();
    let mut work: Vec<usize> = inside.iter().copied().collect();
    while let Some(k) = work.pop() {
        let deps = bd.insts[k].args.iter().filter_map(|a| pos.get(a));
        let fresh: Vec<usize> = deps
            .filter(|d| !inside.contains(*d) && need.insert(**d))
            .copied()
            .collect();
        work.extend(fresh);
    }
    need
}

/// How an instruction touches memory or the world: 0 none, 1 plain load, 2 anything else.
// TRLC-LINKS: REQ-TC-178
fn effect(i: &Inst) -> u8 {
    match i.op {
        Opcode::Load if !i.flags.vol => 1,
        Opcode::Load => 2,
        o if o.has_side_effects() => 2,
        _ => 0,
    }
}

/// No instruction moved after the region was before an instruction that stays before it,
/// when both touch memory and one of them is more than a plain load.
// TRLC-LINKS: REQ-TC-178
fn memory_order_kept(bd: &BlockData, inside: &BTreeSet<usize>, after: &BTreeSet<usize>) -> bool {
    let mut strongest_moved = 0u8;
    for (k, i) in bd
        .insts
        .iter()
        .enumerate()
        .filter(|(k, _)| !inside.contains(k))
    {
        let e = effect(i);
        if after.contains(&k) {
            strongest_moved = strongest_moved.max(e);
        } else if e > 0 && strongest_moved > 0 && e.max(strongest_moved) > 1 {
            return false;
        }
    }
    true
}

/// Forms the region `p` in block `b` (see the module documentation), tagging the branch with
/// `branch_prob` when the region is a rare held-state event.
// TRLC-LINKS: REQ-TC-178, REQ-TC-612
pub(crate) fn form(f: &mut Function, (b, branch_prob): (usize, Option<u16>), p: &Plan) {
    let old = std::mem::take(&mut f.blocks[b].insts);
    let skip = skip_values(&old, p);
    let (region, out) = region_insts(f, &old, p);
    let head: Vec<Inst> = keep(&old, |k| !p.inside.contains(&k) && !p.after.contains(&k));
    let tail: Vec<Inst> = keep(&old, |k| p.after.contains(&k));
    let params: Vec<Value> = p.exported.iter().map(|k| old[*k].result.unwrap()).collect();
    let term = std::mem::replace(&mut f.blocks[b].term, Term::Open);
    let (prob, wcet_guard) = take_term_marks(&mut f.blocks[b]);
    let j = f.add_block();
    *f.block_mut(j) = BlockData {
        params,
        insts: tail,
        term,
        loop_count: None,
        prob,
        wcet_guard,
        private: Vec::new(),
    };
    let to_j = |args: Vec<Value>| Target { block: j, args };
    let r = f.add_block();
    *f.block_mut(r) = BlockData {
        params: vec![],
        insts: region,
        term: Term::Br(to_j(out)),
        loop_count: None,
        prob: None,
        wcet_guard: None,
        private: Vec::new(),
    };
    let to_r = Target {
        block: r,
        args: vec![],
    };
    let bd = &mut f.blocks[b];
    bd.insts = head;
    bd.prob = branch_prob;
    bd.term = Term::CondBr(p.cond, to_r, to_j(skip));
}

/// The marks of `bd` that belong to its terminator, taken out of the block because the
/// terminator moves to the join block: the `cbr` probability and a guard test mark (a
/// fallback mark stays with the landing block).
// TRLC-LINKS: REQ-TC-178, REQ-TC-160
pub(crate) fn take_term_marks(
    bd: &mut BlockData,
) -> (Option<u16>, Option<crate::guard::WcetGuard>) {
    let test = bd
        .wcet_guard
        .filter(|g| matches!(g.role, crate::guard::GuardRole::Test));
    if test.is_some() {
        bd.wcet_guard = None;
    }
    (bd.prob.take(), test)
}

/// The instructions of `old` whose index satisfies `pick`, in order.
// TRLC-LINKS: REQ-TC-178
fn keep(old: &[Inst], pick: impl Fn(usize) -> bool) -> Vec<Inst> {
    old.iter()
        .enumerate()
        .filter(|(k, _)| pick(*k))
        .map(|(_, i)| i.clone())
        .collect()
}

/// What each exported select gives on the skipping path: its false operand, followed
/// through moved selects.
// TRLC-LINKS: REQ-TC-178
fn skip_values(old: &[Inst], p: &Plan) -> Vec<Value> {
    let moved: BTreeMap<Value, &Inst> = p
        .inside
        .iter()
        .filter(|k| old[**k].op == Opcode::Select)
        .map(|k| (old[*k].result.unwrap(), &old[*k]))
        .collect();
    let skip = |mut v: Value| {
        while let Some(s) = moved.get(&v) {
            v = s.args[2];
        }
        v
    };
    p.exported
        .iter()
        .map(|k| skip(old[*k].result.unwrap()))
        .collect()
}

/// The region's instructions (selects on the condition replaced by their true operand,
/// exported results renamed) and the values it passes to the join.
// TRLC-LINKS: REQ-TC-178
fn region_insts(f: &mut Function, old: &[Inst], p: &Plan) -> (Vec<Inst>, Vec<Value>) {
    let mut map: BTreeMap<Value, Value> = BTreeMap::new();
    let mut out = Vec::new();
    for k in &p.inside {
        let mut i = old[*k].clone();
        for a in &mut i.args {
            *a = *map.get(a).unwrap_or(a);
        }
        let r = i.result.unwrap();
        if i.op == Opcode::Select && i.args[0] == p.cond {
            map.insert(r, i.args[1]);
            continue;
        }
        if p.exported.contains(k) {
            let n = f.new_value(f.ty(r));
            map.insert(r, n);
            i.result = Some(n);
        }
        out.push(i);
    }
    let passed = p
        .exported
        .iter()
        .map(|k| {
            let r = old[*k].result.unwrap();
            *map.get(&r).unwrap_or(&r)
        })
        .collect();
    (out, passed)
}
