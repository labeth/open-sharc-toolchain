// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Natural loops with a dedicated preheader and one exit edge, and copies of them: the
//! shared machinery of loop unswitching ([`crate::unswitch`]) and the late select passes
//! ([`crate::sink`]).
//!
//! A [`Loop`] here is innermost: header `h`, one entry block `pre` ending in `br h(..)`,
//! latches dominated by `h`, no other cycle inside, and exactly one edge leaving the body.
//! [`copy_loop`] duplicates the body; both copies leave through their own argument-free stub
//! into a join block whose parameters replace every use of a loop value after the loop.
//! Each copy keeps the block data (`#pragma loop_count`) and becomes a hardware loop of its
//! own, under the same DO-loop rules as the original (PGR 4-55..4-59).

use crate::ir::*;
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// An innermost natural loop with a dedicated preheader and a single exit edge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Loop {
    pub header: usize,
    /// The only predecessor outside the body; ends in `br header(..)`.
    pub pre: usize,
    pub body: BTreeSet<usize>,
    /// The block whose terminator leaves the body, and the block it leaves to.
    pub exit: (usize, usize),
}

/// A copy made by [`copy_loop`]: block and value maps from the original to the copy.
#[derive(Clone, Debug, Default)]
pub(crate) struct LoopCopy {
    pub blocks: BTreeMap<usize, usize>,
    pub vals: BTreeMap<Value, Value>,
    /// The copy's exit stub.
    pub exit: usize,
}

impl LoopCopy {
    /// The copy of the loop `l` as a [`Loop`] entered from `pre`.
    // TRLC-LINKS: REQ-TC-177
    pub fn as_loop(&self, l: &Loop, pre: usize) -> Loop {
        Loop {
            header: self.blocks[&l.header],
            pre,
            body: l.body.iter().map(|b| self.blocks[b]).collect(),
            exit: (self.blocks[&l.exit.0], self.exit),
        }
    }
}

/// The innermost loops of `f` that have a dedicated preheader and one exit edge.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
pub(crate) fn innermost_loops(f: &Function) -> Vec<Loop> {
    let idom = idoms(f);
    let preds = f.preds();
    (1..f.blocks.len())
        .filter_map(|h| loop_at(f, (&idom, &preds), h))
        .collect()
}

/// The loop headed by `h` with the required shape, inner loops allowed (a whole nest).
// TRLC-LINKS: REQ-TC-495
pub(crate) fn nest_at(f: &Function, h: usize) -> Option<Loop> {
    let idom = idoms(f);
    let preds = f.preds();
    shaped_at(f, (&idom, &preds), (h, false))
}

/// The loop headed by `h`, if it has the required shape.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn loop_at(
    f: &Function,
    (idom, preds): (&[Option<Block>], &[Vec<Block>]),
    h: usize,
) -> Option<Loop> {
    shaped_at(f, (idom, preds), (h, true))
}

/// The loop headed by `h` with a dedicated preheader and one exit edge, innermost if
/// `inner`.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178, REQ-TC-495
fn shaped_at(
    f: &Function,
    (idom, preds): (&[Option<Block>], &[Vec<Block>]),
    (h, inner): (usize, bool),
) -> Option<Loop> {
    let hb = Block(h as u32);
    let (latches, entries): (Vec<usize>, Vec<usize>) = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .partition(|p| idom[*p].is_some() && dominates(idom, hb, Block(*p as u32)));
    if latches.is_empty() || entries.len() != 1 {
        return None;
    }
    let pre = entries[0];
    let pre_ok = matches!(&f.blocks[pre].term, Term::Br(t) if t.block == hb);
    let body = body_of(preds, h, &latches);
    if !pre_ok || (inner && !innermost(f, (idom, &body), h)) {
        return None;
    }
    let exit = single_exit(f, &body)?;
    Some(Loop {
        header: h,
        pre,
        body,
        exit,
    })
}

/// The blocks that reach a latch without passing the header, and the header.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
pub(crate) fn body_of(preds: &[Vec<Block>], h: usize, latches: &[usize]) -> BTreeSet<usize> {
    let mut body: BTreeSet<usize> = latches.iter().copied().collect();
    body.insert(h);
    let mut work: Vec<usize> = latches.iter().copied().filter(|l| *l != h).collect();
    while let Some(x) = work.pop() {
        let fresh: Vec<usize> = preds[x]
            .iter()
            .map(|p| p.0 as usize)
            .filter(|p| body.insert(*p))
            .collect();
        work.extend(fresh);
    }
    body
}

/// No edge inside `body` goes back to a block that dominates its source, except to `h`.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn innermost(f: &Function, (idom, body): (&[Option<Block>], &BTreeSet<usize>), h: usize) -> bool {
    body.iter().all(|b| {
        f.blocks[*b].term.targets().iter().all(|t| {
            let x = t.block.0 as usize;
            x == h || !body.contains(&x) || !dominates(idom, t.block, Block(*b as u32))
        })
    })
}

/// The one (block, target) edge that leaves `body`.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn single_exit(f: &Function, body: &BTreeSet<usize>) -> Option<(usize, usize)> {
    let mut out = body.iter().flat_map(|b| {
        f.blocks[*b]
            .term
            .targets()
            .into_iter()
            .map(move |t| (*b, t.block.0 as usize))
            .filter(|(_, x)| !body.contains(x))
            .collect::<Vec<_>>()
    });
    let e = out.next()?;
    out.next().is_none().then_some(e)
}

/// Number of instructions of the loop.
// TRLC-LINKS: REQ-TC-177
pub(crate) fn size(f: &Function, l: &Loop) -> usize {
    l.body.iter().map(|b| f.blocks[*b].insts.len()).sum()
}

/// Values defined in the body (block parameters and results).
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
pub(crate) fn defined_in(f: &Function, body: &BTreeSet<usize>) -> BTreeSet<Value> {
    body.iter()
        .flat_map(|b| {
            let bd = &f.blocks[*b];
            bd.params
                .iter()
                .copied()
                .chain(bd.insts.iter().filter_map(|i| i.result))
        })
        .collect()
}

/// Every value an instruction or terminator of block `b` reads.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178, REQ-TC-303
pub(crate) fn uses_of_block(b: &BlockData) -> Vec<Value> {
    let mut us: Vec<Value> = b
        .insts
        .iter()
        .flat_map(|i| i.args.iter().copied())
        .collect();
    us.extend(b.term.uses());
    us
}

/// Loop values read after the loop, in a stable order.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn used_after(f: &Function, l: &Loop) -> Vec<Value> {
    let defs = defined_in(f, &l.body);
    let mut out: Vec<Value> = Vec::new();
    let outside = f
        .blocks
        .iter()
        .enumerate()
        .filter(|(bi, _)| !l.body.contains(bi));
    for u in outside.flat_map(|(_, b)| uses_of_block(b)) {
        if defs.contains(&u) && !out.contains(&u) {
            out.push(u);
        }
    }
    out
}

/// Replaces values by `map` in every instruction and terminator of block `b`.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
pub(crate) fn subst_in(b: &mut BlockData, map: &BTreeMap<Value, Value>) {
    let get = |v: &mut Value| {
        if let Some(n) = map.get(v) {
            *v = *n;
        }
    };
    for i in &mut b.insts {
        i.args.iter_mut().for_each(get);
    }
    match &mut b.term {
        Term::CondBr(c, ..) | Term::Switch(c, ..) => get(c),
        Term::Ret(Some(r)) => get(r),
        _ => {}
    }
    for t in b.term.targets_mut() {
        t.args.iter_mut().for_each(get);
    }
}

/// A new block with no instructions ending in `br to(args)`.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn jump_block(f: &mut Function, params: Vec<Value>, to: Target) -> usize {
    let b = f.add_block();
    let bd = f.block_mut(b);
    bd.params = params;
    bd.term = Term::Br(to);
    b.0 as usize
}

/// Gives the loop its own exit stub and a join after it: `exiting -> stub(args) -> join(args,
/// loop values used later) -> exit(args)`; uses of loop values after the loop read the join's
/// parameters. Returns (stub, join, the loop values passed to the join).
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn split_exit(f: &mut Function, l: &mut Loop) -> (usize, usize, Vec<Value>) {
    let outs = used_after(f, l);
    let (xb, x) = l.exit;
    let edge_args: Vec<Value> = exit_target(f, l).args.clone();
    let fresh = |f: &mut Function, vs: &[Value]| -> Vec<Value> {
        vs.iter().map(|v| f.new_value(f.ty(*v))).collect()
    };
    let j_args = fresh(f, &edge_args);
    let j_outs = fresh(f, &outs);
    let j_params: Vec<Value> = j_args.iter().chain(&j_outs).copied().collect();
    let to_x = Target {
        block: Block(x as u32),
        args: j_args,
    };
    let join = jump_block(f, j_params, to_x);
    let map: BTreeMap<Value, Value> = outs.iter().copied().zip(j_outs).collect();
    for (bi, b) in f.blocks.iter_mut().enumerate() {
        if !l.body.contains(&bi) && bi != join {
            subst_in(b, &map);
        }
    }
    let stub = exit_stub(f, (join, &edge_args), &outs);
    retarget_exit(f, (xb, x), stub);
    (stub, join, outs)
}

/// The exit edge's target of the loop.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn exit_target<'f>(f: &'f Function, l: &Loop) -> &'f Target {
    let (xb, x) = l.exit;
    let ts = f.blocks[xb].term.targets();
    ts.into_iter().find(|t| t.block.0 as usize == x).unwrap()
}

/// A stub with parameters typed like `edge_args`, passing them and `outs` to `join`.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn exit_stub(f: &mut Function, (join, edge_args): (usize, &[Value]), outs: &[Value]) -> usize {
    let ps: Vec<Value> = edge_args.iter().map(|v| f.new_value(f.ty(*v))).collect();
    let args: Vec<Value> = ps.iter().chain(outs).copied().collect();
    jump_block(
        f,
        ps,
        Target {
            block: Block(join as u32),
            args,
        },
    )
}

/// Points the edge `xb -> x` at `to`.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn retarget_exit(f: &mut Function, (xb, x): (usize, usize), to: usize) {
    for t in f.blocks[xb].term.targets_mut() {
        if t.block.0 as usize == x {
            t.block = Block(to as u32);
        }
    }
}

/// Fresh values for every value the body defines.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn fresh_values(f: &mut Function, l: &Loop) -> BTreeMap<Value, Value> {
    let defs: Vec<Value> = defined_in(f, &l.body).into_iter().collect();
    defs.into_iter()
        .map(|v| (v, f.new_value(f.ty(v))))
        .collect()
}

/// Copies the body of `l` after making its exit a stub + join ([`split_exit`]); the copy
/// leaves through its own stub into the same join. The copy is not entered yet. `l` is
/// updated to the loop's new exit edge (into its stub).
// TRLC-LINKS: REQ-TC-177
pub(crate) fn copy_loop(f: &mut Function, l: &mut Loop) -> LoopCopy {
    let (stub, join, outs) = split_exit(f, l);
    l.exit = (l.exit.0, stub);
    let vals = fresh_values(f, l);
    let base = f.blocks.len();
    let blocks: BTreeMap<usize, usize> = l
        .body
        .iter()
        .enumerate()
        .map(|(n, b)| (*b, base + n))
        .collect();
    for b in l.body.clone() {
        let nb = copy_block(&f.blocks[b], &vals, &blocks);
        f.blocks.push(nb);
    }
    let couts: Vec<Value> = outs.iter().map(|v| vals[v]).collect();
    let edge_args = exit_target(f, l).args.clone();
    let cstub = exit_stub(f, (join, &edge_args), &couts);
    retarget_exit(f, (blocks[&l.exit.0], stub), cstub);
    LoopCopy {
        blocks,
        vals,
        exit: cstub,
    }
}

/// A copy of the blocks `body` with fresh values, appended to `f` and not entered: branches
/// inside `body` go to the copies, branches out of it to the same blocks as before.
/// Returns the block map from the original to the copy.
// TRLC-LINKS: REQ-TC-1225
pub(crate) fn copy_body(f: &mut Function, body: &BTreeSet<usize>) -> BTreeMap<usize, usize> {
    let defs: Vec<Value> = defined_in(f, body).into_iter().collect();
    let vals: BTreeMap<Value, Value> = defs
        .into_iter()
        .map(|v| (v, f.new_value(f.ty(v))))
        .collect();
    let base = f.blocks.len();
    let blocks: BTreeMap<usize, usize> = body
        .iter()
        .enumerate()
        .map(|(n, b)| (*b, base + n))
        .collect();
    for b in body {
        let nb = copy_block(&f.blocks[*b], &vals, &blocks);
        f.blocks.push(nb);
    }
    blocks
}

/// Block `b` with values renamed by `vals` and branch targets inside the copy by `blocks`.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn copy_block(
    b: &BlockData,
    vals: &BTreeMap<Value, Value>,
    blocks: &BTreeMap<usize, usize>,
) -> BlockData {
    let mut nb = b.clone();
    let get = |v: &Value| *vals.get(v).unwrap_or(v);
    nb.params = nb.params.iter().map(get).collect();
    for i in &mut nb.insts {
        i.result = i.result.as_ref().map(get);
    }
    subst_in(&mut nb, vals);
    for t in nb.term.targets_mut() {
        if let Some(n) = blocks.get(&(t.block.0 as usize)) {
            t.block = Block(*n as u32);
        }
    }
    nb
}

/// The preheader's branch into the loop: `br header(args)`.
// TRLC-LINKS: REQ-TC-177
pub(crate) fn entry_args(f: &Function, l: &Loop) -> Vec<Value> {
    match &f.blocks[l.pre].term {
        Term::Br(t) => t.args.clone(),
        _ => unreachable!("a Loop's preheader ends in br"),
    }
}

/// Makes the preheader of `l` choose between the copy `c` and the original on `test`: the
/// preheader ends `cbr test, P1, P0`, with new preheaders `P1: br copy(args)` and `P0: br
/// original(args)`. Returns (P1, P0).
// TRLC-LINKS: REQ-TC-177
pub(crate) fn branch_to_copy(
    f: &mut Function,
    (l, c): (&Loop, &LoopCopy),
    test: Value,
) -> (usize, usize) {
    let args = entry_args(f, l);
    let to = |h: usize| Target {
        block: Block(h as u32),
        args: args.clone(),
    };
    let p1 = jump_block(f, vec![], to(c.blocks[&l.header]));
    let p0 = jump_block(f, vec![], to(l.header));
    let t = |b: usize| Target {
        block: Block(b as u32),
        args: vec![],
    };
    f.blocks[l.pre].term = Term::CondBr(test, t(p1), t(p0));
    (p1, p0)
}

/// A new single entry `E(params): br header(params)` for the copy headed by `ch`, which its
/// preheader `p1` (`br ch(args)`) now branches to; other blocks may branch to `E` too and the
/// copy keeps one entry block. Returns `E`.
// TRLC-LINKS: REQ-TC-1283
pub(crate) fn copy_entry(f: &mut Function, p1: usize, ch: usize) -> usize {
    let tys: Vec<Type> = f.blocks[ch].params.iter().map(|v| f.ty(*v)).collect();
    let ys: Vec<Value> = tys.into_iter().map(|t| f.new_value(t)).collect();
    let e = jump_block(
        f,
        ys.clone(),
        Target {
            block: Block(ch as u32),
            args: ys,
        },
    );
    for t in f.blocks[p1].term.targets_mut() {
        t.block = Block(e as u32);
    }
    e
}

/// The blocks of `l` that branch back to its header.
// TRLC-LINKS: REQ-TC-1283
pub(crate) fn latches(f: &Function, l: &Loop) -> Vec<usize> {
    l.body
        .iter()
        .copied()
        .filter(|b| {
            f.blocks[*b]
                .term
                .targets()
                .iter()
                .any(|t| t.block.0 as usize == l.header)
        })
        .collect()
}

/// Points every back edge `latch -> header(args)` of `l` at `to(args)`.
// TRLC-LINKS: REQ-TC-1283
pub(crate) fn retarget_back_edges(f: &mut Function, l: &Loop, to: usize) {
    for lb in latches(f, l) {
        retarget(f, lb, (l.header, to));
    }
}

/// Points the branches of block `b` to `from` at `to`, with the same arguments.
// TRLC-LINKS: REQ-TC-1283
pub(crate) fn retarget(f: &mut Function, b: usize, (from, to): (usize, usize)) {
    let targets = f.blocks[b].term.targets_mut().into_iter();
    for t in targets.filter(|t| t.block.0 as usize == from) {
        t.block = Block(to as u32);
    }
}
