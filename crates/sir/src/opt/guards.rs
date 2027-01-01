// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Jump threading of repeated guards: two successive diamonds that test the same operands
//! become one (docs/architecture.md).

use super::cleanup::{merge_blocks, remove_unreachable};
use super::util::{int_consts, subst_block};
use crate::ir::*;
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-204
/// Thread two successive diamonds testing the same SSA operands. Move the
/// first join's parameters to the second join only if all uses remain dominated.
pub(super) fn thread_equal_guards(f: &mut Function) -> bool {
    let cfg = Cfg {
        f,
        dom: idoms(f),
        preds: f.preds(),
    };
    let Some(plan) = (0..f.blocks.len()).find_map(|idx| cfg.plan(idx)) else {
        return false;
    };
    match plan {
        Plan::Tail(tail) => duplicate_tail(f, tail),
        Plan::Join(join) => join_diamonds(f, join),
    }
    true
}

/// A function with its dominators and predecessors.
struct Cfg<'a> {
    f: &'a Function,
    dom: Vec<Option<Block>>,
    preds: Vec<Vec<Block>>,
}

/// Block `mid` ends in `cmp; cbr`, and its immediate dominator `first` decided the same
/// compare. `taken` and `skipped`: the blocks that `first` chose between.
struct Repeat<'a> {
    first: Block,
    mid: Block,
    prefix: &'a [Inst],
    test: Value,
    taken: Block,
    skipped: Block,
    yes: &'a Target,
    no: &'a Target,
}

/// The change for one repeated test.
enum Plan {
    Tail(Tail),
    Join(Join),
}

/// The small body of `mid` runs on both paths: `left` gets a copy with the parameters replaced
/// by `args` and goes on to `take`, the other path keeps `mid` and goes on to `tail`.
struct Tail {
    first: Block,
    mid: Block,
    left: Block,
    args: Vec<Value>,
    take: Target,
    tail: Target,
}

/// The diamonds meet in `join`, which takes over the parameters of `mid` with the values that
/// the exits `exits` of the two paths bring.
struct Join {
    mid: Block,
    join: Block,
    exits: [(Block, Vec<Value>); 2],
    left: (Block, Target),
    skip: (Block, Target),
}

// TRLC-LINKS: REQ-TC-204
/// The values that block `b` reads.
fn reads(b: &BlockData) -> impl Iterator<Item = Value> + '_ {
    b.insts
        .iter()
        .flat_map(|i| &i.args)
        .copied()
        .chain(b.term.uses())
}

// TRLC-LINKS: REQ-TC-204
/// Whether a block other than `own` reads a value that `is` accepts.
fn read_elsewhere(f: &Function, own: Block, is: impl Fn(Value) -> bool) -> bool {
    f.blocks
        .iter()
        .enumerate()
        .any(|(k, b)| k != own.0 as usize && reads(b).any(&is))
}

// TRLC-LINKS: REQ-TC-204
/// The compare of a block that branches on it over edges without arguments.
fn plain_test(b: &BlockData) -> Option<(&Inst, &Target, &Target)> {
    let (Term::CondBr(c, yes, no), Some(cmp)) = (&b.term, b.insts.last()) else {
        return None;
    };
    let test = cmp.op == Opcode::Cmp && cmp.result == Some(*c);
    let plain = yes.args.is_empty() && no.args.is_empty();
    (test && plain && b.wcet_guard.is_none()).then_some((cmp, yes, no))
}

// TRLC-LINKS: REQ-TC-204
/// `i` computes the value `v` exactly as `cmp` does.
fn same_compare(i: &Inst, v: Value, cmp: &Inst) -> bool {
    i.result == Some(v)
        && (i.op, &i.imm, &i.args, i.flags) == (cmp.op, &cmp.imm, &cmp.args, cmp.flags)
}

impl<'a> Cfg<'a> {
    // TRLC-LINKS: REQ-TC-204
    fn plan(&self, idx: usize) -> Option<Plan> {
        let r = self.repeated(Block(idx as u32))?;
        if r.prefix.is_empty() {
            self.join(&r).map(Plan::Join)
        } else {
            self.tail(&r).map(Plan::Tail)
        }
    }

    // TRLC-LINKS: REQ-TC-204
    /// The [`Repeat`] that block `mid` is.
    fn repeated(&self, mid: Block) -> Option<Repeat<'a>> {
        let data = self.f.block(mid);
        let (cmp, yes, no) = plain_test(data)?;
        let first = self.dom[mid.0 as usize]?;
        let Term::CondBr(prev, a, b) = &self.f.block(first).term else {
            return None;
        };
        let decided = self.f.block(first).insts.iter();
        if !decided.clone().any(|i| same_compare(i, *prev, cmp)) {
            return None;
        }
        let only_child =
            |child: Block, parent| child != Block(0) && self.preds[child.0 as usize] == [parent];
        let edges = [(a, first), (b, first), (yes, mid), (no, mid)];
        if !edges.iter().all(|(t, parent)| only_child(t.block, *parent)) {
            return None;
        }
        Some(Repeat {
            first,
            mid,
            prefix: &data.insts[..data.insts.len() - 1],
            test: cmp.result?,
            taken: a.block,
            skipped: b.block,
            yes,
            no,
        })
    }

    // TRLC-LINKS: REQ-TC-204
    /// The two ways into `join`: the end of the region that `yes` dominates with the values it
    /// brings, and those that block `no` brings.
    fn exits(&self, join: Block, (yes, no): (Block, Block)) -> Option<(Block, [Vec<Value>; 2])> {
        let other = match self.preds[join.0 as usize][..] {
            [a, b] if a == no => b,
            [a, b] if b == no => a,
            _ => return None,
        };
        if !dominates(&self.dom, yes, other) {
            return None;
        }
        let brings = |b: Block| match &self.f.block(b).term {
            Term::Br(t) => Some(t.args.clone()),
            _ => None,
        };
        Some((other, [brings(other)?, brings(no)?]))
    }

    // TRLC-LINKS: REQ-TC-204
    /// A small shared store may consume the join parameter before the
    /// repeated test. Keep it on both paths, in the original order. No
    /// definition from the join may be needed after the split.
    fn tail(&self, r: &Repeat) -> Option<Tail> {
        use Opcode::*;
        let (_, [_, args]) = self.exits(r.mid, (r.skipped, r.taken))?;
        let mid = self.f.block(r.mid);
        let copies = |i: &Inst| matches!(i.op, Load | PtrAdd | Conv | Store);
        if mid.loop_count.is_some() || r.prefix.len() > 4 || !r.prefix.iter().all(copies) {
            return None;
        }
        let results = mid.insts.iter().filter_map(|i| i.result);
        let local: BTreeSet<_> = mid.params.iter().copied().chain(results).collect();
        if read_elsewhere(self.f, r.mid, |v| local.contains(&v)) {
            return None;
        }
        Some(Tail {
            first: r.first,
            mid: r.mid,
            left: r.taken,
            args,
            take: r.yes.clone(),
            tail: r.no.clone(),
        })
    }

    // TRLC-LINKS: REQ-TC-204
    /// The [`Join`] of a repeated test that is alone in its block.
    fn join(&self, r: &Repeat) -> Option<Join> {
        let Term::Br(end) = &self.f.block(r.no.block).term else {
            return None;
        };
        let join = end.block;
        if self.dom[join.0 as usize] != Some(r.mid) {
            return None;
        }
        let (left, [x, y]) = self.exits(r.mid, (r.taken, r.skipped))?;
        let (right, _) = self.exits(join, (r.yes.block, r.no.block))?;
        if read_elsewhere(self.f, r.mid, |v| v == r.test) || self.needs_params(r.mid, join) {
            return None;
        }
        Some(Join {
            mid: r.mid,
            join,
            exits: [(right, x), (r.no.block, y)],
            left: (left, r.yes.clone()),
            skip: (r.skipped, r.no.clone()),
        })
    }

    // TRLC-LINKS: REQ-TC-204
    /// Whether a block that `join` does not dominate reads a parameter of `mid`.
    fn needs_params(&self, mid: Block, join: Block) -> bool {
        let params = &self.f.block(mid).params;
        self.f.blocks.iter().enumerate().any(|(k, b)| {
            reads(b).any(|v| params.contains(&v)) && !dominates(&self.dom, join, Block(k as u32))
        })
    }
}

// TRLC-LINKS: REQ-TC-204
fn duplicate_tail(f: &mut Function, t: Tail) {
    let mut copy = f.block(t.mid).clone();
    copy.insts.pop();
    copy.term = Term::Br(t.take);
    let mut map: BTreeMap<_, _> = copy.params.drain(..).zip(t.args).collect();
    for v in copy.insts.iter_mut().filter_map(|i| i.result.as_mut()) {
        let fresh = f.new_value(f.ty(*v));
        map.insert(*v, fresh);
        *v = fresh;
    }
    subst_block(&mut copy, &map);
    let left = f.block_mut(t.left);
    left.insts.extend(copy.insts);
    left.term = copy.term;
    let mid = f.block_mut(t.mid);
    mid.insts.pop();
    mid.term = Term::Br(t.tail);
    mid.prob = None;
    bypass_constant_guard(f, t.first);
    merge_blocks(f);
}

// TRLC-LINKS: REQ-TC-204
fn join_diamonds(f: &mut Function, j: Join) {
    let params = std::mem::take(&mut f.block_mut(j.mid).params);
    f.block_mut(j.join).params.extend(params);
    for (exit, args) in j.exits {
        let Term::Br(t) = &mut f.block_mut(exit).term else {
            unreachable!()
        };
        t.args.extend(args);
    }
    for (block, to) in [j.skip, j.left] {
        f.block_mut(block).term = Term::Br(to);
    }
    remove_unreachable(f);
}

/// A block that holds only `c = cmp.ne param, rhs; cbr c, yes, no`, and nothing else reads
/// either value.
struct ConstGuard {
    rhs: Value,
    yes: Target,
    no: Target,
}

// TRLC-LINKS: REQ-TC-204
fn constant_guard(f: &Function, first: Block) -> Option<ConstGuard> {
    let b = f.block(first);
    let (cmp, yes, no) = plain_test(b)?;
    let ([p], [_]) = (&b.params[..], &b.insts[..]) else {
        return None;
    };
    let moves = first != Block(0) && b.loop_count.is_none();
    let word = matches!(f.ty(*p), Type::I32 | Type::U32);
    let differs = (&cmp.imm, cmp.args[0]) == (&Imm::Cond(Cond::Ne), *p);
    let values = [Some(*p), cmp.result];
    let private = !read_elsewhere(f, first, |v| values.contains(&Some(v)));
    let guard = word && differs;
    (moves && guard && private).then(|| ConstGuard {
        rhs: cmp.args[1],
        yes: yes.clone(),
        no: no.clone(),
    })
}

// TRLC-LINKS: REQ-TC-204
/// The jumps of `f` to block `to`.
fn jumps_to(f: &mut Function, to: Block) -> impl Iterator<Item = &mut Target> {
    let terms = f.blocks.iter_mut().map(|b| &mut b.term);
    terms.filter_map(move |t| match t {
        Term::Br(t) if t.block == to => Some(t),
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-204
/// After threading, the first test may be the only use of a materialized
/// boolean. Send each constant incoming edge straight to its known target.
fn bypass_constant_guard(f: &mut Function, first: Block) {
    let Some(guard) = constant_guard(f, first) else {
        return;
    };
    let constants = int_consts(f);
    let Some(&rhs) = constants.get(&guard.rhs) else {
        return;
    };
    let target = |lhs: i64| match lhs as u32 == rhs as u32 {
        true => guard.no.clone(),
        false => guard.yes.clone(),
    };
    for t in jumps_to(f, first) {
        if let Some(&lhs) = constants.get(&t.args[0]) {
            *t = target(lhs);
        }
    }
    remove_unreachable(f);
}

#[cfg(test)]
#[path = "guards_tests.rs"]
mod tests;
