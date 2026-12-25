// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The first round of a loop: whether it begins ([`first_round`]), and a way around the loop for
//! when it does not ([`lead_around`]), so that a pass can put accesses of the round before the
//! loop and behind it (ISO C11 5.1.2.4: a loop without a round stores nothing).

use super::cleanup::try_fold_inst;
use super::promote::LoopMem;
use super::util::{bare_block, int_consts, subst};
use crate::ir::*;
use crate::loopcopy::{subst_in, uses_of_block};
use crate::region::take_term_marks;
use crate::verify::idoms;
use std::collections::{BTreeMap, BTreeSet};

/// Whether the first round of a loop begins, as its entry block can tell.
pub(super) enum FirstRound {
    /// It always does.
    Sure,
    /// This tells.
    Test(RoundTest),
}

/// The test for the first round of a loop, and the way around the loop when it does not begin.
pub(super) struct RoundTest {
    /// Compute `cond` at the end of the entry block.
    pub(super) insts: Vec<Inst>,
    pub(super) cond: Value,
    /// What `cond` is when the round begins.
    pub(super) on: bool,
    /// The block to which the header leaves the loop.
    pub(super) exit: usize,
    /// What the header passes to `exit` when no round begins, and behind it what `outs` are.
    pub(super) args: Vec<Value>,
    /// The values of the loop that blocks outside it use.
    pub(super) outs: Vec<Value>,
}

// TRLC-LINKS: REQ-TC-1621
/// The test of `lm`'s header on the values that enter the loop. `None` when the header does
/// not end in a test, the test needs more than arithmetic and loads, or no way leads around.
pub(super) fn first_round(f: &mut Function, lm: &LoopMem) -> Option<FirstRound> {
    let hb = &f.blocks[lm.h];
    let (Term::CondBr(cond, yes, no), Term::Br(entry)) = (&hb.term, &f.blocks[lm.e].term) else {
        return None;
    };
    let (cond, on) = (*cond, lm.body.contains(&(yes.block.0 as usize)));
    let leave = if on { no } else { yes }.clone();
    let params = hb.params.iter().copied();
    let mut map: BTreeMap<Value, Value> = params.zip(entry.args.iter().copied()).collect();
    let mut consts = int_consts(f);
    let mut insts = Vec::new();
    for mut i in needed_insts(hb, cond)? {
        i.args = i.args.iter().map(|a| subst(&map, *a)).collect();
        let r = i.result.replace(f.new_value(i.ty?))?;
        map.insert(r, i.result?);
        if let Some((copy, n, folded)) = try_fold_inst(f, &i, &consts) {
            consts.insert(copy, n);
            i = folded;
        }
        insts.push(i);
    }
    let cond = subst(&map, cond);
    let sure = consts.get(&cond).is_some_and(|n| (n & 1 == 1) == on)
        || implied(f, (lm.e, &insts, &consts), (cond, on));
    if sure {
        return Some(FirstRound::Sure);
    }
    let (args, outs) = way_around(f, lm, (&map, &leave))?;
    Some(FirstRound::Test(RoundTest {
        insts,
        cond,
        on,
        exit: leave.block.0 as usize,
        args,
        outs,
    }))
}

// TRLC-LINKS: REQ-TC-1621
/// [`RoundTest::args`] and [`RoundTest::outs`] when `lm`'s header leaves the loop by `leave`
/// at once, with the values that enter it (`map`). `None` when the header does more than
/// compute, or a value that is used after the loop is not known before it.
fn way_around(
    f: &Function,
    lm: &LoopMem,
    (map, leave): (&BTreeMap<Value, Value>, &Target),
) -> Option<(Vec<Value>, Vec<Value>)> {
    let outside = f.blocks.iter().enumerate();
    let outs: BTreeSet<Value> = outside
        .filter(|(b, _)| !lm.body.contains(b))
        .flat_map(|(_, b)| uses_of_block(b))
        .filter(|v| lm.defined.contains(v))
        .collect();
    let mut header = f.blocks[lm.h].insts.iter();
    if header.any(|i| i.op.has_side_effects()) || lm.exits.len() > 1 && !outs.is_empty() {
        return None;
    }
    let entering = |v: &Value| Some(subst(map, *v)).filter(|v| !lm.defined.contains(v));
    let args = leave.args.iter().chain(&outs).map(entering);
    Some((args.collect::<Option<_>>()?, outs.into_iter().collect()))
}

// TRLC-LINKS: REQ-TC-1621
/// The instructions of header `hb` that `cond` needs, in their order: arithmetic and loads.
fn needed_insts(hb: &BlockData, cond: Value) -> Option<Vec<Inst>> {
    let mut wanted = BTreeSet::from([cond]);
    let mut needed = Vec::new();
    for i in hb.insts.iter().rev() {
        if i.result.is_some_and(|r| wanted.contains(&r)) {
            wanted.extend(&i.args);
            needed.push(i.clone());
        }
    }
    let copied = |i: &Inst| !i.op.has_side_effects() && i.op != Opcode::Stack;
    needed.reverse();
    needed.iter().all(copied).then_some(needed)
}

// TRLC-LINKS: REQ-TC-1621
/// Whether block `e` is reached only over a branch on the same comparison that says that
/// `cond`, which `insts` compute, is `on`.
fn implied(
    f: &Function,
    (e, insts, consts): (usize, &[Inst], &BTreeMap<Value, i64>),
    (cond, on): (Value, bool),
) -> bool {
    let tests = Tests { f, insts, consts };
    let (idom, preds) = (idoms(f), f.preds());
    let above = |at: Block| idom[at.0 as usize].filter(|up| *up != at);
    let mut ways = std::iter::successors(Some(Block(e as u32)), |at| above(*at))
        .filter(|at| preds[at.0 as usize].len() == 1)
        .filter_map(|at| Some((at, above(at)?)));
    ways.any(|(at, up)| {
        let Term::CondBr(c, yes, no) = &f.blocks[up.0 as usize].term else {
            return false;
        };
        let taken = if on { yes } else { no }.block == at && yes.block != no.block;
        taken && tests.same(*c, cond)
    })
}

/// The comparisons of `f` and of `insts`, which stand for the header's before the loop.
struct Tests<'a> {
    f: &'a Function,
    insts: &'a [Inst],
    consts: &'a BTreeMap<Value, i64>,
}

impl Tests<'_> {
    // TRLC-LINKS: REQ-TC-1621
    /// The comparison that gives `v`.
    fn compare(&self, v: Value) -> Option<&Inst> {
        let all = self.f.blocks.iter().flat_map(|b| &b.insts);
        let mut all = all.chain(self.insts);
        all.find(|i| i.result == Some(v))
            .filter(|i| i.op == Opcode::Cmp)
    }

    // TRLC-LINKS: REQ-TC-1621
    /// Whether `a` and `b` are one value, or constants that are equal.
    fn equal(&self, a: Value, b: Value) -> bool {
        let constant = |v: Value| self.consts.get(&v).map(|n| (self.f.ty(v), n));
        a == b || constant(a).is_some_and(|x| constant(b) == Some(x))
    }

    // TRLC-LINKS: REQ-TC-1621
    /// Whether the conditions `a` and `b` are the same comparison of the same values.
    fn same(&self, a: Value, b: Value) -> bool {
        if a == b {
            return true;
        }
        let (Some(x), Some(y)) = (self.compare(a), self.compare(b)) else {
            return false;
        };
        let mut args = x.args.iter().zip(&y.args);
        (&x.imm, x.flags) == (&y.imm, y.flags) && args.all(|(p, q)| self.equal(*p, *q))
    }
}

// TRLC-LINKS: REQ-TC-1621
/// The entry block of `lm` branches on `test`: to a new block with `entered` and the entry into
/// the loop, or behind the first `written` instructions of the exit, which become its own block.
pub(super) fn lead_around(
    f: &mut Function,
    lm: &LoopMem,
    (entered, written, test): (Vec<Inst>, usize, RoundTest),
) {
    // The loop's values get new names inside, and the join takes the old ones as parameters.
    let inside = new_values(f, &test.outs);
    let names = test
        .outs
        .iter()
        .copied()
        .zip(inside.iter().copied())
        .collect();
    for &b in &lm.body {
        rename(&mut f.blocks[b], &names);
    }
    let params = f.blocks[test.exit].params.clone();
    let passed = new_values(f, &params);
    let [join, enter] = [0, 1].map(|k| Block((f.blocks.len() + k) as u32));
    let to = |block, args| Target { block, args };
    let exit = &mut f.blocks[test.exit];
    let (prob, wcet_guard) = take_term_marks(exit);
    let insts = exit.insts.split_off(written);
    exit.params = passed.clone();
    let left = Term::Br(to(join, [passed, inside].concat()));
    let behind = BlockData {
        params: [params, test.outs].concat(),
        insts,
        prob,
        wcet_guard,
        ..bare_block(std::mem::replace(&mut exit.term, left))
    };
    let entry = &mut f.blocks[lm.e];
    entry.insts.extend(test.insts);
    let (begin, around) = (to(enter, vec![]), to(join, test.args));
    let (yes, no) = if test.on {
        (begin, around)
    } else {
        (around, begin)
    };
    let start = std::mem::replace(&mut entry.term, Term::CondBr(test.cond, yes, no));
    let begun = BlockData {
        insts: entered,
        ..bare_block(start)
    };
    f.blocks.extend([behind, begun]);
}

// TRLC-LINKS: REQ-TC-1621
/// New values of the types of `vs`.
fn new_values(f: &mut Function, vs: &[Value]) -> Vec<Value> {
    vs.iter().map(|v| f.new_value(f.ty(*v))).collect()
}

// TRLC-LINKS: REQ-TC-1621
/// Block `b` defines and uses the values of `names` under their new names.
fn rename(b: &mut BlockData, names: &BTreeMap<Value, Value>) {
    subst_in(b, names);
    let results = b.insts.iter_mut().filter_map(|i| i.result.as_mut());
    for v in results.chain(&mut b.params) {
        *v = *names.get(v).unwrap_or(v);
    }
}
