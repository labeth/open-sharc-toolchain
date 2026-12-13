// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Block frequencies from the producer's branch probabilities (`cbr.pN`, [`crate::facts`]).
//!
//! The frequency of a block is how often it runs per iteration of the innermost loop around
//! it (per call outside loops), in thousandths. Only `prob` hints lower it: both targets of a
//! `cbr` without one keep their predecessor's frequency, and a join is capped at 1000, so a
//! function without hints has every block at 1000 and the passes that use this
//! (loop memory promotion in [`crate::opt`], the backend's spill weights and branch layout)
//! do what they did before. The hints never change what a program computes; a wrong one only
//! makes code slower.
//!
//! Sources: the `prob` hint is that of the Faust backend design (research note
//! compiler-ideas/faust-backend/DESIGN.md §2.1, event regions); the cost of a taken jump that
//! makes cold code worth moving out of the way is PGR 4-16.

use crate::ir::*;
use crate::verify::{dominates, idoms};

/// Frequency at or below which a block counts as cold (a Faust event region, `cbr.p50`).
pub const COLD: u16 = 100;

// TRLC-LINKS: REQ-TC-437, REQ-TC-438
/// The frequency of every block of `f`, in thousandths of its loop's iterations (all 1000 when
/// `f` has no `prob` hints, or they are switched off with `SIR_NO_FACTS=prob`).
pub fn block_freq(f: &Function) -> Vec<u16> {
    let n = f.blocks.len();
    if crate::facts::fact_off("prob") || f.blocks.iter().all(|b| b.prob.is_none()) {
        return vec![1000; n];
    }
    let idom = idoms(f);
    let headers = loop_headers(f, &idom);
    let mut freq = vec![0u32; n];
    for b in rpo(f) {
        if b == 0 || headers[b] {
            freq[b] = 1000;
        }
        let fb = freq[b];
        for (s, p) in forward_edges(f, &idom, b) {
            freq[s] = (freq[s] + fb * p / 1000).min(1000);
        }
    }
    freq.into_iter().map(|x| x as u16).collect()
}

// TRLC-LINKS: REQ-TC-437, REQ-TC-438
/// The edges of block `b` that are not back edges, with the thousandths of `b`'s frequency
/// each one receives.
fn forward_edges(f: &Function, idom: &[Option<Block>], b: usize) -> Vec<(usize, u32)> {
    edges(&f.blocks[b])
        .into_iter()
        .filter(|(s, _)| !dominates(idom, Block(*s as u32), Block(b as u32)))
        .collect()
}

// TRLC-LINKS: REQ-TC-437, REQ-TC-438
/// The successors of a block with the thousandths of its frequency each one receives.
fn edges(b: &BlockData) -> Vec<(usize, u32)> {
    let t = b.term.targets();
    match (&b.term, b.prob) {
        (Term::CondBr(..), Some(p)) if t.len() == 2 => {
            let p = u32::from(p.min(1000));
            vec![
                (t[0].block.0 as usize, p),
                (t[1].block.0 as usize, 1000 - p),
            ]
        }
        _ => t.iter().map(|x| (x.block.0 as usize, 1000)).collect(),
    }
}

// TRLC-LINKS: REQ-TC-437, REQ-TC-438
/// Blocks in reverse post-order from the entry (unreachable blocks left out).
fn rpo(f: &Function) -> Vec<usize> {
    let mut seen = vec![false; f.blocks.len()];
    seen[0] = true;
    let mut post = Vec::with_capacity(f.blocks.len());
    // (block, next successor index)
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
    while let Some(top) = stack.last_mut() {
        match next_unseen(f, top, &mut seen) {
            Some(s) => stack.push((s, 0)),
            None => {
                post.push(top.0);
                stack.pop();
            }
        }
    }
    post.reverse();
    post
}

// TRLC-LINKS: REQ-TC-437, REQ-TC-438
/// The next successor of `top.0` not yet seen (marked seen), advancing `top.1`.
fn next_unseen(f: &Function, top: &mut (usize, usize), seen: &mut [bool]) -> Option<usize> {
    let succ = f.blocks[top.0].term.targets();
    while top.1 < succ.len() {
        let s = succ[top.1].block.0 as usize;
        top.1 += 1;
        if !std::mem::replace(&mut seen[s], true) {
            return Some(s);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-437, REQ-TC-438
/// Whether each block is the target of a back edge (a loop header).
fn loop_headers(f: &Function, idom: &[Option<Block>]) -> Vec<bool> {
    let mut h = vec![false; f.blocks.len()];
    let edges = f.blocks.iter().enumerate().flat_map(|(b, bd)| {
        bd.term
            .targets()
            .iter()
            .map(|t| (b, t.block.0 as usize))
            .collect::<Vec<_>>()
    });
    for (b, s) in edges {
        h[s] |= dominates(idom, Block(s as u32), Block(b as u32));
    }
    h
}

// TRLC-LINKS: REQ-TC-301
/// The cold blocks of `f`: those at or below [`COLD`], the true target of a `cbr` without a
/// hint whose condition implies a hinted cold one ([`ColdOps::implying`]), and every block
/// such a block dominates (so code that only runs after cold code is cold too, whatever the
/// capped frequencies of its joins). All false without hints (or with `SIR_NO_FACTS=prob`).
pub fn cold_blocks(f: &Function) -> Vec<bool> {
    let freq = block_freq(f);
    let n = f.blocks.len();
    if freq.iter().all(|x| *x == 1000) {
        return vec![false; n];
    }
    let idom = idoms(f);
    let preds = f.preds();
    let ops = ColdOps::new(f, &freq);
    let mut seed: Vec<bool> = freq.iter().map(|x| *x <= COLD).collect();
    for b in &f.blocks {
        if let (Term::CondBr(c, t, _), None) = (&b.term, b.prob) {
            let lone = preds[t.block.0 as usize].len() == 1;
            seed[t.block.0 as usize] |= lone && ops.implying(f, *c).is_some();
        }
    }
    (0..n)
        .map(|b| (0..n).any(|s| seed[s] && dominates(&idom, Block(s as u32), Block(b as u32))))
        .collect()
}

/// The event flags of a function: the integer values `x` of `cmp.ne x, 0` and boolean `i1`
/// conditions that cold-hinted `cbr`s branch on to a block at or below [`COLD`] (Faust's
/// crossing and trigger flags), with the definitions to recognise conditions they imply.
pub(crate) struct ColdOps<'a> {
    defs: Defs<'a>,
    ops: Vec<Value>,
    i1_ops: Vec<Value>,
}

impl<'a> ColdOps<'a> {
    // TRLC-LINKS: REQ-TC-301, REQ-TC-612
    /// The event flags of `f` under the block frequencies `freq` ([`block_freq`]).
    pub(crate) fn new(f: &'a Function, freq: &[u16]) -> Self {
        let defs = defs(f);
        let cold_conds: Vec<Value> = f
            .blocks
            .iter()
            .filter_map(|b| match (&b.term, b.prob) {
                (Term::CondBr(c, t, _), Some(_)) if freq[t.block.0 as usize] <= COLD => Some(*c),
                _ => None,
            })
            .collect();
        let mut ops = Vec::new();
        let mut i1_ops = Vec::new();
        for c in cold_conds {
            if let Some(x) = ne_zero(f, &defs, c) {
                ops.push(x);
            } else if f.ty(c) == Type::I1 {
                i1_ops.push(c);
            }
        }
        ColdOps { defs, ops, i1_ops }
    }

    // TRLC-LINKS: REQ-TC-301, REQ-TC-302, REQ-TC-612
    /// For a condition `c`: returns an event flag `y` such that `c` is true only when `y != 0`
    /// (`y` an integer event flag / `or` of them, or an `i1` event flag / `or` of them).
    pub(crate) fn implying(&self, f: &Function, c: Value) -> Option<Value> {
        if let Some(y) = self.implying_word(f, c) {
            return Some(y);
        }
        self.implying_i1(c)
    }

    // TRLC-LINKS: REQ-TC-301, REQ-TC-302
    /// Integer event-flag match for `c = cmp.ne x, 0`.
    fn implying_word(&self, f: &Function, c: Value) -> Option<Value> {
        let x = ne_zero(f, &self.defs, c)?;
        if self.flag_or(x, 16) {
            return Some(x);
        }
        let i = self.defs.get(&x)?;
        let int = i.ty.is_some_and(|t| t.is_int());
        let zeroing = matches!(i.op, Opcode::Mul | Opcode::And) && int;
        let y = i.args.iter().find(|a| self.ops.contains(a))?;
        zeroing.then_some(*y)
    }

    // TRLC-LINKS: REQ-TC-612
    /// Boolean `i1` event-flag match for `c` (an `i1` event flag, `or` of them, or `and` with
    /// one).
    fn implying_i1(&self, c: Value) -> Option<Value> {
        if self.i1_flag_or(c, 16) {
            return Some(c);
        }
        let i = self.defs.get(&c)?;
        let is_and = i.op == Opcode::And && i.ty == Some(Type::I1);
        let y = i.args.iter().find(|a| self.i1_ops.contains(a))?;
        is_and.then_some(*y)
    }

    // TRLC-LINKS: REQ-TC-302
    /// `x` is an event flag, or (up to `depth` levels) an integer `or` of such values.
    fn flag_or(&self, x: Value, depth: u32) -> bool {
        if self.ops.contains(&x) {
            return true;
        }
        let Some(i) = self.defs.get(&x) else {
            return false;
        };
        let or = i.op == Opcode::Or && i.ty.is_some_and(|t| t.is_int());
        or && depth > 0 && i.args.iter().all(|a| self.flag_or(*a, depth - 1))
    }

    // TRLC-LINKS: REQ-TC-612
    /// `c` is an `i1` event flag, or (up to `depth` levels) an `i1` `or` of such values.
    fn i1_flag_or(&self, c: Value, depth: u32) -> bool {
        if self.i1_ops.contains(&c) {
            return true;
        }
        let Some(i) = self.defs.get(&c) else {
            return false;
        };
        let or = i.op == Opcode::Or && i.ty == Some(Type::I1);
        or && depth > 0 && i.args.iter().all(|a| self.i1_flag_or(*a, depth - 1))
    }
}

// TRLC-LINKS: REQ-TC-301
/// `x` when `c` is `cmp.ne x, 0` (an integer zero constant). `c` may be defined by any
/// instruction, with any number of operands (a constant condition has none).
fn ne_zero(f: &Function, defs: &Defs, c: Value) -> Option<Value> {
    let i = defs.get(&c)?;
    if i.op != Opcode::Cmp || !matches!(i.imm, Imm::Cond(Cond::Ne)) {
        return None;
    }
    let (x, z) = (*i.args.first()?, *i.args.get(1)?);
    let zero = defs
        .get(&z)
        .is_some_and(|d| d.op == Opcode::Const && matches!(d.imm, Imm::Int(0)))
        && f.ty(z).is_int();
    zero.then_some(x)
}

/// Instruction results to their defining instructions.
type Defs<'a> = std::collections::BTreeMap<Value, &'a Inst>;

// TRLC-LINKS: REQ-TC-301
/// The defining instruction of every instruction result.
fn defs(f: &Function) -> Defs<'_> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| i.result.map(|r| (r, i)))
        .collect()
}
