// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Congruent block parameters recomputed at their join (docs/faust.md, Event regions:
//! the guards of [`crate::evgate`]).
//!
//! When every edge into block `B` passes for one parameter `p` the same pure expression of
//! values that dominate `B` (`conv (cmp.gt x, k)` computed in each predecessor, as unswitched
//! and versioned copies of one test leave it), `p` equals that expression on every path. The
//! expression is computed once at the start of `B` and replaces `p`; the predecessors' copies,
//! which only fed the branch, become dead. No path computes more than before, and the value
//! now lives where its readers are, so a later pass can move it next to them
//! ([`crate::evgate`]).

use crate::ir::*;
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// Deepest expression compared and recomputed.
const MAX_DEPTH: u32 = 4;

/// Definitions, use counts and dominators of a function.
struct Cx<'a> {
    f: &'a Function,
    def: BTreeMap<Value, (usize, Option<usize>)>,
    uses: BTreeMap<Value, usize>,
    idom: Vec<Option<Block>>,
    b: usize,
    /// How often each incoming argument occurs on the edges into the join.
    edges: BTreeMap<Value, usize>,
}

// TRLC-LINKS: REQ-TC-730
/// Recomputes at the start of block `b` each parameter whose incoming arguments are
/// congruent single-use pure expressions; returns whether anything changed. The parameters
/// stay, unused (`remove_dead_params` drops them).
pub(crate) fn rejoin_params(f: &mut Function, b: usize) -> bool {
    if b == 0 {
        return false;
    }
    let mut new_insts = Vec::new();
    let mut subst: BTreeMap<Value, Value> = BTreeMap::new();
    for k in 0..f.blocks[b].params.len() {
        let args = incoming(f, b, k);
        let ok = {
            let cx = Cx::new(f, b).with_edges(&args);
            let distinct: BTreeSet<Value> = args.iter().copied().collect();
            let others: Vec<Value> = distinct.into_iter().filter(|a| *a != args[0]).collect();
            !others.is_empty() && others.iter().all(|a| cx.same((args[0], *a), 0))
        };
        if ok {
            let v = clone_into(f, (b, args[0]), &mut new_insts);
            subst.insert(f.blocks[b].params[k], v);
        }
    }
    if subst.is_empty() {
        return false;
    }
    let tail = std::mem::take(&mut f.blocks[b].insts);
    f.blocks[b].insts = new_insts.into_iter().chain(tail).collect();
    for bd in &mut f.blocks {
        crate::loopcopy::subst_in(bd, &subst);
    }
    true
}

// TRLC-LINKS: REQ-TC-730
/// The arguments every edge into block `b` passes to its parameter `k`.
fn incoming(f: &Function, b: usize, k: usize) -> Vec<Value> {
    f.blocks
        .iter()
        .flat_map(|bd| bd.term.targets())
        .filter(|t| t.block.0 as usize == b)
        .map(|t| t.args[k])
        .collect()
}

impl<'a> Cx<'a> {
    // TRLC-LINKS: REQ-TC-730
    fn new(f: &'a Function, b: usize) -> Self {
        let mut def = BTreeMap::new();
        for (bi, bd) in f.blocks.iter().enumerate() {
            def.extend(bd.params.iter().map(|p| (*p, (bi, None))));
            let insts = bd.insts.iter().enumerate();
            def.extend(insts.filter_map(|(k, i)| i.result.map(|r| (r, (bi, Some(k))))));
        }
        let mut uses = BTreeMap::new();
        for bd in &f.blocks {
            let reads = bd.insts.iter().flat_map(|i| i.args.iter().copied());
            for a in reads.chain(bd.term.uses()) {
                *uses.entry(a).or_default() += 1;
            }
        }
        Cx {
            f,
            def,
            uses,
            idom: idoms(f),
            b,
            edges: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-730
    /// The analyses with the incoming arguments `args` of the parameter being compared.
    fn with_edges(mut self, args: &[Value]) -> Self {
        for a in args {
            *self.edges.entry(*a).or_default() += 1;
        }
        self
    }

    // TRLC-LINKS: REQ-TC-730
    /// Whether `v` is available at the start of the join: defined in a block that strictly
    /// dominates it.
    fn available(&self, v: Value) -> bool {
        self.def.get(&v).is_some_and(|(db, _)| {
            *db != self.b && dominates(&self.idom, Block(*db as u32), Block(self.b as u32))
        })
    }

    // TRLC-LINKS: REQ-TC-730
    /// The pure instruction defining `v` when its only reads are the edges into the join, or
    /// a single one inside an incoming expression.
    fn single_pure(&self, v: Value) -> Option<&'a Inst> {
        let f: &'a Function = self.f;
        let &(db, k) = self.def.get(&v)?;
        let i = &f.blocks[db].insts[k?];
        let pure = i.op == Opcode::Const || crate::sink::movable(f, i);
        let reads = self.edges.get(&v).copied().unwrap_or(1);
        (pure && self.uses.get(&v) == Some(&reads)).then_some(i)
    }

    // TRLC-LINKS: REQ-TC-730
    /// Whether `x` and `y` compute the same value at the join: one available value, or
    /// single-use pure instructions alike in operation and type over such operands.
    fn same(&self, (x, y): (Value, Value), depth: u32) -> bool {
        if x == y {
            return self.available(x);
        }
        let pair = (self.single_pure(x), self.single_pure(y));
        match pair {
            (Some(ix), Some(iy)) if depth <= MAX_DEPTH && alike(ix, iy) => ix
                .args
                .iter()
                .zip(&iy.args)
                .all(|(a, c)| self.same((*a, *c), depth + 1)),
            _ => false,
        }
    }
}

// TRLC-LINKS: REQ-TC-730
/// Whether `a` and `b` are the same operation on the same number of operands.
fn alike(a: &Inst, b: &Inst) -> bool {
    let shape = (a.op, a.ty, &a.imm, a.flags, a.args.len());
    shape == (b.op, b.ty, &b.imm, b.flags, b.args.len())
}

// TRLC-LINKS: REQ-TC-730
/// Recomputes `v` for the start of block `b`: available values stay, the rest of its
/// expression is copied (operands first) into `out`.
fn clone_into(f: &mut Function, (b, v): (usize, Value), out: &mut Vec<Inst>) -> Value {
    let avail = Cx::new(f, b).available(v);
    let def = (!avail)
        .then(|| {
            f.blocks
                .iter()
                .flat_map(|bd| bd.insts.iter())
                .find(|i| i.result == Some(v))
        })
        .flatten()
        .cloned();
    let Some(mut i) = def else {
        return v;
    };
    for a in i.args.iter_mut() {
        *a = clone_into(f, (b, *a), out);
    }
    let r = f.new_value(f.ty(v));
    i.result = Some(r);
    out.push(i);
    r
}
