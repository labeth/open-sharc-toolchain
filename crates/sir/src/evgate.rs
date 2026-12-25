// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Held-zero gates for event guards (docs/faust.md, event regions; research
//! asm-ref/trk/GAP2.md rows E/F).
//!
//! [`crate::evchain`] ends a loop body with one test of all its event flags,
//! `cbr (cmp.ne (or l1, .., ln), 0), EV(..), N(..)`. Some flags are products with a factor
//! that only changes on the event path: Faust's pitch selection
//! `select c, (select d, (mul g, h), 0), 0` with the band's "good" flag `h`, a loop-carried
//! word that the hot path passes back unchanged. A flag is zero whenever such a factor is,
//! so with `g_k` the held factor of `l_k` (or `l_k` itself when it has none):
//!
//! ```text
//! B:  .. ; z = or g1, .., gn ; cbr (z != 0), F(), N(..)
//! F:  the work only the flags need ; cbr (or l1, .., ln != 0), EV(..), N(..)
//! ```
//!
//! When `z` is zero every `g_k` is, hence every `l_k` (a `select` with a zero arm or a product
//! is zero when the operand it is gated on is), so the original test fails and `N` runs with
//! the same arguments. Otherwise `F` makes the original test. Exact for every input. The
//! instructions of `B` that only `F` and the blocks it dominates read (the flags' compares,
//! conversions, and loads no later store or call of `B` may overwrite) move into `F`, so the
//! common path no longer computes them. The rewrite is kept only when at least [`MIN_SUNK`] cycles
//! move.
//!
//! `SIR_EVGATE=0` turns the pass off for A/B measurements.

use crate::freq;
use crate::ir::*;
use crate::loopcopy::{self, Loop};
use crate::opt::{AddrFacts, Assumed};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// Fewest estimated cycles ([`crate::sink::cost`]) that must leave the common path.
pub const MIN_SUNK: u32 = 8;
/// Deepest block-parameter chain followed to a held value.
const MAX_DEPTH: u32 = 12;

/// An event guard: block `b` ends in `cbr (cmp.ne root, 0)` over an `or` tree.
struct Guard {
    b: usize,
    /// Indices in `b` of the tree's `or` nodes and of the compare.
    tree: BTreeSet<usize>,
    leaves: Vec<Value>,
}

/// Analyses of the loop around a guard: definitions, cold blocks, the loop.
struct Cx<'a> {
    f: &'a Function,
    /// Defining block and instruction index of every value defined by an instruction.
    def: BTreeMap<Value, (usize, usize)>,
    /// Block and parameter index of every block parameter.
    param: BTreeMap<Value, (usize, usize)>,
    preds: Vec<Vec<Block>>,
    cold: Vec<bool>,
    l: &'a Loop,
}

// TRLC-LINKS: REQ-TC-730
/// Gates the event guards of innermost loops on held factors as in the module
/// documentation; returns whether anything changed.
pub fn gate_event_guards(f: &mut Function) -> bool {
    if std::env::var_os("SIR_EVGATE").is_some_and(|v| v == "0") {
        return false;
    }
    let blocks: Vec<usize> = loopcopy::innermost_loops(f)
        .iter()
        .flat_map(|l| l.body.iter().copied())
        .collect();
    let mut changed = false;
    for b in blocks {
        let l = loopcopy::innermost_loops(f)
            .into_iter()
            .find(|l| l.body.contains(&b));
        changed |= l.is_some_and(|l| gate_block(f, &l, b));
    }
    changed
}

// TRLC-LINKS: REQ-TC-730
/// Gates the guard ending block `b` of loop `l`, if it has one and enough work moves.
/// Congruent parameters of `b` are recomputed in it first ([`crate::rejoin`]), so that the
/// flags' operands they carry can move too.
fn gate_block(f: &mut Function, l: &Loop, b: usize) -> bool {
    if !ends_in_ne_test(f, b) {
        return false;
    }
    let saved = f.clone();
    crate::rejoin::rejoin_params(f, b);
    let plan = {
        let cx = Cx::new(f, l);
        find_guard(&cx, b).map(|g| {
            let gates: Vec<Value> = g.leaves.iter().map(|v| gate_of(&cx, b, *v)).collect();
            (g, gates)
        })
    };
    if let Some((guard, gates)) = plan.filter(|(g, gates)| *gates != g.leaves) {
        let gates = carry_held(f, l, gates);
        let fb = split_guard(f, &guard, &gates);
        if sink_into(f, b, fb) >= MIN_SUNK {
            return true;
        }
    }
    *f = saved;
    false
}

// TRLC-LINKS: REQ-TC-730
/// The gates with those that are held header parameters replaced by one loop-carried `or`
/// of them ([`crate::evcarry`]), when there are at least two.
fn carry_held(f: &mut Function, l: &Loop, gates: Vec<Value>) -> Vec<Value> {
    let carried: Vec<Value> = {
        let cx = Cx::new(f, l);
        let header_param = |g: &Value| cx.param.get(g).is_some_and(|(pb, _)| *pb == l.header);
        let mut c: Vec<Value> = gates
            .iter()
            .copied()
            .filter(|g| header_param(g) && cx.held(*g))
            .collect();
        c.dedup();
        c
    };
    if carried.len() < 2 || !crate::evcarry::edges_agree(f, l.header) {
        return gates;
    }
    let m = crate::evcarry::carry_or(f, l, &carried);
    let mut rest: Vec<Value> = gates.into_iter().filter(|g| !carried.contains(g)).collect();
    rest.push(m);
    rest
}

// TRLC-LINKS: REQ-TC-730
/// Whether block `b` ends in `cbr` on a `cmp.ne` defined in it (a guard candidate).
fn ends_in_ne_test(f: &Function, b: usize) -> bool {
    let Term::CondBr(c, ..) = &f.blocks[b].term else {
        return false;
    };
    let cmp = f.blocks[b].insts.iter().find(|i| i.result == Some(*c));
    cmp.is_some_and(|i| i.op == Opcode::Cmp && matches!(i.imm, Imm::Cond(Cond::Ne)))
}

impl<'a> Cx<'a> {
    // TRLC-LINKS: REQ-TC-730
    fn new(f: &'a Function, l: &'a Loop) -> Self {
        let blocks = || f.blocks.iter().enumerate();
        let param = blocks()
            .flat_map(|(bi, bd)| {
                bd.params
                    .iter()
                    .enumerate()
                    .map(move |(k, p)| (*p, (bi, k)))
            })
            .collect();
        let def = blocks()
            .flat_map(|(bi, bd)| {
                let defs = bd.insts.iter().enumerate();
                defs.filter_map(move |(k, i)| i.result.map(|r| (r, (bi, k))))
            })
            .collect();
        let preds = f.preds();
        let cold = freq::cold_blocks(f);
        Cx {
            f,
            def,
            param,
            preds,
            cold,
            l,
        }
    }

    // TRLC-LINKS: REQ-TC-730
    /// The instruction defining `v` in block `b`, if `v` is defined there.
    fn def_in(&self, b: usize, v: Value) -> Option<&'a Inst> {
        let f: &'a Function = self.f;
        match self.def.get(&v) {
            Some(&(db, k)) if db == b => Some(&f.blocks[db].insts[k]),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-730
    /// The value `v` stands for on the common path: a loop-invariant value, or the header
    /// parameter that every non-cold edge into `v`'s block parameter chain passes on.
    fn origin(&self, v: Value, depth: u32) -> Option<Value> {
        if depth > MAX_DEPTH {
            return None;
        }
        if let Some(&(db, _)) = self.def.get(&v) {
            return (!self.l.body.contains(&db)).then_some(v);
        }
        let &(pb, k) = self.param.get(&v)?;
        if pb == self.l.header || !self.l.body.contains(&pb) {
            return Some(v);
        }
        self.agreed_origin((pb, k), None, depth)
    }

    // TRLC-LINKS: REQ-TC-730
    /// The common origin of the arguments that the non-cold predecessors of block `pb` in
    /// the loop (other than `skip`) pass to its parameter `k`.
    fn agreed_origin(
        &self,
        (pb, k): (usize, usize),
        skip: Option<usize>,
        depth: u32,
    ) -> Option<Value> {
        let mut found: Option<Value> = None;
        for a in self.incoming((pb, k), skip) {
            let o = self.origin(a, depth + 1)?;
            if found.is_some_and(|x| x != o) {
                return None;
            }
            found = Some(o);
        }
        found
    }

    // TRLC-LINKS: REQ-TC-730
    /// The arguments that the non-cold predecessors of block `pb` in the loop (other than
    /// `skip`) pass to its parameter `k`.
    fn incoming(&self, (pb, k): (usize, usize), skip: Option<usize>) -> Vec<Value> {
        let live = |q: usize| !self.cold[q] && self.l.body.contains(&q) && Some(q) != skip;
        self.preds[pb]
            .iter()
            .map(|q| q.0 as usize)
            .filter(|q| live(*q))
            .flat_map(|q| self.f.blocks[q].term.targets())
            .filter(|t| t.block.0 as usize == pb)
            .map(|t| t.args[k])
            .collect()
    }

    // TRLC-LINKS: REQ-TC-730
    /// Whether `v` keeps its value across common-path iterations: loop invariant, or a
    /// header parameter that the non-cold latches pass back unchanged.
    fn held(&self, v: Value) -> bool {
        let Some(o) = self.origin(v, 0) else {
            return false;
        };
        let Some(&(pb, k)) = self.param.get(&o) else {
            return true;
        };
        if pb != self.l.header {
            return true;
        }
        self.agreed_origin((pb, k), Some(self.l.pre), 0) == Some(o)
    }
}

// TRLC-LINKS: REQ-TC-730
/// The guard ending block `b`: `cbr (cmp.ne x, 0)` whose `x` is a single-use `or` tree of
/// 32-bit integers defined in `b`, with at least two leaves.
fn find_guard(cx: &Cx, b: usize) -> Option<Guard> {
    let bd = &cx.f.blocks[b];
    let Term::CondBr(c, ..) = &bd.term else {
        return None;
    };
    let uses = use_counts(cx.f);
    let root = ne_zero_root(cx, b, *c)?;
    let single = |v: &Value| uses.get(v) == Some(&1);
    if !single(c) || !single(&root) {
        return None;
    }
    let mut g = Guard {
        b,
        tree: BTreeSet::from([cx.def[c].1]),
        leaves: Vec::new(),
    };
    expand(cx, (&uses, root), &mut g);
    (g.leaves.len() >= 2 && cx.f.ty(root) == Type::I32).then_some(g)
}

// TRLC-LINKS: REQ-TC-730
/// The `or` that compare `c` (in block `b`) tests against zero with `cmp.ne x, 0`.
fn ne_zero_root(cx: &Cx, b: usize, c: Value) -> Option<Value> {
    let ci = cx.def_in(b, c)?;
    let ne = ci.op == Opcode::Cmp && matches!(ci.imm, Imm::Cond(Cond::Ne));
    let root = *ci.args.first()?;
    let zero = ci.args.get(1).is_some_and(|z| is_zero(cx, *z));
    let or = cx.def_in(b, root).is_some_and(|i| i.op == Opcode::Or);
    (ne && zero && or).then_some(root)
}

// TRLC-LINKS: REQ-TC-730
/// The constant instruction defining `v` anywhere in the function.
fn const_def<'a>(cx: &Cx<'a>, v: Value) -> Option<&'a Inst> {
    let f: &'a Function = cx.f;
    let &(db, k) = cx.def.get(&v)?;
    let i = &f.blocks[db].insts[k];
    (i.op == Opcode::Const).then_some(i)
}

// TRLC-LINKS: REQ-TC-730
/// Adds the `or` nodes under `v` (single-use, defined in the guard block) to the tree and
/// the rest to the leaves.
fn expand(cx: &Cx, (uses, v): (&BTreeMap<Value, usize>, Value), g: &mut Guard) {
    let node = cx.def_in(g.b, v).filter(|i| i.op == Opcode::Or);
    match node {
        Some(i) if uses.get(&v) == Some(&1) => {
            g.tree.insert(cx.def[&v].1);
            for a in i.args.clone() {
                expand(cx, (uses, a), g);
            }
        }
        _ => g.leaves.push(v),
    }
}

// TRLC-LINKS: REQ-TC-730
/// The held factor that `v` is zero with, or `v` itself.
fn gate_of(cx: &Cx, b: usize, v: Value) -> Value {
    held_factor(cx, (b, 0), v).unwrap_or(v)
}

// TRLC-LINKS: REQ-TC-730
/// A held value `h` such that `h == 0` implies `v == 0`: `v` itself, an operand of a
/// product or `and`, or the non-zero arm of a `select` with a zero arm (in block `b`).
fn held_factor(cx: &Cx, (b, depth): (usize, u32), v: Value) -> Option<Value> {
    if !cx.f.ty(v).is_int() || depth > MAX_DEPTH {
        return None;
    }
    if cx.held(v) {
        return Some(v);
    }
    let i = cx.def_in(b, v)?;
    let operands: Vec<Value> = match i.op {
        Opcode::Mul | Opcode::And => i.args.clone(),
        Opcode::Select if is_zero(cx, i.args[2]) => vec![i.args[1]],
        Opcode::Select if is_zero(cx, i.args[1]) => vec![i.args[2]],
        _ => return None,
    };
    operands
        .into_iter()
        .find_map(|a| held_factor(cx, (b, depth + 1), a))
}

// TRLC-LINKS: REQ-TC-730
/// Whether `v` is an integer constant zero.
fn is_zero(cx: &Cx, v: Value) -> bool {
    const_def(cx, v).is_some_and(|i| matches!(i.imm, Imm::Int(0)))
}

// TRLC-LINKS: REQ-TC-730
/// Total use counts of values across `f`.
fn use_counts(f: &Function) -> BTreeMap<Value, usize> {
    let mut m = BTreeMap::new();
    for b in &f.blocks {
        let inst_uses = b.insts.iter().flat_map(|i| i.args.iter().copied());
        for a in inst_uses.chain(b.term.uses()) {
            *m.entry(a).or_default() += 1;
        }
    }
    m
}

// TRLC-LINKS: REQ-TC-730
/// Moves the guard's tree and compare with the terminator into a new block `F` and ends the
/// guard block with the test of the gates (module documentation); returns `F`.
fn split_guard(f: &mut Function, g: &Guard, gates: &[Value]) -> usize {
    let fb = f.add_block().0 as usize;
    f.blocks[fb].insts = take_picked(f, g.b, &g.tree);
    let term = std::mem::replace(&mut f.blocks[g.b].term, Term::Open);
    let Term::CondBr(_, _, ref no) = term else {
        unreachable!("a guard ends in cbr")
    };
    let no = no.clone();
    let any = or_chain(f, g.b, gates);
    let to_f = Target {
        block: Block(fb as u32),
        args: Vec::new(),
    };
    f.blocks[g.b].term = Term::CondBr(any, to_f, no);
    f.blocks[fb].term = term;
    f.blocks[fb].prob = f.blocks[g.b].prob;
    fb
}

// TRLC-LINKS: REQ-TC-730
/// Appends `z = or vs..` and `z != 0` to block `b`; returns the compare.
fn or_chain(f: &mut Function, b: usize, vs: &[Value]) -> Value {
    let mut acc = vs[0];
    let mut insts = Vec::new();
    for v in &vs[1..] {
        let r = f.new_value(Type::I32);
        insts.push(mk((r, Type::I32), Opcode::Or, (Imm::None, vec![acc, *v])));
        acc = r;
    }
    let zero = f.new_value(Type::I32);
    insts.push(mk((zero, Type::I32), Opcode::Const, (Imm::Int(0), vec![])));
    let c = f.new_value(Type::I1);
    insts.push(mk(
        (c, Type::I1),
        Opcode::Cmp,
        (Imm::Cond(Cond::Ne), vec![acc, zero]),
    ));
    f.blocks[b].insts.extend(insts);
    c
}

// TRLC-LINKS: REQ-TC-730
/// An instruction without flags.
fn mk((r, ty): (Value, Type), op: Opcode, (imm, args): (Imm, Vec<Value>)) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(ty),
        op,
        flags: Flags::default(),
        imm,
        args,
    }
}

// TRLC-LINKS: REQ-TC-730
/// Removes the instructions at indices `pick` from block `b`; returns them in order.
fn take_picked(f: &mut Function, b: usize, pick: &BTreeSet<usize>) -> Vec<Inst> {
    let old = std::mem::take(&mut f.blocks[b].insts);
    let mut taken = Vec::with_capacity(pick.len());
    for (k, i) in old.into_iter().enumerate() {
        if pick.contains(&k) {
            taken.push(i);
        } else {
            f.blocks[b].insts.push(i);
        }
    }
    taken
}

// TRLC-LINKS: REQ-TC-730
/// Moves into the front of `fb` (in order) the instructions of `b` whose every use lies in a
/// block `fb` dominates or in another moved instruction: pure ones, constants, and loads
/// that no store or call after them in `b` may overwrite. Returns their estimated cycles.
fn sink_into(f: &mut Function, b: usize, fb: usize) -> u32 {
    let moved = movable_set(f, b, fb);
    let mv = take_picked(f, b, &moved);
    let cycles = mv.iter().map(crate::sink::cost).sum();
    let tail = std::mem::take(&mut f.blocks[fb].insts);
    f.blocks[fb].insts = mv.into_iter().chain(tail).collect();
    cycles
}

/// What the instructions behind one may write.
#[derive(Default)]
struct Later {
    stores: Vec<(Value, Type)>,
    /// Any word: a call, an intrinsic or a volatile access is among them.
    any: bool,
}

impl Later {
    // TRLC-LINKS: REQ-TC-730
    fn note(&mut self, f: &Function, i: &Inst) {
        match i.op {
            _ if i.flags.vol => self.any = true,
            Opcode::Store => self.stores.push((i.args[0], f.ty(i.args[1]))),
            Opcode::Call if i.flags.nomem => {}
            o => self.any |= o.has_side_effects(),
        }
    }
}

// TRLC-LINKS: REQ-TC-730
/// The indices of the instructions of `b` that [`sink_into`] moves into `fb`.
fn movable_set(f: &Function, b: usize, fb: usize) -> BTreeSet<usize> {
    let idom = idoms(f);
    let users = user_blocks(f);
    let facts = AddrFacts::new(f);
    let insts = &f.blocks[b].insts;
    let mut moved: BTreeSet<usize> = BTreeSet::new();
    let mut later = Later::default();
    for k in (0..insts.len()).rev() {
        let i = &insts[k];
        later.note(f, i);
        let only_f = i.result.is_some_and(|r| {
            let uses = users.get(&r).map_or(&[][..], |u| &u[..]);
            uses.iter().all(|u| read_in_f(u, (b, fb), (&idom, &moved)))
        });
        if only_f && can_move(f, (&facts, &later), i) {
            moved.insert(k);
        }
    }
    moved
}

// TRLC-LINKS: REQ-TC-730
/// Whether read `u` happens in a moved instruction of `b` or in a block `fb` dominates.
fn read_in_f(
    u: &Use,
    (b, fb): (usize, usize),
    (idom, moved): (&[Option<Block>], &BTreeSet<usize>),
) -> bool {
    match *u {
        Use::Inst(ub, uk) if ub == b => moved.contains(&uk),
        Use::Inst(ub, _) | Use::Term(ub) => {
            ub != b && dominates(idom, Block(fb as u32), Block(ub as u32))
        }
    }
}

// TRLC-LINKS: REQ-TC-730
/// Whether `i` may run later, in another block: pure, a constant, or a non-volatile load
/// that nothing in `later` may change.
fn can_move(f: &Function, (facts, later): (&AddrFacts, &Later), i: &Inst) -> bool {
    match i.op {
        Opcode::Const => true,
        Opcode::Load if !i.flags.vol => {
            let Some(ty) = i.ty else { return false };
            let none = Assumed::new();
            let apart = |s| facts.disjoint((&none, 0), (i.args[0], ty), s);
            !later.any && later.stores.iter().copied().all(apart)
        }
        _ => crate::sink::movable(f, i),
    }
}

/// Where a value is read: an instruction (block, index) or a block's terminator.
#[derive(Clone, Copy)]
enum Use {
    Inst(usize, usize),
    Term(usize),
}

// TRLC-LINKS: REQ-TC-730
/// Every read of every value.
fn user_blocks(f: &Function) -> BTreeMap<Value, Vec<Use>> {
    let mut m: BTreeMap<Value, Vec<Use>> = BTreeMap::new();
    for (bi, bd) in f.blocks.iter().enumerate() {
        let reads = bd.insts.iter().enumerate();
        let inst_reads =
            reads.flat_map(|(k, i)| i.args.iter().map(move |a| (*a, Use::Inst(bi, k))));
        let term_reads = bd.term.uses().into_iter().map(|a| (a, Use::Term(bi)));
        for (a, u) in inst_reads.chain(term_reads) {
            m.entry(a).or_default().push(u);
        }
    }
    m
}
