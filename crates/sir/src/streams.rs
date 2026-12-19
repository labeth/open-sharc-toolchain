// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-MEMOPT
//! Design: docs/perf.md, "Independent recurrences in nests of their own" (loop distribution by
//! the connected parts of the dependence graph, as in Allen and Kennedy's loop distribution).
//!
//! Splitting a loop nest that updates several independent recurrences into one nest per
//! recurrence (`-fsplit-streams`, pass `split_streams`, off by default): a stereo cascade
//! written with both channels in one sample-major nest,
//!
//! ```text
//!   for (i = i0; i < n; i++) {
//!       l = xl[i]; r = xr[i];
//!       for (s = 0; s < S; s++) { l = f(l, st[s], c[s]); r = f(r, stR[s], cR[s]); }
//!       yl[i] = l; yr[i] = r;
//!   }
//! ```
//!
//! becomes the left nest followed by the right nest, each the shape that
//! [`crate::interchange`] turns section-major (and, on SHARC+, [`crate::wavefront`] pairs).
//!
//! The pass builds a dependence graph of the nest: the values it defines (instruction
//! results and block parameters, so the recurrences carried in registers through the loops
//! are edges), its stores, and its memory: two accesses through one base (a pointer from
//! before the nest, or one global symbol) are one dependence unless their word ranges over
//! the whole nest are disjoint by constants. The values and loads that every copy may
//! recompute ("shared": pure arithmetic on induction variables and loop invariants, and loads
//! of words no store of the nest may reach through the same base) are left out of the graph;
//! the connected components that contain a store are the streams. Every branch condition
//! must be shared, so each copy runs exactly the iterations of the original.
//!
//! Copy j keeps the stores of stream j and whatever they need; copy 1 runs first. That
//! is the original program when no store of one stream touches a word that another stream
//! reads or writes: the order of the accesses within a stream is unchanged, and an access
//! of a stream sees the same words as before. Those pairs are proved disjoint statically
//! (different global symbols, distinct objects, constant ranges through one base) or by a
//! run-time test in front of the copies, with the unchanged nest as the fallback: every
//! access is `base + sum(c_v * v) + sum(c_h * t_h) + off` over invariants `v` and the
//! iteration numbers `t_h` of the nest's counted loops (`for (k = k0; k < K; k++)`, `K`
//! and `k0` invariant), so its words over the whole run are one span computed before the
//! nest. The test also asks `1 <= trips < 2^20` of every loop a span depends on.
//!
//! Declined: calls, volatile accesses, divisions and other effects; an address that is not
//! of that form (an uncertain stride); a value of the nest used after it; a branch that
//! depends on a stream; one stream; more than [`MAX_STREAMS`]. A nest is split only when
//! every copy is a nest [`crate::interchange`] matches (`interchange::section_loops`), so
//! the split is never an end in itself. Every value is computed by the same operations
//! from the same operands as before: the result is bit-exact.
//!
//! Pass order: after the first cleanup, before complete unrolling, which would otherwise
//! unroll the section loop of the joint nest (it skips the section loops of the copies,
//! as of any nest the interchange matches).

use crate::interchange::{pure, Gen, Next};
use crate::ir::*;
use crate::loopcopy::{self, Loop};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// The most streams one nest is split into.
pub(crate) const MAX_STREAMS: usize = 8;
/// Trip counts at or above this bound send the run-time test to the original nest.
const MAX_TRIPS: i64 = 1 << 20;

// TRLC-LINKS: REQ-TC-1220
/// `SIR_SPLIT_STREAMS_DEBUG=1`: why a nest was not split.
fn fail<T>(why: &str) -> Option<T> {
    if std::env::var_os("SIR_SPLIT_STREAMS_DEBUG").is_some() {
        eprintln!("split_streams: no ({})", why);
    }
    None
}

/// The object an address points into: a global symbol or a pointer from before the nest.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Base {
    Sym(String),
    Val(Value),
}

/// An affine value `base + sum(vars) + sum(c_h * t_h) + off`: `vars` are i32 values from
/// before the nest, `t_h` the iteration number of the loop headed by `h` (from 0).
#[derive(Clone, Debug, PartialEq, Eq, Default)]
struct Aff {
    base: Option<Base>,
    vars: BTreeMap<Value, i64>,
    ts: BTreeMap<usize, i64>,
    off: i64,
}

impl Aff {
    // TRLC-LINKS: REQ-TC-1222
    fn int(off: i64) -> Aff {
        Aff {
            off,
            ..Aff::default()
        }
    }

    // TRLC-LINKS: REQ-TC-1222
    /// `self + sign * o`; at most one base, and only added.
    fn add(mut self, o: &Aff, sign: i64) -> Option<Aff> {
        match (&self.base, &o.base) {
            (_, None) => {}
            (None, Some(b)) if sign == 1 => self.base = Some(b.clone()),
            _ => return None,
        }
        for (v, c) in &o.vars {
            let e = self.vars.entry(*v).or_insert(0);
            *e = e.checked_add(c.checked_mul(sign)?)?;
        }
        for (h, c) in &o.ts {
            let e = self.ts.entry(*h).or_insert(0);
            *e = e.checked_add(c.checked_mul(sign)?)?;
        }
        self.vars.retain(|_, c| *c != 0);
        self.ts.retain(|_, c| *c != 0);
        self.off = self.off.checked_add(o.off.checked_mul(sign)?)?;
        self.small().then_some(self)
    }

    // TRLC-LINKS: REQ-TC-1222
    /// `self * c` for an integer (no base).
    fn scale(mut self, c: i64) -> Option<Aff> {
        if self.base.is_some() {
            return None;
        }
        for x in self.vars.values_mut().chain(self.ts.values_mut()) {
            *x = x.checked_mul(c)?;
        }
        self.vars.retain(|_, c| *c != 0);
        self.ts.retain(|_, c| *c != 0);
        self.off = self.off.checked_mul(c)?;
        self.small().then_some(self)
    }

    // TRLC-LINKS: REQ-TC-1222
    /// Coefficients and offsets small enough that no span computed at run time wraps
    /// (with trip counts below [`MAX_TRIPS`]).
    fn small(&self) -> bool {
        let c = |x: &i64| x.abs() <= 1 << 10;
        self.vars.values().all(c) && self.ts.values().all(c) && self.off.abs() <= 1 << 20
    }

    // TRLC-LINKS: REQ-TC-1222
    fn konst(&self) -> Option<i64> {
        (self.base.is_none() && self.vars.is_empty() && self.ts.is_empty()).then_some(self.off)
    }
}

/// An operand of a trip count: a constant or a value from before the nest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Opnd {
    C(i64),
    V(Value),
}

/// A loop of the nest: its body, its induction variables (parameter: entry value, step)
/// and its trip count `bound - init` if its test is `k < bound` on a unit-step counter
/// with an invariant start and bound.
struct Lp {
    body: BTreeSet<usize>,
    ivs: BTreeMap<Value, (Value, i64)>,
    trips: Option<(Opnd, Opnd)>,
}

impl Lp {
    // TRLC-LINKS: REQ-TC-1222
    fn konst(&self) -> Option<i64> {
        match self.trips? {
            (Opnd::C(b), Opnd::C(i)) => Some(b - i),
            _ => None,
        }
    }
}

/// Where in a loop an access sits: in its body after the test (`t` in `0..T`) or after the
/// loop (`t = T`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Range {
    Inside,
    After,
}

/// The words one access (or several merged) may touch over the whole nest:
/// `base + vars + [lo, hi] + terms`, each term `c * t_h` with `t_h` over its range.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Sp {
    base: Base,
    /// A value of the base, for the object analysis.
    rep: Value,
    vars: BTreeMap<Value, i64>,
    terms: Vec<(usize, i64, Range)>,
    lo: i64,
    hi: i64,
}

impl Sp {
    // TRLC-LINKS: REQ-TC-1223
    /// Whether `o` has the same symbolic part (so the two merge or compare by constants).
    fn same_shape(&self, o: &Sp) -> bool {
        self.base == o.base && self.vars == o.vars && self.terms == o.terms
    }
}

/// A node of the dependence graph: a value of the nest or a store (block, position).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    V(Value),
    S(usize, usize),
}

/// Union-find over nodes.
#[derive(Default)]
struct Uf {
    up: BTreeMap<Node, Node>,
}

impl Uf {
    // TRLC-LINKS: REQ-TC-1221
    fn find(&mut self, n: Node) -> Node {
        let mut r = n;
        while let Some(&p) = self.up.get(&r) {
            if p == r {
                break;
            }
            r = p;
        }
        self.up.insert(n, r);
        r
    }
    // TRLC-LINKS: REQ-TC-1221
    fn join(&mut self, a: Node, b: Node) {
        let (x, y) = (self.find(a), self.find(b));
        if x != y {
            self.up.insert(x, y);
        }
    }
}

/// One memory access of the nest.
struct Access {
    at: (usize, usize),
    store: bool,
    sp: Sp,
}

/// What the analysis found: the streams' stores and the span pairs to test at run time.
struct Plan {
    l: Loop,
    streams: Vec<BTreeSet<(usize, usize)>>,
    pairs: Vec<(Sp, Sp)>,
    loops: BTreeMap<usize, Lp>,
}

/// The nest under analysis.
struct Cx<'a> {
    f: &'a Function,
    l: &'a Loop,
    def: BTreeMap<Value, (usize, usize)>,
    params: BTreeMap<Value, (usize, usize)>,
    consts: BTreeMap<Value, i64>,
    loops: BTreeMap<usize, Lp>,
}

/// The instructions of `blocks`: (block, position, instruction).
// TRLC-LINKS: REQ-TC-1221
fn insts_in<'f>(
    f: &'f Function,
    blocks: impl IntoIterator<Item = usize> + 'f,
) -> impl Iterator<Item = (usize, usize, &'f Inst)> + 'f {
    blocks.into_iter().flat_map(move |b| {
        f.blocks[b]
            .insts
            .iter()
            .enumerate()
            .map(move |(k, x)| (b, k, x))
    })
}

/// The block parameters of `blocks`: (block, position, parameter).
// TRLC-LINKS: REQ-TC-1221
fn params_in<'f>(
    f: &'f Function,
    blocks: impl IntoIterator<Item = usize> + 'f,
) -> impl Iterator<Item = (usize, usize, Value)> + 'f {
    blocks.into_iter().flat_map(move |b| {
        f.blocks[b]
            .params
            .iter()
            .enumerate()
            .map(move |(k, p)| (b, k, *p))
    })
}

/// The values the branches of `srcs` pass to parameter `k` of block `pb`.
// TRLC-LINKS: REQ-TC-1221
fn passed(f: &Function, srcs: &[usize], (pb, k): (usize, usize)) -> Vec<Value> {
    srcs.iter()
        .flat_map(|s| f.blocks[*s].term.targets())
        .filter(|t| t.block.0 as usize == pb)
        .map(|t| t.args[k])
        .collect()
}

/// The branch condition of a block, if it has one.
// TRLC-LINKS: REQ-TC-1221
fn cond_of(b: &BlockData) -> Option<Value> {
    match &b.term {
        Term::CondBr(c, ..) | Term::Switch(c, ..) => Some(*c),
        _ => None,
    }
}

impl<'a> Cx<'a> {
    // TRLC-LINKS: REQ-TC-1221
    fn new(f: &'a Function, l: &'a Loop) -> Cx<'a> {
        let all = 0..f.blocks.len();
        let params = params_in(f, all.clone())
            .map(|(b, k, p)| (p, (b, k)))
            .collect();
        let def = insts_in(f, all.clone())
            .filter_map(|(b, k, x)| Some((x.result?, (b, k))))
            .collect();
        let consts = insts_in(f, all)
            .filter_map(|(_, _, x)| match (x.op, &x.imm) {
                (Opcode::Const, Imm::Int(c)) => Some((x.result?, *c)),
                _ => None,
            })
            .collect();
        Cx {
            f,
            l,
            def,
            params,
            consts,
            loops: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-1221
    fn inside(&self, v: Value) -> bool {
        let b = self.def.get(&v).or(self.params.get(&v)).map(|x| x.0);
        b.is_some_and(|b| self.l.body.contains(&b))
    }

    // TRLC-LINKS: REQ-TC-1221
    fn inst(&self, v: Value) -> Option<&'a Inst> {
        self.def.get(&v).map(|(b, k)| &self.f.blocks[*b].insts[*k])
    }

    // TRLC-LINKS: REQ-TC-1221
    /// The operands of an instruction's result, or the values passed to a block parameter
    /// by the branches inside the nest and its entry.
    fn operands(&self, v: Value) -> Vec<Value> {
        match self.inst(v) {
            Some(x) => x.args.clone(),
            None => {
                let srcs: Vec<usize> = self.l.body.iter().copied().chain([self.l.pre]).collect();
                passed(self.f, &srcs, self.params[&v])
            }
        }
    }

    // TRLC-LINKS: REQ-TC-1222
    /// An induction variable: (its loop's header, entry value, step).
    fn iv(&self, v: Value) -> Option<(usize, Value, i64)> {
        let (b, _) = self.params.get(&v)?;
        let (init, step) = self.loops.get(b)?.ivs.get(&v)?;
        Some((*b, *init, *step))
    }

    // TRLC-LINKS: REQ-TC-1222
    /// `v` as an affine value over the nest's iteration numbers.
    fn aff(&self, v: Value, depth: u32) -> Option<Aff> {
        if depth > 24 {
            return None;
        }
        if let Some(c) = self.consts.get(&v) {
            return Some(Aff::int(*c));
        }
        if !self.inside(v) {
            // A symbol's address that licm moved out of the nest is still the symbol: one
            // base per symbol, whichever copy of its address an access uses.
            if let Some(x) = self.inst(v).filter(|x| x.op == Opcode::Addr) {
                return self.aff_inst(x, depth);
            }
            return self.invariant(v);
        }
        if let Some((h, init, step)) = self.iv(v) {
            let t = Aff {
                ts: [(h, step)].into_iter().collect(),
                ..Aff::default()
            };
            return self.aff(init, depth + 1)?.add(&t, 1);
        }
        self.aff_inst(self.inst(v)?, depth)
    }

    // TRLC-LINKS: REQ-TC-1222
    /// A value from before the nest: a base pointer or an invariant integer.
    fn invariant(&self, v: Value) -> Option<Aff> {
        match self.f.ty(v) {
            Type::Ptr(_) => Some(Aff {
                base: Some(Base::Val(v)),
                ..Aff::default()
            }),
            Type::I32 => Some(Aff {
                vars: [(v, 1)].into_iter().collect(),
                ..Aff::default()
            }),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-1222
    /// The affine value of instruction `x`: a symbol's address, a sum, an i32 difference,
    /// product or shift.
    fn aff_inst(&self, x: &Inst, depth: u32) -> Option<Aff> {
        let int = x.result.is_some_and(|r| self.f.ty(r) == Type::I32);
        let arg = |k: usize| self.aff(x.args[k], depth + 1);
        match (x.op, &x.imm) {
            (Opcode::Addr, Imm::Sym(s, off)) => Some(Aff {
                base: Some(Base::Sym(s.clone())),
                off: *off,
                ..Aff::default()
            }),
            (Opcode::Add | Opcode::PtrAdd, _) => arg(0)?.add(&arg(1)?, 1),
            (Opcode::Sub, _) if int => arg(0)?.add(&arg(1)?, -1),
            (Opcode::Mul | Opcode::Shl, _) if int => scaled(x.op, (arg(0)?, arg(1)?)),
            _ => None,
        }
    }
}

// TRLC-LINKS: REQ-TC-1222
/// `a * b` with one side constant, or `a << b` by a constant 0..=10.
fn scaled(op: Opcode, (a, b): (Aff, Aff)) -> Option<Aff> {
    match (op, a.konst(), b.konst()) {
        (Opcode::Mul, Some(c), _) => b.scale(c),
        (Opcode::Mul, _, Some(c)) => a.scale(c),
        (Opcode::Shl, _, Some(c)) if (0..=10).contains(&c) => a.scale(1 << c),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1221
/// The loops of the nest (headers inside it with a back edge): one entry, one latch, the
/// header the only block that leaves the loop, by a `cbr` whose first target stays.
fn find_loops(cx: &mut Cx, g: (&[Vec<Block>], &[Option<Block>])) -> Option<()> {
    let l = cx.l;
    for &h in &l.body {
        if let Some(lp) = loop_at(cx, g, h)? {
            cx.loops.insert(h, lp);
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-1221
/// The loop headed by `h`: `Some(None)` if `h` heads no loop, `None` if it heads one of
/// another shape.
fn loop_at(
    cx: &Cx,
    (preds, idom): (&[Vec<Block>], &[Option<Block>]),
    h: usize,
) -> Option<Option<Lp>> {
    let f = cx.f;
    let hb = Block(h as u32);
    let (latches, entries): (Vec<usize>, Vec<usize>) = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .partition(|p| idom[*p].is_some() && dominates(idom, hb, Block(*p as u32)));
    if latches.is_empty() {
        return Some(None);
    }
    let ([latch], [entry]) = (latches.as_slice(), entries.as_slice()) else {
        return fail("loop entries or latches");
    };
    let body = loopcopy::body_of(preds, h, &latches);
    let Term::CondBr(c, stay, _) = &f.blocks[h].term else {
        return fail("loop test");
    };
    if leaves_early(f, (&body, h)) || !body.contains(&(stay.block.0 as usize)) {
        return fail("loop exits");
    }
    let ivs = induction(cx, h, (*entry, *latch))?;
    Some(Some(Lp {
        trips: trips(cx, (h, *c), &ivs),
        body,
        ivs,
    }))
}

// TRLC-LINKS: REQ-TC-1221
/// A block of the loop other than its header `h` branches out of it.
fn leaves_early(f: &Function, (body, h): (&BTreeSet<usize>, usize)) -> bool {
    body.iter()
        .filter(|b| **b != h)
        .flat_map(|b| f.blocks[*b].term.targets())
        .any(|t| !body.contains(&(t.block.0 as usize)))
}

// TRLC-LINKS: REQ-TC-1222
/// The header's parameters that step by a constant: `p -> (entry value, step)`.
fn induction(
    cx: &Cx,
    h: usize,
    (entry, latch): (usize, usize),
) -> Option<BTreeMap<Value, (Value, i64)>> {
    let f = cx.f;
    let edge = |from: usize| {
        let hits: Vec<&Target> = f.blocks[from]
            .term
            .targets()
            .into_iter()
            .filter(|t| t.block.0 as usize == h)
            .collect();
        match hits.as_slice() {
            [t] => Some(t.args.clone()),
            _ => None,
        }
    };
    let (Some(init), Some(next)) = (edge(entry), edge(latch)) else {
        return fail("loop edges");
    };
    let step = |k: usize, p: Value| {
        cx.inst(next[k])
            .filter(|x| matches!(x.op, Opcode::Add | Opcode::PtrAdd) && x.args[0] == p)
            .and_then(|x| cx.consts.get(&x.args[1]))
    };
    Some(
        params_in(f, [h])
            .filter_map(|(_, k, p)| Some((p, (init[k], *step(k, p)?))))
            .collect(),
    )
}

// TRLC-LINKS: REQ-TC-1222
/// The loop's trip count `bound - init` if its test `c` is `k < bound` on an i32 counter
/// `k` of step 1 whose start and bound are constants or values from before the nest.
fn trips(
    cx: &Cx,
    (h, c): (usize, Value),
    ivs: &BTreeMap<Value, (Value, i64)>,
) -> Option<(Opnd, Opnd)> {
    let x = cx.inst(c)?;
    let lt = x.op == Opcode::Cmp && x.imm == Imm::Cond(Cond::Lt);
    if !lt || cx.def.get(&c)?.0 != h {
        return None;
    }
    let (k, bound) = (x.args[0], x.args[1]);
    let (init, 1) = *ivs.get(&k)? else {
        return None;
    };
    if cx.f.ty(k) != Type::I32 {
        return None;
    }
    let opnd = |v: Value| match cx.consts.get(&v) {
        Some(c) => Some(Opnd::C(*c)),
        None if !cx.inside(v) => Some(Opnd::V(v)),
        None => None,
    };
    Some((opnd(bound)?, opnd(init)?))
}

// TRLC-LINKS: REQ-TC-1221
/// An instruction the split cannot copy: volatile, an integer division, or an effect
/// other than a load or a store.
fn effect(f: &Function, x: &Inst) -> bool {
    let mem = matches!(x.op, Opcode::Load | Opcode::Store);
    let div = matches!(x.op, Opcode::Div | Opcode::Rem);
    let int_div = div && x.result.is_some_and(|r| !f.ty(r).is_float());
    let copyable = mem || pure(x);
    x.flags.vol || int_div || !copyable
}

// TRLC-LINKS: REQ-TC-1221
/// A value of the nest is used after it, or its exit edge carries arguments.
fn escapes(cx: &Cx) -> bool {
    let (f, l) = (cx.f, cx.l);
    let (xb, x) = l.exit;
    let carries = f.blocks[xb]
        .term
        .targets()
        .iter()
        .any(|t| t.block.0 as usize == x && !t.args.is_empty());
    let defs = loopcopy::defined_in(f, &l.body);
    let used_after = (0..f.blocks.len())
        .filter(|b| !l.body.contains(b))
        .flat_map(|b| loopcopy::uses_of_block(&f.blocks[b]))
        .any(|v| defs.contains(&v));
    carries || used_after
}

// TRLC-LINKS: REQ-TC-1221
/// The nest has an inner loop, only pure instructions, non-volatile loads and stores, and
/// no value used after it.
fn nest_ok(cx: &Cx) -> Option<()> {
    if cx.loops.len() < 2 {
        return fail("no inner loop");
    }
    if insts_in(cx.f, cx.l.body.iter().copied()).any(|(_, _, x)| effect(cx.f, x)) {
        return fail("instruction with an effect");
    }
    if escapes(cx) {
        return fail("value used after the nest");
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-1222
/// The span of an access at `addr` of `words` words in block `b`.
fn span(cx: &Cx, (addr, words, b): (Value, i64, usize)) -> Option<Sp> {
    let a = cx.aff(addr, 0).or_else(|| fail("address not affine"))?;
    let base = a.base.clone().or_else(|| fail("absolute address"))?;
    let rep = match &base {
        Base::Val(v) => *v,
        Base::Sym(_) => base_value(cx, addr)?,
    };
    let terms =
        a.ts.iter()
            .map(|(h, c)| Some((*h, *c, range_in(cx, (*h, b))?)))
            .collect::<Option<Vec<_>>>()?;
    Some(Sp {
        base,
        rep,
        vars: a.vars,
        terms,
        lo: a.off,
        hi: a.off + words - 1,
    })
}

// TRLC-LINKS: REQ-TC-1222
/// Where block `b` sits in the loop headed by `h`: in its body or after it (an access in
/// the header itself is declined).
fn range_in(cx: &Cx, (h, b): (usize, usize)) -> Option<Range> {
    if b == h {
        return fail("access in a loop header");
    }
    Some(if cx.loops[&h].body.contains(&b) {
        Range::Inside
    } else {
        Range::After
    })
}

// TRLC-LINKS: REQ-TC-1222
/// The `addr @sym` an address is computed from (for the object analysis).
fn base_value(cx: &Cx, v: Value) -> Option<Value> {
    let mut v = v;
    for _ in 0..24 {
        let x = cx.inst(v)?;
        match x.op {
            Opcode::Addr => return Some(v),
            Opcode::PtrAdd | Opcode::Add => v = x.args[0],
            _ => return None,
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-1222
/// Whether `x` is a load or a store, and of how many words.
fn mem_op(f: &Function, x: &Inst) -> Option<(bool, i64)> {
    match x.op {
        Opcode::Load => Some((false, x.ty?.words() as i64)),
        Opcode::Store => Some((true, f.ty(x.args[1]).words() as i64)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1222
/// Every load and store of the nest with its span.
fn accesses(cx: &Cx) -> Option<Vec<Access>> {
    insts_in(cx.f, cx.l.body.iter().copied())
        .filter_map(|(b, k, x)| Some((b, k, x, mem_op(cx.f, x)?)))
        .map(|(b, k, x, (store, words))| {
            Some(Access {
                at: (b, k),
                store,
                sp: span(cx, (x.args[0], words, b))?,
            })
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-1222
/// The constant word interval of a span whose terms all have constant trip counts.
fn const_interval(loops: &BTreeMap<usize, Lp>, s: &Sp) -> Option<(i64, i64)> {
    let (mut lo, mut hi) = (s.lo, s.hi);
    for (h, c, r) in &s.terms {
        let t = loops[h].konst().filter(|t| *t >= 1)?;
        let (a, b) = match r {
            Range::Inside => (0, c * (t - 1)),
            Range::After => (c * t, c * t),
        };
        lo += a.min(b);
        hi += a.max(b);
    }
    Some((lo, hi))
}

// TRLC-LINKS: REQ-TC-1223
/// The bases of the two spans are different objects: two symbols, or two values the
/// object analysis tells apart.
fn distinct(obj: &[crate::opt::Obj], (a, b): (&Sp, &Sp)) -> bool {
    match (&a.base, &b.base) {
        (Base::Sym(x), Base::Sym(y)) => x != y,
        (x, y) => x != y && crate::opt::distinct_objects(obj, a.rep, b.rep),
    }
}

// TRLC-LINKS: REQ-TC-1223
/// The two spans never share a word: different objects, or one base and symbolic part
/// with constant intervals apart.
fn disjoint(cx: &Cx, obj: &[crate::opt::Obj], (a, b): (&Sp, &Sp)) -> bool {
    if distinct(obj, (a, b)) {
        return true;
    }
    if !a.same_shape(b) {
        return false;
    }
    match (const_interval(&cx.loops, a), const_interval(&cx.loops, b)) {
        (Some((l1, h1)), Some((l2, h2))) => h1 < l2 || h2 < l1,
        _ => false,
    }
}

/// The shared values: every copy may compute them.
struct Shared {
    vals: BTreeSet<Value>,
}

impl Shared {
    // TRLC-LINKS: REQ-TC-1221
    /// A value of the nest that belongs to a stream.
    fn own(&self, cx: &Cx, v: Value) -> bool {
        cx.inside(v) && !self.vals.contains(&v)
    }
}

// TRLC-LINKS: REQ-TC-1221
/// The shared values: block parameters, pure instructions and the loads in `free` whose
/// operands (and, for parameters, incoming values) are all shared or from before the nest
/// (greatest fixed point).
fn shared(cx: &Cx, free: &BTreeSet<(usize, usize)>) -> Shared {
    let f = cx.f;
    let body = || cx.l.body.iter().copied();
    let insts = insts_in(f, body())
        .filter(|(b, k, x)| pure(x) || (x.op == Opcode::Load && free.contains(&(*b, *k))))
        .filter_map(|(_, _, x)| x.result);
    let mut vals: BTreeSet<Value> = params_in(f, body()).map(|x| x.2).chain(insts).collect();
    loop {
        let gone = unshared(cx, &vals);
        if gone.is_empty() {
            return Shared { vals };
        }
        for v in gone {
            vals.remove(&v);
        }
    }
}

// TRLC-LINKS: REQ-TC-1221
/// The candidates in `vals` with an operand of the nest that is not a candidate.
fn unshared(cx: &Cx, vals: &BTreeSet<Value>) -> Vec<Value> {
    let ok = |a: &Value| !cx.inside(*a) || vals.contains(a);
    vals.iter()
        .copied()
        .filter(|v| !cx.operands(*v).iter().all(ok))
        .collect()
}

// TRLC-LINKS: REQ-TC-1221
/// The node of instruction `x` at (b, k) in the graph: a store, or a result of a stream.
fn inst_node(cx: &Cx, sh: &Shared, (b, k, x): (usize, usize, &Inst)) -> Option<Node> {
    match (x.op, x.result) {
        (Opcode::Store, _) => Some(Node::S(b, k)),
        (_, Some(r)) if sh.own(cx, r) => Some(Node::V(r)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1221
/// Joins every stream value with its stream operands and every stream parameter with its
/// stream incoming values.
fn value_edges(cx: &Cx, sh: &Shared, uf: &mut Uf) {
    param_edges(cx, sh, uf);
    let body = cx.l.body.iter().copied();
    for (n, x) in insts_in(cx.f, body).filter_map(|i| Some((inst_node(cx, sh, i)?, i.2))) {
        uf.find(n);
        for a in x.args.iter().filter(|a| sh.own(cx, **a)) {
            uf.join(n, Node::V(*a));
        }
    }
}

// TRLC-LINKS: REQ-TC-1221
/// Joins every stream parameter with its stream incoming values.
fn param_edges(cx: &Cx, sh: &Shared, uf: &mut Uf) {
    let body = cx.l.body.iter().copied();
    for (_, _, p) in params_in(cx.f, body).filter(|x| sh.own(cx, x.2)) {
        for a in cx.operands(p).into_iter().filter(|a| sh.own(cx, *a)) {
            uf.join(Node::V(p), Node::V(a));
        }
    }
}

// TRLC-LINKS: REQ-TC-1221
/// The node of an access: its store, or its load's result if it belongs to a stream.
fn access_node(cx: &Cx, sh: &Shared, a: &Access) -> Option<Node> {
    let x = &cx.f.blocks[a.at.0].insts[a.at.1];
    inst_node(cx, sh, (a.at.0, a.at.1, x))
}

// TRLC-LINKS: REQ-TC-1221
/// Two accesses through one base, one a store, whose spans may meet.
fn meet(cx: &Cx, obj: &[crate::opt::Obj], (a, b): (&Access, &Access)) -> bool {
    let write = a.store || b.store;
    write && a.sp.base == b.sp.base && !disjoint(cx, obj, (&a.sp, &b.sp))
}

// TRLC-LINKS: REQ-TC-1221
/// Joins the accesses through one base that may meet.
fn memory_edges(cx: &Cx, sh: &Shared, (accs, obj, uf): (&[Access], &[crate::opt::Obj], &mut Uf)) {
    let pairs = accs
        .iter()
        .enumerate()
        .flat_map(|(i, a)| accs[i + 1..].iter().map(move |b| (a, b)));
    for (a, b) in pairs.filter(|p| meet(cx, obj, *p)) {
        if let (Some(x), Some(y)) = (access_node(cx, sh, a), access_node(cx, sh, b)) {
            uf.join(x, y);
        }
    }
}

// TRLC-LINKS: REQ-TC-1221
/// The loads no store through the same base may reach (they read the same words in every
/// copy unless a store through another base does, which the pairs test).
fn free_loads(cx: &Cx, accs: &[Access], obj: &[crate::opt::Obj]) -> BTreeSet<(usize, usize)> {
    accs.iter()
        .filter(|a| !a.store && !accs.iter().any(|s| s.store && meet(cx, obj, (s, a))))
        .map(|a| a.at)
        .collect()
}

/// The streams: their stores (by first store) and the stream of each component.
type Streams = (Vec<BTreeSet<(usize, usize)>>, BTreeMap<Node, usize>);

// TRLC-LINKS: REQ-TC-1221
/// The components with a store, in the order of their first store.
fn streams_of(cx: &Cx, uf: &mut Uf) -> Streams {
    let mut stream_of: BTreeMap<Node, usize> = BTreeMap::new();
    let mut streams: Vec<BTreeSet<(usize, usize)>> = Vec::new();
    let stores = insts_in(cx.f, cx.l.body.iter().copied()).filter(|x| x.2.op == Opcode::Store);
    for (b, k, _) in stores {
        let n = streams.len();
        let s = *stream_of.entry(uf.find(Node::S(b, k))).or_insert(n);
        if s == n {
            streams.push(BTreeSet::new());
        }
        streams[s].insert((b, k));
    }
    (streams, stream_of)
}

// TRLC-LINKS: REQ-TC-1221
fn stream_set(uf: &mut Uf, stream_of: &BTreeMap<Node, usize>, n: Node) -> BTreeSet<usize> {
    stream_of.get(&uf.find(n)).copied().into_iter().collect()
}

// TRLC-LINKS: REQ-TC-1221
/// Where the shared values' uses start: the operands of every stream node (with its
/// stream), and branch conditions and the operands of shared parameters (all streams).
fn user_seeds(
    cx: &Cx,
    sh: &Shared,
    (uf, st): (&mut Uf, &Streams),
) -> Vec<(Value, BTreeSet<usize>)> {
    let all: BTreeSet<usize> = (0..st.0.len()).collect();
    let body = || cx.l.body.iter().copied();
    let mut seeds: Vec<(Value, BTreeSet<usize>)> = Vec::new();
    for (_, _, p) in params_in(cx.f, body()) {
        let s = match sh.vals.contains(&p) {
            true => all.clone(),
            false => stream_set(uf, &st.1, Node::V(p)),
        };
        seeds.extend(cx.operands(p).into_iter().map(|a| (a, s.clone())));
    }
    for (n, x) in insts_in(cx.f, body()).filter_map(|i| Some((inst_node(cx, sh, i)?, i.2))) {
        let s = stream_set(uf, &st.1, n);
        seeds.extend(x.args.iter().map(|a| (*a, s.clone())));
    }
    let conds = body().filter_map(|b| cond_of(&cx.f.blocks[b]));
    seeds.extend(conds.map(|c| (c, all.clone())));
    seeds
}

// TRLC-LINKS: REQ-TC-1221
/// The streams each shared value is used by, from the seeds through the shared operands.
fn users(
    cx: &Cx,
    sh: &Shared,
    mut seeds: Vec<(Value, BTreeSet<usize>)>,
) -> BTreeMap<Value, BTreeSet<usize>> {
    let mut used: BTreeMap<Value, BTreeSet<usize>> = BTreeMap::new();
    while let Some((v, s)) = seeds.pop() {
        if !sh.vals.contains(&v) {
            continue;
        }
        let e = used.entry(v).or_default();
        let fresh = !s.is_subset(e) || e.is_empty();
        e.extend(s);
        if fresh {
            let e = e.clone();
            seeds.extend(cx.operands(v).into_iter().map(|a| (a, e.clone())));
        }
    }
    used
}

// TRLC-LINKS: REQ-TC-1221
/// The streams that make each access: a store's or a stream load's own, a shared load's
/// users.
fn access_streams(
    cx: &Cx,
    sh: &Shared,
    (accs, uf, st): (&[Access], &mut Uf, &Streams),
) -> Vec<BTreeSet<usize>> {
    let used = users(cx, sh, user_seeds(cx, sh, (&mut *uf, st)));
    let mut who = Vec::new();
    for a in accs {
        let r = cx.f.blocks[a.at.0].insts[a.at.1].result;
        let shared = r.filter(|r| sh.vals.contains(r));
        let s = match (shared, access_node(cx, sh, a)) {
            (Some(r), _) => used.get(&r).cloned().unwrap_or_default(),
            (None, Some(n)) => stream_set(uf, &st.1, n),
            (None, None) => BTreeSet::new(),
        };
        who.push(s);
    }
    who
}

/// A span with the streams that use it.
struct Region {
    sp: Sp,
    store: bool,
    streams: BTreeSet<usize>,
}

// TRLC-LINKS: REQ-TC-1223
/// The regions of the accesses, merged where the symbolic part and the streams agree (a
/// merged region stores if one of its accesses does).
fn regions(accs: &[Access], who: &[BTreeSet<usize>]) -> Vec<Region> {
    let mut out: Vec<Region> = Vec::new();
    for (a, streams) in accs.iter().zip(who).filter(|x| !x.1.is_empty()) {
        let same = |r: &&mut Region| r.streams == *streams && r.sp.same_shape(&a.sp);
        match out.iter_mut().find(same) {
            Some(r) => {
                r.sp.lo = r.sp.lo.min(a.sp.lo);
                r.sp.hi = r.sp.hi.max(a.sp.hi);
                r.store |= a.store;
            }
            None => out.push(Region {
                sp: a.sp.clone(),
                store: a.store,
                streams: streams.clone(),
            }),
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-1223
/// A store of one stream against an access some other stream makes.
fn crosses(a: &Region, b: &Region) -> bool {
    let hit = |s: &Region, o: &Region| s.store && o.streams.iter().any(|x| !s.streams.contains(x));
    hit(a, b) || hit(b, a)
}

// TRLC-LINKS: REQ-TC-1223
/// The pairs of regions of different streams, one stored, not disjoint statically; every
/// loop their spans depend on must have a counted trip.
fn cross_pairs(cx: &Cx, obj: &[crate::opt::Obj], regs: &[Region]) -> Option<Vec<(Sp, Sp)>> {
    let pairs: Vec<(Sp, Sp)> = regs
        .iter()
        .enumerate()
        .flat_map(|(i, a)| regs[i + 1..].iter().map(move |b| (a, b)))
        .filter(|(a, b)| crosses(a, b) && !disjoint(cx, obj, (&a.sp, &b.sp)))
        .map(|(a, b)| (a.sp.clone(), b.sp.clone()))
        .collect();
    let counted = pairs
        .iter()
        .flat_map(|(a, b)| a.terms.iter().chain(&b.terms))
        .all(|(h, _, _)| cx.loops[h].trips.is_some());
    if !counted {
        return fail("span of a loop without a counted trip");
    }
    if crate::opt::inject::on("split_streams_no_alias_test") {
        return Some(Vec::new());
    }
    Some(pairs)
}

// TRLC-LINKS: REQ-TC-1221
/// Every branch of the nest depends only on shared values.
fn branches_shared(cx: &Cx, sh: &Shared) -> Option<()> {
    let conds = cx.l.body.iter().filter_map(|b| cond_of(&cx.f.blocks[*b]));
    if conds.into_iter().any(|c| sh.own(cx, c)) {
        return fail("branch on a stream");
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-1221
/// Two to [`MAX_STREAMS`] streams.
fn count_ok(n: usize) -> Option<()> {
    match n {
        0 | 1 => fail("one stream"),
        n if n > MAX_STREAMS => fail("too many streams"),
        _ => Some(()),
    }
}

// TRLC-LINKS: REQ-TC-1221, REQ-TC-1222, REQ-TC-1223
/// Analyses the nest `l`: its streams and the pairs of spans the run-time test must prove
/// disjoint.
fn analyse(f: &Function, l: Loop, g: (&[Vec<Block>], &[Option<Block>])) -> Option<Plan> {
    let mut cx = Cx::new(f, &l);
    find_loops(&mut cx, g)?;
    nest_ok(&cx)?;
    let accs = accesses(&cx)?;
    let obj = crate::opt::object_of(f);
    let sh = shared(&cx, &free_loads(&cx, &accs, &obj));
    branches_shared(&cx, &sh)?;
    let mut uf = Uf::default();
    value_edges(&cx, &sh, &mut uf);
    memory_edges(&cx, &sh, (&accs, &obj, &mut uf));
    let st = streams_of(&cx, &mut uf);
    count_ok(st.0.len())?;
    let who = access_streams(&cx, &sh, (&accs, &mut uf, &st));
    let pairs = cross_pairs(&cx, &obj, &regions(&accs, &who))?;
    let loops = std::mem::take(&mut cx.loops);
    Some(Plan {
        l,
        streams: st.0,
        pairs,
        loops,
    })
}

// TRLC-LINKS: REQ-TC-1224
/// The guard's value of a trip-count operand.
fn opnd(g: &mut Gen, o: Opnd) -> Value {
    match o {
        Opnd::C(c) => g.int(c),
        Opnd::V(v) => v,
    }
}

// TRLC-LINKS: REQ-TC-1224
/// The low and high ends of `c * t` over its range (`t` in `0..T` inside the loop, `T`
/// after it).
fn term_ends(g: &mut Gen, (t, c, r): (Value, i64, Range)) -> (Value, Value) {
    let ck = g.int(c);
    let full = g.op((Type::I32, Opcode::Mul, Imm::None), vec![t, ck]);
    if r == Range::After {
        return (full, full);
    }
    // c * (T - 1) at one end, 0 at the other.
    let last = g.op((Type::I32, Opcode::Sub, Imm::None), vec![full, ck]);
    let z = g.int(0);
    if c > 0 {
        (z, last)
    } else {
        (last, z)
    }
}

// TRLC-LINKS: REQ-TC-1224
/// Emits `sp`'s low and high word addresses (trip counts `tt`).
fn emit_span(g: &mut Gen, sp: &Sp, tt: &BTreeMap<usize, Value>) -> (Value, Value) {
    let base = match &sp.base {
        Base::Val(v) => *v,
        Base::Sym(s) => {
            let ty = g.f.ty(sp.rep);
            g.op((ty, Opcode::Addr, Imm::Sym(s.clone(), 0)), vec![])
        }
    };
    let base = sp.vars.iter().fold(base, |b, (v, c)| {
        let k = g.int(*c);
        let m = g.op((Type::I32, Opcode::Mul, Imm::None), vec![*v, k]);
        g.ptradd(b, m)
    });
    let mut ends = [g.int(sp.lo), g.int(sp.hi)];
    for (h, c, r) in &sp.terms {
        let (lo, hi) = term_ends(g, (tt[h], *c, *r));
        ends[0] = g.op((Type::I32, Opcode::Add, Imm::None), vec![ends[0], lo]);
        ends[1] = g.op((Type::I32, Opcode::Add, Imm::None), vec![ends[1], hi]);
    }
    (g.ptradd(base, ends[0]), g.ptradd(base, ends[1]))
}

/// Test blocks: (instructions, condition, target if true, target if false).
type Chks = Vec<(Vec<Inst>, Value, Next, Next)>;

// TRLC-LINKS: REQ-TC-1224
/// The trip counts the spans use: constants in `1..2^20` as they are, the others computed
/// and tested in `1..2^20`.
fn trip_checks(g: &mut Gen, p: &Plan, chks: &mut Chks) -> BTreeMap<usize, Value> {
    let needed: BTreeSet<usize> = p
        .pairs
        .iter()
        .flat_map(|(a, b)| a.terms.iter().chain(&b.terms))
        .map(|t| t.0)
        .collect();
    let mut tt = BTreeMap::new();
    for h in needed {
        let lp = &p.loops[&h];
        if let Some(t) = lp.konst().filter(|t| (1..MAX_TRIPS).contains(t)) {
            tt.insert(h, g.int(t));
            continue;
        }
        let (bound, init) = lp.trips.unwrap();
        let (b, i) = (opnd(g, bound), opnd(g, init));
        let t = g.op((Type::I32, Opcode::Sub, Imm::None), vec![b, i]);
        tt.insert(h, t);
        let one = g.int(1);
        let none = g.cmp(Cond::Lt, t, one);
        let k = chks.len();
        chks.push((g.take(), none, Next::Slow, Next::Chk(k + 1)));
        let lim = g.int(MAX_TRIPS);
        let small = g.cmp(Cond::Lt, t, lim);
        chks.push((g.take(), small, Next::Chk(k + 2), Next::Slow));
    }
    tt
}

// TRLC-LINKS: REQ-TC-1224
/// The pair tests, each pair's spans computed in its own test block (once per span): one
/// span wholly below the other, else the other wholly below it, else the original nest.
fn pair_checks(g: &mut Gen, p: &Plan, (tt, chks): (&BTreeMap<usize, Value>, &mut Chks)) {
    let mut spans: Vec<(Sp, (Value, Value))> = Vec::new();
    let mut span_of = |g: &mut Gen, sp: &Sp| {
        if let Some((_, v)) = spans.iter().find(|(s, _)| s == sp) {
            return *v;
        }
        let v = emit_span(g, sp, tt);
        spans.push((sp.clone(), v));
        v
    };
    for (q, (a, b)) in p.pairs.iter().enumerate() {
        let (al, ah) = span_of(g, a);
        let (bl, bh) = span_of(g, b);
        let ok = match q + 1 == p.pairs.len() {
            true => Next::Fast,
            false => Next::Chk(chks.len() + 2),
        };
        let below = g.cmp(Cond::Lt, ah, bl);
        let k = chks.len();
        chks.push((g.take(), below, ok, Next::Chk(k + 1)));
        let above = g.cmp(Cond::Lt, bh, al);
        chks.push((g.take(), above, ok, Next::Slow));
    }
}

// TRLC-LINKS: REQ-TC-1224
/// The run-time test: trip counts, then the pairs.
fn build_guard(f: &mut Function, p: &Plan) -> Chks {
    let mut g = Gen { f, out: Vec::new() };
    let mut chks = Vec::new();
    let tt = trip_checks(&mut g, p, &mut chks);
    pair_checks(&mut g, p, (&tt, &mut chks));
    chks
}

// TRLC-LINKS: REQ-TC-1225
/// Copy `j` of the nest, entered from block `entries[j]`, leaving to the next entry (the
/// last to the nest's exit), with only stream j's stores and what they need. Returns its
/// blocks.
fn copy_stream(f: &mut Function, p: &Plan, (j, entries): (usize, &[usize])) -> BTreeSet<usize> {
    let l = &p.l;
    let (xb, x) = l.exit;
    let blocks = loopcopy::copy_body(f, &l.body);
    let next = entries.get(j + 1).copied().unwrap_or(x);
    for t in f.blocks[blocks[&xb]].term.targets_mut() {
        if t.block.0 as usize == x {
            t.block = Block(next as u32);
        }
    }
    for (b, nb) in &blocks {
        let mut k = 0;
        f.blocks[*nb].insts.retain(|i| {
            let other = i.op == Opcode::Store && !p.streams[j].contains(&(*b, k));
            k += 1;
            !other
        });
    }
    f.blocks[entries[j]].term = Term::Br(Target {
        block: Block(blocks[&l.header] as u32),
        args: loopcopy::entry_args(f, l),
    });
    let set: BTreeSet<usize> = blocks.values().copied().collect();
    prune(f, (&set, entries[j]));
    set
}

// TRLC-LINKS: REQ-TC-1224
/// Enters the first copy from the nest's preheader under the run-time test (the original
/// nest is the fallback), or without one when there is nothing to test.
fn enter(f: &mut Function, p: &Plan, first: usize) {
    let to = |b: usize| Target {
        block: Block(b as u32),
        args: vec![],
    };
    let pre = p.l.pre;
    if p.pairs.is_empty() {
        f.blocks[pre].term = Term::Br(to(first));
        return;
    }
    let args = loopcopy::entry_args(f, &p.l);
    let chks = build_guard(f, p);
    let c0 = f.blocks.len();
    let slow = c0 + chks.len();
    let blk = |n: Next| match n {
        Next::Chk(k) => c0 + k,
        Next::Fast => first,
        Next::Slow => slow,
    };
    for (insts, c, t, e) in chks {
        let b = f.add_block().0 as usize;
        f.blocks[b].insts = insts;
        f.blocks[b].term = Term::CondBr(c, to(blk(t)), to(blk(e)));
    }
    let s = f.add_block().0 as usize;
    f.blocks[s].term = Term::Br(Target {
        block: Block(p.l.header as u32),
        args,
    });
    f.blocks[pre].term = Term::Br(to(c0));
    let tests: Vec<usize> = (c0..slow).collect();
    crate::guard::mark(f, (&tests, slow), crate::guard::GuardKind::Disjoint);
}

// TRLC-LINKS: REQ-TC-1225
/// Copies the nest once per stream, chained in stream order, and enters them ([`enter`]).
/// Returns the copies' block sets.
fn transform(f: &mut Function, p: &Plan) -> Vec<BTreeSet<usize>> {
    let entries: Vec<usize> = (0..p.streams.len())
        .map(|_| f.add_block().0 as usize)
        .collect();
    let copies = (0..p.streams.len())
        .map(|j| copy_stream(f, p, (j, &entries)))
        .collect();
    enter(f, p, entries[0]);
    copies
}

/// Where the values of a copy are defined: instruction results and block parameters.
struct Defs {
    def: BTreeMap<Value, (usize, usize)>,
    param: BTreeMap<Value, (usize, usize)>,
}

// TRLC-LINKS: REQ-TC-1225
/// The values the copy `set` (entered from `entry`) needs: the operands of its stores and
/// branch conditions, and through them every operand and incoming value.
fn live_in(f: &Function, (set, entry): (&BTreeSet<usize>, usize)) -> BTreeSet<Value> {
    let blocks = || set.iter().copied();
    let d = Defs {
        def: insts_in(f, blocks())
            .filter_map(|(b, k, x)| Some((x.result?, (b, k))))
            .collect(),
        param: params_in(f, blocks())
            .map(|(b, k, p)| (p, (b, k)))
            .collect(),
    };
    let stores = insts_in(f, blocks()).filter(|x| x.2.op == Opcode::Store);
    let mut work: Vec<Value> = stores.flat_map(|x| x.2.args.iter().copied()).collect();
    work.extend(blocks().filter_map(|b| cond_of(&f.blocks[b])));
    let srcs: Vec<usize> = blocks().chain([entry]).collect();
    let mut live = BTreeSet::new();
    while let Some(v) = work.pop() {
        if live.insert(v) {
            work.extend(needs(f, (&d, &srcs), v));
        }
    }
    live
}

// TRLC-LINKS: REQ-TC-1225
/// What value `v` of a copy needs: its instruction's operands or the values passed to its
/// parameter by the branches of `srcs`.
fn needs(f: &Function, (d, srcs): (&Defs, &[usize]), v: Value) -> Vec<Value> {
    if let Some((b, k)) = d.def.get(&v) {
        return f.blocks[*b].insts[*k].args.clone();
    }
    d.param
        .get(&v)
        .map_or(Vec::new(), |at| passed(f, srcs, *at))
}

// TRLC-LINKS: REQ-TC-1225
/// Removes the parameters of block `b` that `keep` marks dead, and their arguments in the
/// branches of `srcs`.
fn strip_params(f: &mut Function, (b, keep): (usize, &[bool]), srcs: &[usize]) {
    let mut it = keep.iter();
    f.blocks[b].params.retain(|_| *it.next().unwrap());
    for s in srcs {
        let into_b = f.blocks[*s].term.targets_mut().into_iter();
        for t in into_b.filter(|t| t.block.0 as usize == b) {
            let mut it = keep.iter();
            t.args.retain(|_| *it.next().unwrap());
        }
    }
}

// TRLC-LINKS: REQ-TC-1225
/// Removes from the copy `set` (entered from `entry`) the instructions and block
/// parameters no kept store, branch or loop test needs (cycles through loop parameters
/// included, which `dce` and `remove_dead_params` keep).
fn prune(f: &mut Function, (set, entry): (&BTreeSet<usize>, usize)) {
    let live = live_in(f, (set, entry));
    let srcs: Vec<usize> = set.iter().copied().chain([entry]).collect();
    for &b in set {
        f.blocks[b]
            .insts
            .retain(|x| x.op == Opcode::Store || x.result.is_some_and(|r| live.contains(&r)));
        let keep: Vec<bool> = f.blocks[b]
            .params
            .iter()
            .map(|p| live.contains(p))
            .collect();
        if keep.contains(&false) {
            strip_params(f, (b, &keep), &srcs);
        }
    }
}

// TRLC-LINKS: REQ-TC-1220, REQ-TC-1226, REQ-TC-1247
/// Splits the first nest not in `tried` that the analysis accepts and whose copies the
/// interchange then matches; returns whether it split one. A nest that
/// [`crate::pairstreams`] takes is left to it (with `-fpair-streams`).
fn split_one(f: &mut Function, tried: &mut BTreeSet<usize>) -> bool {
    let idom = idoms(f);
    let preds = f.preds();
    for h in 1..f.blocks.len() {
        if tried.contains(&h) {
            continue;
        }
        let Some(l) = loopcopy::nest_at(f, h) else {
            continue;
        };
        tried.insert(h);
        if crate::pairstreams::enabled(f) && crate::pairstreams::pairable(f, h) {
            continue;
        }
        let Some(p) = analyse(f, l, (&preds, &idom)) else {
            continue;
        };
        if let Some(trial) = interchangeable(f, &p) {
            *f = trial;
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-1226
/// The split function, if every copy is a cascade the interchange matches.
fn interchangeable(f: &Function, p: &Plan) -> Option<Function> {
    let mut trial = f.clone();
    let copies = transform(&mut trial, p);
    let hit = crate::interchange::section_loops(&trial);
    if !copies.iter().all(|c| hit.iter().any(|h| c.contains(h))) {
        return fail("a copy is not a cascade the interchange matches");
    }
    Some(trial)
}

// TRLC-LINKS: REQ-TC-1220, REQ-TC-1226
/// Splits every nest of independent streams (at most 4 per function) whose copies the
/// interchange then matches; see the module comment. Returns whether it changed `f`.
pub fn split_streams(f: &mut Function) -> bool {
    let mut tried: BTreeSet<usize> = BTreeSet::new();
    let mut changed = false;
    for _ in 0..4 {
        if !split_one(f, &mut tried) {
            break;
        }
        changed = true;
    }
    changed
}

/// A nest split on a copy of the function, for [`crate::pairstreams`].
pub(crate) struct Trial {
    /// The function with the nest split (the original nest is the run-time test's fallback).
    pub(crate) f: Function,
    /// The blocks of each stream's copy, in stream order.
    pub(crate) copies: Vec<BTreeSet<usize>>,
    /// The headers of the original nest's inner loops.
    pub(crate) inner: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-1241
/// The nest headed by `h` split into its streams on a copy of `f`, if the analysis accepts
/// it (whatever the interchange makes of the copies).
pub(crate) fn split_trial(f: &Function, h: usize) -> Option<Trial> {
    let l = loopcopy::nest_at(f, h)?;
    let p = analyse(f, l, (&f.preds(), &idoms(f)))?;
    let inner = p.loops.keys().copied().filter(|x| *x != h).collect();
    let mut trial = f.clone();
    let copies = transform(&mut trial, &p);
    Some(Trial {
        f: trial,
        copies,
        inner,
    })
}
