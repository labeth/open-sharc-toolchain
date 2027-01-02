// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Value ranges of 32-bit integer indexes, for the word spans of indexed addresses: an
//! access `ptradd b, x` with `x` in `[lo, hi]` reaches only the words
//! `[off(b) + lo, off(b) + hi + width - 1]` of `b`'s root, so it provably misses the other
//! fields of a struct that holds a ring buffer (`d->buf[(i - k) & m]`), a clamped index
//! (`buf[n < 0 ? 0 : n > 47 ? 47 : n]`), a remainder (`buf[n % 48]`) or a scaled one.
//! Used by loop memory promotion and versioning (docs/perf.md, "Third optimisation phase";
//! ADR-TC-INDEX-SPANS).

use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Closed range of a value's integer meaning (signed for `i32`, unsigned for `u32`).
pub(crate) type Range = (i64, i64);

/// A word span: root, lowest and highest word offset.
type Span<R> = (R, i64, i64);

/// Root and constant offset of an address (the caller's address keys).
type KeyOf<'k, R> = &'k dyn Fn(Value) -> (R, i64);

/// Largest index bound (in words) a span is built from: far below 2^31, so an offset plus
/// an index never wraps (sir-tv assumes addresses below 2^30).
const SPAN_LIMIT: i64 = 1 << 24;

/// Recursion depth of the range evaluator.
const DEPTH: u32 = 8;

/// Memoised range evaluator of a function's 32-bit integer values.
pub(crate) struct Ranges<'f> {
    f: &'f Function,
    def: BTreeMap<Value, &'f Inst>,
    /// Incoming arguments of each block parameter.
    incoming: BTreeMap<Value, Vec<Value>>,
    memo: BTreeMap<Value, Range>,
    busy: BTreeSet<Value>,
    /// Ranges assumed inside the arm of a select (the condition's refinement); results
    /// computed under assumptions are not memoised. They hold for the values as the select
    /// reads them, so [`Ranges::param_range`] drops them.
    assumed: BTreeMap<Value, Range>,
    /// The blocks that are entered only where a loop's test `x < n` holds, by the tested `x`.
    tested: BTreeMap<Value, (Block, Value)>,
    idom: Vec<Option<Block>>,
}

impl<'f> Ranges<'f> {
    // TRLC-LINKS: REQ-TC-144
    pub(crate) fn new(f: &'f Function) -> Ranges<'f> {
        let def: BTreeMap<Value, &Inst> = f
            .blocks
            .iter()
            .flat_map(|b| b.insts.iter())
            .filter_map(|i| Some((i.result?, i)))
            .collect();
        let mut incoming: BTreeMap<Value, Vec<Value>> = BTreeMap::new();
        let edges = f.blocks.iter().flat_map(|b| b.term.targets());
        for t in edges {
            let params = &f.blocks[t.block.0 as usize].params;
            params
                .iter()
                .zip(&t.args)
                .for_each(|(p, a)| incoming.entry(*p).or_default().push(*a));
        }
        let tested = tested(f, &def);
        let idom = if tested.is_empty() {
            Vec::new()
        } else {
            crate::verify::idoms(f)
        };
        Ranges {
            f,
            tested,
            idom,
            def,
            incoming,
            memo: BTreeMap::new(),
            busy: BTreeSet::new(),
            assumed: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-144
    /// The range of `v`, if it is an `i32`/`u32` value (the whole type when nothing more is
    /// known).
    pub(crate) fn range(&mut self, v: Value) -> Option<Range> {
        matches!(self.f.ty(v), Type::I32 | Type::U32).then(|| self.eval(v, DEPTH))
    }

    // TRLC-LINKS: REQ-TC-144
    /// Range of the `i32`/`u32` value `v`: every result is sound (a cycle or the depth
    /// limit gives the whole type), so every result is kept.
    fn eval(&mut self, v: Value, depth: u32) -> Range {
        let t = self.f.ty(v);
        if let Some(r) = self.known(v) {
            return r;
        }
        if depth == 0 || !self.busy.insert(v) {
            return full(t);
        }
        let r = match self.def.get(&v).copied() {
            Some(i) => self.inst_range(i, t, depth - 1),
            None => self.param_range(v, depth - 1),
        }
        .filter(|r| fits(*r, t))
        .unwrap_or(full(t));
        self.busy.remove(&v);
        if self.assumed.is_empty() {
            self.memo.insert(v, r);
        }
        r
    }

    // TRLC-LINKS: REQ-TC-144
    /// The range of `v` without evaluating it: the whole `i32` for other types, an assumed
    /// range inside a select's arm, or the memoised one.
    fn known(&self, v: Value) -> Option<Range> {
        if !matches!(self.f.ty(v), Type::I32 | Type::U32) {
            return Some(full(Type::I32));
        }
        let memo = self.memo.get(&v).filter(|_| self.assumed.is_empty());
        self.assumed.get(&v).or(memo).copied()
    }

    // TRLC-LINKS: REQ-TC-144
    /// A block parameter: the hull of its incoming arguments, evaluated without the assumed
    /// ranges. An argument from a loop's back edge is a value of the round before, for which
    /// the condition of this round says nothing (`u < 10 ? p : 0` with `p` the last `u`).
    fn param_range(&mut self, v: Value, depth: u32) -> Option<Range> {
        if let Some(r) = self.counter_range(v, depth) {
            return Some(r);
        }
        let args = self.incoming.get(&v)?.clone();
        let assumed = std::mem::take(&mut self.assumed);
        let mut out: Option<Range> = None;
        for a in args {
            let r = self.eval(a, depth);
            out = Some(out.map_or(r, |o| hull(o, r)));
        }
        self.assumed = assumed;
        out
    }

    // TRLC-LINKS: REQ-TC-144
    /// The counter `v` of a loop `for (v = a; v < n; v += c)`, `c > 0`: from `a` up to the
    /// value that ends the loop, at most `n - 1 + c`.
    fn counter_range(&mut self, v: Value, depth: u32) -> Option<Range> {
        let &(body, n) = self.tested.get(&v)?;
        let args = self.incoming.get(&v)?.clone();
        let (next, entry): (Vec<Value>, Vec<Value>) = args
            .iter()
            .partition(|a| self.step_in(body, v, **a).is_some());
        let step = next
            .iter()
            .filter_map(|a| self.step_in(body, v, *a))
            .max()?;
        let &[start] = entry.as_slice() else {
            return None;
        };
        let assumed = std::mem::take(&mut self.assumed);
        let (a, n) = (self.eval(start, depth), self.eval(n, depth));
        self.assumed = assumed;
        Some((a.0, a.1.max(n.1 - 1 + step)))
    }

    // TRLC-LINKS: REQ-TC-144
    /// `c` of `next = v + c`, `c > 0`, computed where the block `body` was passed.
    fn step_in(&self, body: Block, v: Value, next: Value) -> Option<i64> {
        let i = self.def.get(&next)?;
        if i.op != Opcode::Add || i.args[0] != v || i.flags.sat {
            return None;
        }
        let by = self.def.get(&i.args[1])?;
        let c = match (by.op, &by.imm) {
            (Opcode::Const, Imm::Int(c)) => *c,
            _ => return None,
        };
        let makes = |b: &BlockData| b.insts.iter().any(|k| k.result == Some(next));
        let home = Block(self.f.blocks.iter().position(makes)? as u32);
        let inside = crate::verify::dominates(&self.idom, body, home);
        (inside && (1..SPAN_LIMIT).contains(&c)).then_some(c)
    }

    // TRLC-LINKS: REQ-TC-144
    /// `select c, a, b` with `c = cmp u, w`: `a` evaluated where the compare holds and `b`
    /// where it does not, each with `u` and `w` narrowed by it (clamps written as
    /// conditionals: `x < 0 ? 0 : x > 47 ? 47 : x` is in `[0, 47]`).
    fn select_range(&mut self, i: &Inst, depth: u32) -> Range {
        let refine = self.def.get(&i.args[0]).and_then(|c| match (c.op, &c.imm) {
            (Opcode::Cmp, Imm::Cond(cond)) => Some((*cond, c.args[0], c.args[1])),
            _ => None,
        });
        let arm = |s: &mut Self, v: Value, holds: bool| -> Range {
            let Some((cond, u, w)) = refine else {
                return s.eval(v, depth);
            };
            let ints = |x: Value| matches!(s.f.ty(x), Type::I32 | Type::U32);
            if !ints(u) || s.f.ty(u) != s.f.ty(w) {
                return s.eval(v, depth);
            }
            let (ru, rw) = (s.eval(u, depth), s.eval(w, depth));
            let cond = if holds { cond } else { negate(cond) };
            let saved = s.assumed.clone();
            if let Some(n) = narrow(ru, cond, rw) {
                s.assumed.insert(u, n);
            }
            if let Some(n) = narrow(rw, swap(cond), ru) {
                s.assumed.insert(w, n);
            }
            let r = s.eval(v, depth);
            s.assumed = saved;
            r
        };
        let a = arm(self, i.args[1], true);
        let b = arm(self, i.args[2], false);
        hull(a, b)
    }

    // TRLC-LINKS: REQ-TC-144
    /// A conversion or bit cast of `s`: a boolean is 0 or 1; between i32 and u32 the same
    /// integer while it is in both ranges.
    fn conv_range(&mut self, s: Value, depth: u32) -> Option<Range> {
        if self.f.ty(s) == Type::I1 {
            return Some((0, 1));
        }
        Some(self.eval(s, depth)).filter(|r| r.0 >= 0 && r.1 < 1 << 31)
    }

    // TRLC-LINKS: REQ-TC-144
    fn inst_range(&mut self, i: &Inst, t: Type, depth: u32) -> Option<Range> {
        match i.op {
            Opcode::Const => match i.imm {
                Imm::Int(n) => Some((norm(n, t), norm(n, t))),
                _ => None,
            },
            Opcode::Select => Some(self.select_range(i, depth)),
            Opcode::Conv | Opcode::Bitcast => self.conv_range(i.args[0], depth),
            op if i.args.len() == 2 => {
                let (a, b) = (self.eval(i.args[0], depth), self.eval(i.args[1], depth));
                bit_range((op, t), a, b).or_else(|| arith_range(op, a, b))
            }
            _ => None,
        }
    }
}

// TRLC-LINKS: REQ-TC-144
/// Range of a mask, remainder or shift of values in `a` and `b` (type `t`).
fn bit_range((op, t): (Opcode, Type), a: Range, b: Range) -> Option<Range> {
    let konst = |r: Range| (r.0 == r.1).then_some(r.0);
    match op {
        Opcode::And => and_range(a, b),
        Opcode::Rem => {
            let c = konst(b).filter(|c| *c > 0)?;
            Some(if a.0 >= 0 {
                (0, (c - 1).min(a.1))
            } else {
                (-(c - 1), c - 1)
            })
        }
        Opcode::Shl => {
            let k = konst(b).filter(|k| (0..24).contains(k))?;
            Some(scale(a, 1 << k))
        }
        Opcode::Shr => {
            let k = konst(b).filter(|k| (0..32).contains(k))?;
            (t == Type::I32 || a.0 >= 0).then_some((a.0 >> k, a.1 >> k))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-144
/// Range of `x & y`: a non-negative constant mask bounds it; two non-negative operands
/// bound it by the smaller maximum.
fn and_range(a: Range, b: Range) -> Option<Range> {
    let mask = |r: Range| (r.0 == r.1 && r.0 >= 0).then_some(r.0);
    match (mask(a).or(mask(b)), a.0 >= 0 && b.0 >= 0) {
        (Some(c), _) => Some((0, c)),
        (None, true) => Some((0, a.1.min(b.1))),
        (None, false) => None,
    }
}

// TRLC-LINKS: REQ-TC-144
/// Range of a sum, difference, product by a constant, minimum or maximum of values in `a`
/// and `b`.
fn arith_range(op: Opcode, a: Range, b: Range) -> Option<Range> {
    let konst = |r: Range| (r.0 == r.1).then_some(r.0);
    match op {
        Opcode::Add => Some((a.0 + b.0, a.1 + b.1)),
        Opcode::Sub => Some((a.0 - b.1, a.1 - b.0)),
        Opcode::Mul => match (konst(a), konst(b)) {
            (_, Some(c)) => Some(scale(a, c)),
            (Some(c), _) => Some(scale(b, c)),
            _ => None,
        },
        Opcode::Min | Opcode::Max => Some(min_max(op, a, b)),
        _ => None,
    }
}

/// The compare that holds when `cond` does not.
// TRLC-LINKS: REQ-TC-144
fn negate(c: Cond) -> Cond {
    match c {
        Cond::Eq => Cond::Ne,
        Cond::Ne => Cond::Eq,
        Cond::Lt => Cond::Ge,
        Cond::Le => Cond::Gt,
        Cond::Gt => Cond::Le,
        Cond::Ge => Cond::Lt,
    }
}

/// `cond` with its operands swapped (`a < b` is `b > a`).
// TRLC-LINKS: REQ-TC-144
fn swap(c: Cond) -> Cond {
    match c {
        Cond::Lt => Cond::Gt,
        Cond::Le => Cond::Ge,
        Cond::Gt => Cond::Lt,
        Cond::Ge => Cond::Le,
        c => c,
    }
}

/// The values of `u` (in `ru`) for which `u cond w` can hold with `w` in `rw`; `None` when
/// nothing is learnt or the range would be empty (an arm that never runs keeps its range).
// TRLC-LINKS: REQ-TC-144
fn narrow(ru: Range, cond: Cond, rw: Range) -> Option<Range> {
    let (lo, hi) = match cond {
        Cond::Lt => (ru.0, ru.1.min(rw.1 - 1)),
        Cond::Le => (ru.0, ru.1.min(rw.1)),
        Cond::Gt => (ru.0.max(rw.0 + 1), ru.1),
        Cond::Ge => (ru.0.max(rw.0), ru.1),
        Cond::Eq => (ru.0.max(rw.0), ru.1.min(rw.1)),
        Cond::Ne => return None,
    };
    (lo <= hi && (lo, hi) != ru).then_some((lo, hi))
}

/// The range of `min`/`max` of values in `a` and `b`.
// TRLC-LINKS: REQ-TC-144
fn min_max(op: Opcode, a: Range, b: Range) -> Range {
    if op == Opcode::Min {
        (a.0.min(b.0), a.1.min(b.1))
    } else {
        (a.0.max(b.0), a.1.max(b.1))
    }
}

/// Every value of type `t` (`i32` or `u32`).
// TRLC-LINKS: REQ-TC-144
fn full(t: Type) -> Range {
    if t == Type::U32 {
        (0, u32::MAX as i64)
    } else {
        (i32::MIN as i64, i32::MAX as i64)
    }
}

/// `n` (bits as given by `const`) as the integer it means in type `t`.
// TRLC-LINKS: REQ-TC-144
fn norm(n: i64, t: Type) -> i64 {
    if t == Type::U32 {
        n as u32 as i64
    } else {
        n as i32 as i64
    }
}

/// Whether every integer of `r` is a value of type `t` (no wrap happened).
// TRLC-LINKS: REQ-TC-144
fn fits(r: Range, t: Type) -> bool {
    let (lo, hi) = full(t);
    lo <= r.0 && r.0 <= r.1 && r.1 <= hi
}

// TRLC-LINKS: REQ-TC-144
fn hull(a: Range, b: Range) -> Range {
    (a.0.min(b.0), a.1.max(b.1))
}

/// `r` times the constant `c` (saturating, so an overflow fails [`fits`]).
// TRLC-LINKS: REQ-TC-144
fn scale(r: Range, c: i64) -> Range {
    let (x, y) = (r.0.saturating_mul(c), r.1.saturating_mul(c));
    (x.min(y), x.max(y))
}

// TRLC-LINKS: REQ-TC-144
/// The block parameters `x` with a test `x < n` whose true edge alone enters a block: that
/// block and `n`.
fn tested(f: &Function, def: &BTreeMap<Value, &Inst>) -> BTreeMap<Value, (Block, Value)> {
    let preds = f.preds();
    let test = |b: &BlockData| {
        let Term::CondBr(c, yes, no) = &b.term else {
            return None;
        };
        let own_edge = yes.block != no.block && preds[yes.block.0 as usize].len() == 1;
        let cmp = def.get(c).filter(|i| i.imm == Imm::Cond(Cond::Lt))?;
        let param = !def.contains_key(&cmp.args[0]);
        (own_edge && param).then_some((cmp.args[0], (yes.block, cmp.args[1])))
    };
    f.blocks.iter().filter_map(test).collect()
}

/// `x < n` holds in `block`, which is entered only over the true edge of that unsigned test.
struct Bounded {
    block: Block,
    x: Value,
    n: i64,
}

// TRLC-LINKS: REQ-TC-144
/// What block `b`'s branch proves about a counter in its first target.
fn bounded(
    (f, preds): (&Function, &[Vec<Block>]),
    ranges: &Ranges,
    (b, consts): (&BlockData, &BTreeMap<Value, i64>),
) -> Option<Bounded> {
    let Term::CondBr(c, yes, no) = &b.term else {
        return None;
    };
    let block = yes.block;
    let own_edge = block != no.block && preds[block.0 as usize].len() == 1;
    let cmp = ranges.def.get(c).filter(|i| i.op == Opcode::Cmp)?;
    let x = cmp.args[0];
    let less = cmp.imm == Imm::Cond(Cond::Lt) && f.ty(x) == Type::U32;
    if block.0 == 0 || !own_edge || !less {
        return None;
    }
    let &n = consts.get(&cmp.args[1])?;
    (1..SPAN_LIMIT)
        .contains(&n)
        .then_some(Bounded { block, x, n })
}

// TRLC-LINKS: REQ-TC-144
/// Word spans of indexed addresses: for `ptradd b, x` with a non-constant `x` in
/// `[lo, hi]` (both below 2^24 in magnitude) and `key_of(b) = (root, off)`, the span
/// `(root, off + lo, off + hi)`; a constant `ptradd` of a spanned address shifts its span.
pub(crate) fn index_spans<R: Clone + Ord>(
    f: &Function,
    consts: &BTreeMap<Value, i64>,
    key_of: &dyn Fn(Value) -> (R, i64),
) -> BTreeMap<Value, (R, i64, i64)> {
    let mut ranges = Ranges::new(f);
    // In `if (i < N) a[i] = ...`, only the signed index conversion in the
    // taken block is bounded. The unsigned counter can reach N at the exit.
    let preds = f.preds();
    for b in &f.blocks {
        let Some(Bounded { block, x, n }) = bounded((f, &preds), &ranges, (b, consts)) else {
            continue;
        };
        let signed = f
            .block(block)
            .insts
            .iter()
            .filter(|i| i.op == Opcode::Conv && i.ty == Some(Type::I32) && !i.flags.sat);
        let index = signed.filter(|i| i.args[0] == x);
        let range = index.map(|i| (i.result.unwrap(), (0, n - 1)));
        ranges.memo.extend(range);
    }
    let mut out: BTreeMap<Value, (R, i64, i64)> = BTreeMap::new();
    let ptradds: Vec<&Inst> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == Opcode::PtrAdd && i.result.is_some())
        .collect();
    // Twice: a base defined in a later block than its use (block order is not dominance
    // order).
    let pass = |out: &mut BTreeMap<Value, (R, i64, i64)>, ranges: &mut Ranges| {
        for i in &ptradds {
            let base = out.get(&i.args[0]).cloned();
            let span = ptradd_span(((i.args[0], i.args[1]), base), (consts, key_of), ranges)
                .filter(|s| s.1.abs() < 1 << 30 && s.2.abs() < 1 << 30);
            out.extend(span.map(|s| (i.result.unwrap(), s)));
        }
    };
    pass(&mut out, &mut ranges);
    pass(&mut out, &mut ranges);
    out
}

// TRLC-LINKS: REQ-TC-144
/// The span of `ptradd b, x`: a constant offset shifts the span of a spanned base `base`;
/// an index in a small range spans that range from the base's span or its key.
fn ptradd_span<R: Clone + Ord>(
    ((b, x), base): ((Value, Value), Option<Span<R>>),
    (consts, key_of): (&BTreeMap<Value, i64>, KeyOf<R>),
    ranges: &mut Ranges,
) -> Option<Span<R>> {
    if let Some(c) = consts.get(&x) {
        let (root, lo, hi) = base?;
        return Some((root, lo + c, hi + c));
    }
    let small = |r: &Range| r.0.abs() < SPAN_LIMIT && r.1.abs() < SPAN_LIMIT;
    let (lo, hi) = ranges.range(x).filter(small)?;
    let (root, blo, bhi) = base.unwrap_or_else(|| {
        let (root, o) = key_of(b);
        (root, o, o)
    });
    Some((root, blo + lo, bhi + hi))
}
