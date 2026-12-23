// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! The unroll-and-jam's run-time alias test ([`crate::jamdep`]) hoisted out of the outer loop
//! (docs/perf.md, Paired outer iterations with alias tests).
//!
//! Per jammed pass the test checks that each `Post(o)` store word `S(o)` misses the words
//! iteration `o + 1` loads before it: one `Pre` word, or an inner-loop stream
//! `[A(o), A(o) + s (T - 1)]` (`T` inner iterations). Run every pass, it costs about as much
//! as a few inner iterations (the amp FIR: some 40 cycles per pass of 64 taps). When every
//! address is affine in the outer header parameters, which step by constants, and the inner
//! trip count does not depend on the outer iteration, one test at the outer loop's entry
//! covers all passes:
//!
//! - addresses that move by the same step per outer iteration keep their difference, so the
//!   per-pass test is the same at every pass: it is evaluated once with the entry values
//!   (exact);
//! - otherwise the hull of the store words over the outer iterations `k = 0 .. K - 1` must
//!   miss the hull of the loaded words, `[A(0) + min(0, s) (T - 1) + min(0, d) (K - 1),
//!   A(0) + max(0, s) (T - 1) + max(0, d) (K - 1)]` (`d` the per-iteration drift); the hull
//!   contains every word a pass can touch, so the test is sufficient.
//!
//! The words are compared as unsigned 32-bit addresses. `K - 1` and `T - 1` must be below
//! 2^20 and every step at most 2^10 in size, so each hull's extent stays below 2^31; the
//! test also checks that no hull wraps around the address space. If the test fails every
//! pass runs iteration `o` alone, the original code (crate::jam), so the result is the
//! original program's in both cases.

use crate::interchange::Gen;
use crate::ir::*;
use crate::jamdep::{Guard, Lin, Pair, Parts};
use crate::opt::{def_of, linear};
use std::collections::BTreeMap;

/// Bound on `K - 1` and `T - 1` (hull extents).
const SPAN_MAX: i64 = 1 << 20;
/// Bound on the size of a step or drift.
const STEP_MAX: i64 = 1 << 10;
/// Maximum hull extent eligible for the single-compare `lo < SAFE_LO_MAX` no-wrap check.
const SAFE_EXT_MAX: i64 = (1 << 22) - 1;
/// Contiguous top-10-bit threshold: `(a | b) < SAFE_LO_MAX` implies `a < SAFE_LO_MAX` and
/// `b < SAFE_LO_MAX`, so `lo + len < 2^32` for every `len <= SAFE_EXT_MAX`.
const SAFE_LO_MAX: i64 = 0xFFC0_0000u32 as i64;

/// The hoisted test: the outer loop's entry block, the code to append to it, and the
/// condition (true: every jammed pass is exact).
pub(crate) struct Hoisted {
    pub(crate) at: usize,
    pub(crate) insts: Vec<Inst>,
    pub(crate) ok: Value,
}

/// The outer loop as the test sees it.
struct Outer<'a> {
    p: &'a Parts<'a>,
    /// The entry block (a plain branch to the header).
    at: usize,
    /// Header parameter -> its value on the entry edge.
    entry: BTreeMap<Value, Value>,
    /// Header parameter -> its step per outer iteration.
    steps: BTreeMap<Value, i64>,
}

/// An address's entry value form and its drift per outer iteration.
struct Moving {
    form: Lin,
    drift: i64,
}

/// Short-circuiting stage chain builder ending at `join(ok: i1)`. The chain is complete after
/// every stage: the last one enters the join, whatever stages came before it.
struct Stages<'a> {
    f: &'a mut Function,
    /// The block of the first stage.
    at: usize,
    /// The block of the latest stage, if any.
    last: Option<usize>,
    jt: Target,
    jf: Target,
    safe_lo: Option<Value>,
}

type InnerRange = Option<(Value, Option<Value>)>;
type PairEmitCtx<'a> = (&'a BTreeMap<Value, Value>, InnerRange, Value, usize);

/// Store and load of a pair and the load's step per inner iteration.
type Access = (Moving, Moving, i64);

/// What the hoisted test decides about, in values of the outer loop's entry.
struct Question<'a> {
    entry: &'a BTreeMap<Value, Value>,
    /// The outer counter and its bound.
    outer: (Value, Value),
    /// The inner counter and its bound, if a pair has a load in the inner loop.
    inner: Option<(Value, Value)>,
    /// The pairs with a load before the inner loop, and those with a load in it.
    pairs: (Vec<Access>, Vec<Access>),
    /// The outer iterations per jammed pass.
    k: usize,
}

impl<'a> Stages<'a> {
    // TRLC-LINKS: REQ-TC-421, REQ-TC-561, REQ-TC-602, REQ-TC-1601
    /// Appends a stage: `insts`, then to the join with true when `cond` holds, else with
    /// false. The stage before it, which entered the join with true, now enters this one.
    fn stage(&mut self, insts: Vec<Inst>, cond: Value) {
        let b = match self.last {
            None => self.at,
            Some(prev) => self.after(prev),
        };
        self.f.blocks[b].insts.extend(insts);
        self.f.blocks[b].term = Term::CondBr(cond, self.jt.clone(), self.jf.clone());
        self.last = Some(b);
    }

    // TRLC-LINKS: REQ-TC-1601
    /// A new block that the stage `prev` enters when its condition holds.
    fn after(&mut self, prev: usize) -> usize {
        let next = self.f.add_block().0 as usize;
        if let Term::CondBr(_, on_true, _) = &mut self.f.blocks[prev].term {
            *on_true = to_blk(next);
        }
        next
    }

    // TRLC-LINKS: REQ-TC-421, REQ-TC-561, REQ-TC-602
    fn emit_pairs(&mut self, pairs: &[Access], ctx: PairEmitCtx<'_>) {
        let (entry, inner, k1, k) = ctx;
        for (s, a, step) in pairs {
            let (cond, insts) = {
                let mut gen = Gen {
                    f: self.f,
                    out: Vec::new(),
                };
                let mut cache = BTreeMap::new();
                let mut pctx = PairCtx {
                    entry,
                    cache: &mut cache,
                    safe_lo: &mut self.safe_lo,
                };
                let c = pair_test(&mut gen, &mut pctx, (s, a, *step, inner, k1, k));
                (c, gen.take())
            };
            self.stage(insts, cond);
        }
    }

    // TRLC-LINKS: REQ-TC-421, REQ-TC-561, REQ-TC-602
    fn finish_safe_lo(&mut self) {
        let Some(lo_or) = self.safe_lo else {
            return;
        };
        let (cond, insts) = {
            let mut gen = Gen {
                f: self.f,
                out: Vec::new(),
            };
            let lim = konst(&mut gen, SAFE_LO_MAX);
            let c = gen.cmp(Cond::Lt, lo_or, lim);
            (c, gen.take())
        };
        self.stage(insts, cond);
    }
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-561, REQ-TC-602
fn to_join(join: usize, val: Value) -> Target {
    Target {
        block: Block(join as u32),
        args: vec![val],
    }
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-561, REQ-TC-602
fn to_blk(b: usize) -> Target {
    Target {
        block: Block(b as u32),
        args: vec![],
    }
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-561, REQ-TC-602
fn emit_inner_bound(
    st: &mut Stages<'_>,
    inner: Option<(Value, Value)>,
    span_max: Value,
) -> Option<(Value, Option<Value>)> {
    let (i0, b) = inner?;
    let i0_zero = is_const_zero(st.f, i0);
    let (t1, c_t, insts_t) = {
        let mut gen = Gen {
            f: st.f,
            out: Vec::new(),
        };
        let t1 = minus_one(&mut gen, (b, i0));
        let c_t = gen.cmp(Cond::Lt, t1, span_max);
        (t1, c_t, gen.take())
    };
    st.stage(insts_t, c_t);
    Some((t1, i0_zero.then_some(b)))
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-561, REQ-TC-602
fn emit_stage0(
    f: &mut Function,
    (bound, t): (Value, Value),
) -> ((Value, Value), (Value, Value, Value), Vec<Inst>) {
    let mut gen = Gen { f, out: Vec::new() };
    let ct = gen.op((Type::I1, Opcode::Const, Imm::Int(1)), vec![]);
    let cf = gen.op((Type::I1, Opcode::Const, Imm::Int(0)), vec![]);
    let sm = konst(&mut gen, SPAN_MAX);
    let k1 = minus_one(&mut gen, (bound, t));
    let ck = gen.cmp(Cond::Lt, k1, sm);
    ((ct, cf), (sm, k1, ck), gen.take())
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-561, REQ-TC-602, REQ-TC-1601
/// Appends the test of `q` to block `at` as short-circuiting blocks, so that pair temporaries
/// do not interfere. They end at a new block `join(ok: i1)`, which takes over the terminator
/// of `at`; returns the join and `ok`.
fn emit_test(f: &mut Function, at: usize, q: &Question<'_>) -> (usize, Value) {
    let orig_term = std::mem::replace(&mut f.blocks[at].term, Term::Open);
    let join = f.add_block().0 as usize;
    let ok = f.new_value(Type::I1);
    f.blocks[join].params.push(ok);
    f.blocks[join].term = orig_term;
    let ((c_true, c_false), (span_max, k1, c_k), stage0) = emit_stage0(f, (q.outer.1, q.outer.0));
    let mut st = Stages {
        f,
        at,
        last: None,
        jt: to_join(join, c_true),
        jf: to_join(join, c_false),
        safe_lo: None,
    };
    st.stage(stage0, c_k);
    st.emit_pairs(&q.pairs.0, (q.entry, None, k1, q.k));
    let inner_trip = emit_inner_bound(&mut st, q.inner, span_max);
    st.emit_pairs(&q.pairs.1, (q.entry, inner_trip, k1, q.k));
    st.finish_safe_lo();
    (join, ok)
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-561, REQ-TC-602
/// The hoisted test of guard `g` for a `k`-way jam ([`emit_test`]) in the outer loop's entry.
pub(crate) fn hoist(f: &mut Function, (g, k): (&Guard, usize), p: &Parts) -> Option<Hoisted> {
    if std::env::var_os("SIR_NO_JAM_HOIST").is_some() {
        return None;
    }
    let o = outer(f, p)?;
    let outer = outer_trip(f, &o)?;
    let inner = match g.trip {
        Some((k, b)) => Some((o.invariant(f, p.init[k])?, o.invariant(f, b)?)),
        None => None,
    };
    let (mut before, mut within) = (Vec::new(), Vec::new());
    for x in &g.pairs {
        let kind = if x.in_loop { &mut within } else { &mut before };
        kind.push(o.pair(f, g, x)?);
    }
    let q = Question {
        entry: &o.entry,
        outer,
        inner,
        pairs: (before, within),
        k,
    };
    let (at, ok) = emit_test(f, o.at, &q);
    Some(Hoisted {
        at,
        insts: Vec::new(),
        ok,
    })
}

// TRLC-LINKS: REQ-TC-561
/// Whether `hoist` can hoist guard `g` out of the outer loop (read-only check, no IR
/// emitted).
pub(crate) fn can_hoist(f: &Function, g: &Guard, p: &Parts) -> bool {
    if std::env::var_os("SIR_NO_JAM_HOIST").is_some() {
        return false;
    }
    let Some(o) = outer(f, p) else {
        return false;
    };
    if outer_trip(f, &o).is_none() {
        return false;
    }
    if let Some((k, b)) = g.trip {
        if o.invariant(f, p.init[k]).is_none() || o.invariant(f, b).is_none() {
            return false;
        }
    }
    g.pairs.iter().all(|x| o.pair(f, g, x).is_some())
}

// TRLC-LINKS: REQ-TC-421
/// The outer loop's entry block and the steps of its header parameters (those that step
/// by a constant).
fn outer<'a>(f: &Function, p: &'a Parts<'a>) -> Option<Outer<'a>> {
    let idom = crate::verify::idoms(f);
    let h = Block(p.h as u32);
    let mut entries = f.preds()[p.h]
        .iter()
        .filter(|b| !crate::verify::dominates(&idom, h, **b))
        .map(|b| b.0 as usize)
        .collect::<Vec<_>>();
    let at = entries.pop().filter(|_| entries.is_empty())?;
    let Term::Br(t) = &f.blocks[at].term else {
        return None;
    };
    let params = &f.blocks[p.h].params;
    let entry = params.iter().copied().zip(t.args.iter().copied()).collect();
    let mut steps = BTreeMap::new();
    for x in params {
        let (m, c) = p.shift.apply((BTreeMap::from([(*x, 1u32)]), 0));
        if m == BTreeMap::from([(*x, 1u32)]) {
            steps.insert(*x, i64::from(c as i32));
        }
    }
    Some(Outer {
        p,
        at,
        entry,
        steps,
    })
}

// TRLC-LINKS: REQ-TC-421
/// The outer counter and bound: the outer condition `cmp.lt t, n` on a header parameter
/// stepping by one, `n` defined outside the nest (both as entry values).
fn outer_trip(f: &Function, o: &Outer) -> Option<(Value, Value)> {
    let (b, k) = def_of(f, o.p.outer?)?;
    let c = &f.blocks[b].insts[k];
    if c.op != Opcode::Cmp || c.imm != Imm::Cond(Cond::Lt) || !f.ty(c.args[0]).is_int() {
        return None;
    }
    if o.steps.get(&c.args[0]) != Some(&1) || o.p.in_nest(f, c.args[1]) {
        return None;
    }
    Some((o.entry[&c.args[0]], c.args[1]))
}

impl Outer<'_> {
    // TRLC-LINKS: REQ-TC-421
    /// The drift per outer iteration of the form `l`, if each leaf is a stepping header
    /// parameter or defined outside the nest, and the drift is small.
    fn drift(&self, f: &Function, l: &Lin) -> Option<i64> {
        let mut d = 0i64;
        for (x, m) in &l.0 {
            let s = match self.steps.get(x) {
                Some(s) => *s,
                None if !self.p.in_nest(f, *x) => 0,
                None => return None,
            };
            d += s * i64::from(*m as i32);
        }
        (d.abs() <= STEP_MAX).then_some(d)
    }

    // TRLC-LINKS: REQ-TC-421
    /// `v` at the outer loop's entry when it does not change across outer iterations: a
    /// value from outside the nest or a header parameter that does not step.
    fn invariant(&self, f: &Function, v: Value) -> Option<Value> {
        match (self.steps.get(&v), self.entry.get(&v)) {
            (Some(0), Some(e)) => Some(*e),
            (None, None) if !self.p.in_nest(f, v) => Some(v),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-421
    /// The store and load addresses of pair `x` (the load as iteration `o + 1` sees it) and
    /// the load's step per inner iteration.
    fn pair(&self, f: &Function, g: &Guard, x: &Pair) -> Option<(Moving, Moving, i64)> {
        let s = linear(f, x.store, 8);
        let (first, step) = if x.in_loop {
            (self.p.stream(f, x.load, 16)?.0, g.steps[&x.load])
        } else {
            (linear(f, x.load, 8), 0)
        };
        let a = self.p.shift.apply(first);
        let step = i64::from(step as i32);
        let (ds, da) = (self.drift(f, &s)?, self.drift(f, &a)?);
        (step.abs() <= STEP_MAX).then_some((
            Moving { form: s, drift: ds },
            Moving { form: a, drift: da },
            step,
        ))
    }
}

// TRLC-LINKS: REQ-TC-421
/// `v` as a `u32` (pointer and `i32` bits kept).
fn word(g: &mut Gen, v: Value) -> Value {
    if g.f.ty(v) == Type::U32 {
        return v;
    }
    g.op((Type::U32, Opcode::Bitcast, Imm::None), vec![v])
}

// TRLC-LINKS: REQ-TC-421
fn konst(g: &mut Gen, n: i64) -> Value {
    g.op(
        (Type::U32, Opcode::Const, Imm::Int(n as u32 as i64)),
        vec![],
    )
}

// TRLC-LINKS: REQ-TC-421
fn and(g: &mut Gen, a: Value, b: Value) -> Value {
    g.op((Type::I1, Opcode::And, Imm::None), vec![a, b])
}

// TRLC-LINKS: REQ-TC-421
/// `hi - lo - 1` as a `u32`.
fn minus_one(g: &mut Gen, (hi, lo): (Value, Value)) -> Value {
    let (h, l) = (word(g, hi), word(g, lo));
    let n = g.op((Type::U32, Opcode::Sub, Imm::None), vec![h, l]);
    let one = konst(g, 1);
    g.op((Type::U32, Opcode::Sub, Imm::None), vec![n, one])
}

// TRLC-LINKS: REQ-TC-602
fn is_const_zero(f: &Function, v: Value) -> bool {
    let Some((b, i)) = def_of(f, v) else {
        return false;
    };
    let inst = &f.blocks[b].insts[i];
    inst.op == Opcode::Const && inst.imm == Imm::Int(0)
}

/// Mutable context shared across `pair_test`, `materialise`, and `hull`.
struct PairCtx<'a> {
    entry: &'a BTreeMap<Value, Value>,
    cache: &'a mut BTreeMap<Lin, Value>,
    safe_lo: &'a mut Option<Value>,
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
fn add_const_offset(g: &mut Gen, acc: Option<Value>, c: u32) -> Value {
    match (acc, c) {
        (None, c) => konst(g, i64::from(c)),
        (Some(a), 0) => a,
        (Some(a), c) if c >= 0x8000_0000 => {
            let k = konst(g, i64::from(c.wrapping_neg()));
            g.op((Type::U32, Opcode::Sub, Imm::None), vec![a, k])
        }
        (Some(a), c) => {
            let k = konst(g, i64::from(c));
            g.op((Type::U32, Opcode::Add, Imm::None), vec![a, k])
        }
    }
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
/// The form `l` at the outer loop's entry, as a `u32`, cached across pairs. Places any
/// constant term last so `x + 1` / `x - 1` lower to single-cycle `Inc`/`Dec`.
fn materialise(g: &mut Gen, l: &Lin, ctx: &mut PairCtx<'_>) -> Value {
    if let Some(&v) = ctx.cache.get(l) {
        return v;
    }
    let mut acc: Option<Value> = None;
    for (x, m) in &l.0 {
        let v = word(g, *ctx.entry.get(x).unwrap_or(x));
        let t = if *m == 1 {
            v
        } else {
            let k = konst(g, i64::from(*m));
            g.op((Type::U32, Opcode::Mul, Imm::None), vec![v, k])
        };
        acc = Some(match acc {
            None => t,
            Some(a) => g.op((Type::U32, Opcode::Add, Imm::None), vec![a, t]),
        });
    }
    let res = add_const_offset(g, acc, l.1);
    ctx.cache.insert(l.clone(), res);
    res
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
/// `base + c n` (`c` a constant, `n` a `u32`); `base` when `c` is 0, `add`/`sub` when `|c| == 1`.
fn plus_times(g: &mut Gen, base: Value, (c, n): (i64, Value)) -> Value {
    match c {
        0 => base,
        1 => g.op((Type::U32, Opcode::Add, Imm::None), vec![base, n]),
        -1 => g.op((Type::U32, Opcode::Sub, Imm::None), vec![base, n]),
        _ => {
            let k = konst(g, c);
            let t = g.op((Type::U32, Opcode::Mul, Imm::None), vec![n, k]);
            g.op((Type::U32, Opcode::Add, Imm::None), vec![base, t])
        }
    }
}

/// The hull `[lo, hi]` of a moving word and its total non-wrapping length `hi - lo`,
/// computed directly from the extents without subtracting `hi - lo`.
struct Hull {
    lo: Value,
    hi: Value,
    len: Option<Value>,
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
/// Adds `|c| * n` onto an optional length accumulator `len`.
fn add_extent(g: &mut Gen, len: Option<Value>, (c, n): (i64, Value)) -> Option<Value> {
    let mag = c.abs();
    if mag == 0 {
        return len;
    }
    let term = if mag == 1 {
        n
    } else {
        let k = konst(g, mag);
        g.op((Type::U32, Opcode::Mul, Imm::None), vec![n, k])
    };
    Some(match len {
        None => term,
        Some(prev) => g.op((Type::U32, Opcode::Add, Imm::None), vec![prev, term]),
    })
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
fn extend_hi(g: &mut Gen, x: Value, ext: &[(i64, Value, i64)]) -> Value {
    ext.iter()
        .fold(x, |h, &(s, n, _)| plus_times(g, h, (s.max(0), n)))
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
fn record_safe_lo(g: &mut Gen, safe_lo: &mut Option<Value>, lo: Value) {
    *safe_lo = Some(match *safe_lo {
        None => lo,
        Some(prev) => g.op((Type::U32, Opcode::Or, Imm::None), vec![prev, lo]),
    });
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
fn hull_wrap(
    g: &mut Gen,
    (lo, hi): (Value, Value),
    (extends, use_safe, safe_lo): (bool, bool, &mut Option<Value>),
) -> Option<Value> {
    match (extends, use_safe) {
        (false, _) => None,
        (true, true) => {
            record_safe_lo(g, safe_lo, lo);
            None
        }
        (true, false) => Some(g.cmp(Cond::Le, lo, hi)),
    }
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
/// The hull of `x` extended by each `(step, extent, max_extent)`. When `need_hi` is false
/// and the total static extent fits within `SAFE_EXT_MAX`, omits `hi` and folds `lo` into
/// `safe_lo` for a single shared `< SAFE_LO_MAX` no-wrap check.
fn hull(
    g: &mut Gen,
    (x, need_hi): (Value, bool),
    (ext, safe_lo): (&[(i64, Value, i64)], &mut Option<Value>),
) -> (Hull, Option<Value>) {
    let (mut lo, mut len, mut max_ext, mut extends) = (x, None, 0i64, false);
    for &(s, n, bound) in ext.iter().filter(|e| e.0 != 0) {
        extends = true;
        lo = plus_times(g, lo, (s.min(0), n));
        len = add_extent(g, len, (s, n));
        max_ext = max_ext.saturating_add(s.abs().saturating_mul(bound));
    }
    let use_safe = extends && max_ext <= SAFE_EXT_MAX;
    let hi = if need_hi || !use_safe {
        extend_hi(g, x, ext)
    } else {
        x
    };
    let wrap = hull_wrap(g, (lo, hi), (extends, use_safe, safe_lo));
    (Hull { lo, hi, len }, wrap)
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
fn build_load_ext(
    g: &mut Gen,
    (da, step, k1): (i64, i64, Value),
    (extra, inner): (Option<(i64, i64)>, InnerRange),
) -> Vec<(i64, Value, i64)> {
    let mut ext = vec![(da, k1, SPAN_MAX)];
    if let Some((dr, c)) = extra {
        ext.push((dr, konst(g, c), c));
    }
    if let Some((t1, _)) = inner {
        ext.push((step, t1, SPAN_MAX));
    }
    ext
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
/// Folds `(k - 2) + (b - 1)` -> `b + (k - 3)` (`Inc` for k=4) when `da == 0` and `i0 == 0`.
fn folded_zero_len(
    g: &mut Gen,
    (da, step): (i64, i64),
    (extra, inner): (Option<(i64, i64)>, InnerRange),
) -> Option<Value> {
    let (0, Some((dr, c)), Some((_, Some(b)))) = (da, extra, inner) else {
        return None;
    };
    if dr.abs() != 1 || step.abs() != 1 || c < 1 {
        return None;
    }
    let bw = word(g, b);
    Some(if c == 1 {
        bw
    } else {
        let k_adj = konst(g, c - 1);
        g.op((Type::U32, Opcode::Add, Imm::None), vec![bw, k_adj])
    })
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-602
fn hulls_disjoint(g: &mut Gen, sh: &Hull, ah: &Hull) -> Value {
    let sum = match (sh.len, ah.len) {
        (None, None) => return g.cmp(Cond::Ne, sh.lo, ah.lo),
        (Some(sl), None) => sl,
        (None, Some(al)) => al,
        (Some(sl), Some(al)) => g.op((Type::U32, Opcode::Add, Imm::None), vec![sl, al]),
    };
    let d = g.op((Type::U32, Opcode::Sub, Imm::None), vec![sh.hi, ah.lo]);
    g.cmp(Cond::Gt, d, sum)
}

type PairArgs<'a> = (
    &'a Moving,
    &'a Moving,
    i64,
    Option<(Value, Option<Value>)>,
    Value,
    usize,
);

// TRLC-LINKS: REQ-TC-421, REQ-TC-561, REQ-TC-602
/// One pair's condition for a `k`-way jam: the store hull misses the load hull, neither
/// wraps. Uses the single unsigned range check `(sh.hi - ah.lo) > s_len + a_len`.
fn pair_test(g: &mut Gen, ctx: &mut PairCtx<'_>, args: PairArgs<'_>) -> Value {
    let (s, a, step, inner, k1, k) = args;
    let equal = s.drift == a.drift;
    let (ds, da) = if equal { (0, 0) } else { (s.drift, a.drift) };
    let sx = materialise(g, &s.form, ctx);
    let ax = materialise(g, &a.form, ctx);
    let (sh, sw) = hull(g, (sx, true), (&[(ds, k1, SPAN_MAX)], ctx.safe_lo));
    let extra = (equal && k > 2 && a.drift != 0).then_some((a.drift, (k - 2) as i64));
    let ext = build_load_ext(g, (da, step, k1), (extra, inner));
    let (mut ah, aw) = hull(g, (ax, false), (&ext, ctx.safe_lo));
    if let Some(len) = folded_zero_len(g, (da, step), (extra, inner)) {
        ah.len = Some(len);
    }
    let c = hulls_disjoint(g, &sh, &ah);
    [sw, aw]
        .into_iter()
        .flatten()
        .fold(c, |acc, w| and(g, w, acc))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::Val;

    /// Store address, load address, outer bound, inner bound; the test's answer is returned.
    const SRC: &str = "func @f(u32, u32, i32, i32) -> i32 {
bb0(%0: u32, %1: u32, %2: i32, %3: i32):
  %4: i32 = const 0
  %5: i32 = const 1
  br bb1()
bb1():
  ret %5
}
";

    /// A pair whose store moves by `store` words per outer iteration and whose load moves by
    /// `load`, and in the inner loop by `step` per inner iteration, in a `k`-way jam.
    #[derive(Clone, Copy, Debug)]
    struct Case {
        store: i64,
        load: i64,
        step: Option<i64>,
        k: usize,
    }

    /// The function that answers the hoisted test of `c` for its arguments.
    fn asked(c: Case) -> Module {
        let mut m = crate::text::parse_module(SRC).unwrap();
        let f = &mut m.funcs[0];
        let word = |v: u32, drift: i64| Moving {
            form: (BTreeMap::from([(Value(v), 1)]), 0),
            drift,
        };
        let pair = vec![(word(0, c.store), word(1, c.load), c.step.unwrap_or(0))];
        let q = Question {
            entry: &BTreeMap::new(),
            outer: (Value(4), Value(2)),
            inner: c.step.map(|_| (Value(4), Value(3))),
            pairs: match c.step {
                Some(_) => (Vec::new(), pair),
                None => (pair, Vec::new()),
            },
            k: c.k,
        };
        let (join, ok) = emit_test(f, 0, &q);
        let mut g = Gen { f, out: Vec::new() };
        let r = g.op((Type::I32, Opcode::Conv, Imm::None), vec![ok]);
        let insts = g.out;
        f.blocks[join].insts = insts;
        f.blocks[join].term = Term::Ret(Some(r));
        crate::verify_module(&m).unwrap();
        m
    }

    fn passes(m: &Module, args: [u32; 4]) -> bool {
        let r = crate::Interp::new(m).call("f", &args.map(Val::W));
        r.unwrap() == Some(Val::W(1))
    }

    fn answer((load, in_loop): (i64, bool), args: [u32; 4]) -> bool {
        let c = Case {
            store: 1,
            load,
            step: in_loop.then_some(1),
            k: 2,
        };
        passes(&asked(c), args)
    }

    /// Whether the range of the words that `c` stores misses the range of those it loads, from
    /// a list of all of them. The first load is that of outer iteration 1, `at` words after the
    /// store of iteration 0; there are `n` outer and `m` inner iterations.
    ///
    /// A store and a load that move alike keep their distance, so one pass stands for all: the
    /// store of its first iteration and the loads of the `k - 1` iterations it runs with it.
    fn ranges_apart(c: Case, at: i64, (n, m): (i64, i64)) -> bool {
        let (outer, later) = if c.store == c.load {
            (1, c.k as i64 - 1)
        } else {
            (n, 1)
        };
        let inner = if c.step.is_some() { m } else { 1 };
        let stores: Vec<i64> = (0..outer).map(|o| c.store * o).collect();
        let loads: Vec<i64> = (0..outer)
            .flat_map(|o| (0..later).map(move |j| at + c.load * (o + j)))
            .flat_map(|w| (0..inner).map(move |t| w + c.step.unwrap_or(0) * t))
            .collect();
        let ends = |v: &[i64]| (*v.iter().min().unwrap(), *v.iter().max().unwrap());
        let ((s0, s1), (l0, l1)) = (ends(&stores), ends(&loads));
        s1 < l0 || l1 < s0
    }

    /// Every pair of drifts from -2 to 2 without an inner loop and with inner steps from -2 to
    /// 2, jammed two- and four-way.
    fn cases() -> impl Iterator<Item = Case> {
        let steps = std::iter::once(None).chain((-2..=2).map(Some));
        let ways = steps.flat_map(|step| [2, 4].map(|k| (step, k)));
        ways.flat_map(|(step, k)| {
            (0..25).map(move |d| Case {
                store: d % 5 - 2,
                load: d / 5 - 2,
                step,
                k,
            })
        })
    }

    // TRLC-LINKS: REQ-TC-421, REQ-TC-602, REQ-TC-1601
    #[test]
    fn the_test_passes_exactly_when_the_ranges_are_apart() {
        const FIRST: i64 = 0x1000;
        let trips = [(1, 1), (4, 1), (4, 3), (5, 4)];
        let places = || {
            trips
                .iter()
                .flat_map(|&t| (-24..=24).map(move |at| (t, at)))
        };
        assert_eq!(cases().count(), 300);
        for c in cases() {
            let f = asked(c);
            for ((n, m), at) in places() {
                let args = [FIRST, FIRST + at, n, m].map(|x| x as u32);
                let want = ranges_apart(c, at, (n, m));
                assert_eq!(passes(&f, args), want, "{c:?} {at} {n} {m}");
            }
        }
    }

    // TRLC-LINKS: REQ-TC-421
    #[test]
    fn trip_counts_beyond_the_hull_arithmetic_do_not_pass() {
        let most = SPAN_MAX as u32;
        for (n, m, ok) in [
            (1, 1, true),
            (most, most, true),
            (most + 1, 1, false),
            (1, most + 1, false),
            (0, 1, false),
            (1, 0, false),
            (1, u32::MAX, false),
        ] {
            assert_eq!(answer((1, true), [0x1000, 0x80_0000, n, m]), ok, "{n} {m}");
        }
    }

    // TRLC-LINKS: REQ-TC-602
    #[test]
    fn hulls_that_wrap_around_the_address_space_do_not_pass() {
        let limit = SAFE_LO_MAX as u32;
        for case in [(2, false), (1, true), (2, true)] {
            assert!(answer(case, [0x1000, limit - 1, 8, 9]), "{case:?}");
            assert!(!answer(case, [0x1000, limit, 8, 9]), "{case:?}");
            assert!(!answer(case, [0x1000, u32::MAX - 3, 8, 9]), "{case:?}");
        }
        assert!(!answer((2, false), [u32::MAX - 3, 0x1000, 8, 9]));
    }
}
