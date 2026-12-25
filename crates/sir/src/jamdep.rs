// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Memory dependences of unroll-and-jam ([`crate::jam`]), and the run-time alias test for the
//! ones the compiler cannot decide.
//!
//! The jammed pass runs `Pre(o)`, `Pre(o + 1)`, the fused inner loop (per inner iteration
//! `m`: `IB(o, m)` then `IB(o + 1, m)`), `Post(o)`, `Post(o + 1)`. Against the original order
//! iteration `o + 1`'s Pre and inner-loop accesses move before iteration `o`'s later
//! inner-loop accesses and its Post, so each such pair with a store must touch different
//! words:
//!
//! - `Pre(o + 1)` loads against `IB(o)` and `Post(o)` stores;
//! - `IB(o + 1, m)` against `IB(o, m')`, `m' > m`, one of them a store;
//! - `IB(o + 1)` against `Post(o)`, one of them a store.
//!
//! Proved statically when the addresses point into different globals, or when both are affine
//! in the same leaves (`first + step * m`, iteration `o + 1`'s header parameters substituted
//! by iteration `o`'s next values) and no inner iteration in range can bridge the constant
//! difference. A `Post(o)` store against a `Pre(o + 1)` load or an `IB(o + 1)` load stream
//! may instead be tested at run time, in the jammed pass before its inner loop: the stored
//! word differs from the loaded word, or lies outside the stream's span
//! `[first, first + step * (T - 1)]` (`T` inner iterations, the same for both lanes); if
//! the test fails the pass runs iteration `o` alone, as the original code.
//! The two iterations then run in PEx and PEy (PGR table 6-4: a SIMD access moves the
//! word at its address and the next).

use crate::interchange::Gen;
use crate::ir::*;
use crate::opt::{def_of, linear};
use std::collections::BTreeMap;

/// A linear form: leaf coefficients and constant, wrapping.
pub(crate) type Lin = (BTreeMap<Value, u32>, u32);
pub(crate) type Map = BTreeMap<Value, Value>;

// TRLC-LINKS: REQ-TC-241
fn lin_add(a: &Lin, b: &Lin, m: u32) -> Lin {
    let mut t = a.0.clone();
    for (l, n) in &b.0 {
        let e = t.entry(*l).or_insert(0);
        *e = e.wrapping_add(n.wrapping_mul(m));
    }
    t.retain(|_, n| *n != 0);
    (t, a.1.wrapping_add(b.1.wrapping_mul(m)))
}

// TRLC-LINKS: REQ-TC-241
/// `l` with each leaf replaced by the form `leaf` gives for it.
fn subst(l: Lin, leaf: impl Fn(Value) -> Lin) -> Lin {
    let mut out: Lin = (BTreeMap::new(), l.1);
    for (x, m) in l.0 {
        out = lin_add(&out, &leaf(x), m);
    }
    out
}

// TRLC-LINKS: REQ-TC-241
fn single(v: Value) -> Lin {
    (BTreeMap::from([(v, 1u32)]), 0)
}

// TRLC-LINKS: REQ-TC-241
/// Each `addr @sym+off` value as the form `first + off`, `first` the first `addr` of `sym`.
fn addr_forms(f: &Function) -> BTreeMap<Value, Lin> {
    let mut first: BTreeMap<&str, Value> = BTreeMap::new();
    let mut out = BTreeMap::new();
    for i in f.blocks.iter().flat_map(|b| b.insts.iter()) {
        if let (Some(r), Opcode::Addr, Imm::Sym(s, off)) = (i.result, i.op, &i.imm) {
            let base = *first.entry(s.as_str()).or_insert(r);
            out.insert(r, (BTreeMap::from([(base, 1u32)]), *off as u32));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-243
/// [`linear`] with every `addr @sym+off` leaf replaced by the first `addr` of that global in
/// the function, its offset moved into the constant: two `addr` instructions of one global
/// then give comparable forms (`merge_pointer_ivs` merges the streams they start).
pub(crate) fn linear_addr(f: &Function, v: Value) -> Lin {
    let forms = addr_forms(f);
    subst(linear(f, v, 8), |x| {
        forms.get(&x).cloned().unwrap_or_else(|| single(x))
    })
}

/// Iteration `o + 1`'s header parameters as linear forms over iteration `o`'s values.
pub(crate) struct Shift(pub(crate) BTreeMap<Value, Lin>);

impl Shift {
    // TRLC-LINKS: REQ-TC-240
    pub(crate) fn new(f: &Function, hparams: &[Value], next: &[Value]) -> Shift {
        Shift(
            hparams
                .iter()
                .zip(next)
                .map(|(p, v)| (*p, linear(f, *v, 8)))
                .collect(),
        )
    }

    // TRLC-LINKS: REQ-TC-240
    /// The form `l` (over iteration `o`'s header parameters) for iteration `o + 1`.
    pub(crate) fn apply(&self, l: Lin) -> Lin {
        subst(l, |x| self.0.get(&x).cloned().unwrap_or_else(|| single(x)))
    }
}

// TRLC-LINKS: REQ-TC-241
/// Whether one of `blocks` defines `v` (a parameter or an instruction result).
fn defines(f: &Function, blocks: &[usize], v: Value) -> bool {
    blocks.iter().any(|b| {
        let blk = &f.blocks[*b];
        blk.params.contains(&v) || blk.insts.iter().any(|i| i.result == Some(v))
    })
}

// TRLC-LINKS: REQ-TC-241
/// Coefficients of the arguments of a linear integer operation (and its constant), for the
/// operations whose coefficients do not depend on constant operands.
fn fixed_coeffs(f: &Function, i: &Inst) -> Option<(Vec<(usize, u32)>, u32)> {
    let word_conv = i.op == Opcode::Conv && word_int(f.ty(i.args[0])) && i.ty.is_some_and(word_int);
    Some(match i.op {
        Opcode::PtrAdd | Opcode::Add => (vec![(0, 1), (1, 1)], 0),
        Opcode::Sub => (vec![(0, 1), (1, u32::MAX)], 0),
        Opcode::Neg => (vec![(0, u32::MAX)], 0),
        Opcode::Conv if word_conv => (vec![(0, 1)], 0),
        _ => return None,
    })
}

// TRLC-LINKS: REQ-TC-241
/// Coefficients of a multiplication or shift by a constant, or of a constant.
fn const_coeffs(f: &Function, i: &Inst) -> Option<(Vec<(usize, u32)>, u32)> {
    let konst = |n: usize| crate::opt::const_of(f, i.args[n]).map(|c| c as u32);
    match (i.op, &i.imm) {
        (Opcode::Const, Imm::Int(n)) => Some((vec![], *n as u32)),
        (Opcode::Mul, _) => Some((vec![(0, konst(1)?)], 0)),
        (Opcode::Shl, _) => konst(1)
            .filter(|c| *c < 32)
            .map(|c| (vec![(0, 1u32 << c)], 0)),
        _ => None,
    }
}

/// The nest as the analysis sees it.
pub(crate) struct Parts<'a> {
    /// The outer header.
    pub h: usize,
    pub pre: &'a [usize],
    /// The inner header, then the inner body.
    pub in_loop: &'a [usize],
    pub post: &'a [usize],
    pub iparams: &'a [Value],
    pub init: &'a [Value],
    pub latch: &'a [Value],
    pub shift: &'a Shift,
    /// The inner condition (true: run the body).
    pub cont: Option<Value>,
    /// The outer condition (true: run another iteration), when the header's then-edge
    /// stays in the loop.
    pub outer: Option<Value>,
}

impl Parts<'_> {
    // TRLC-LINKS: REQ-TC-241
    pub(crate) fn in_nest(&self, f: &Function, v: Value) -> bool {
        [&[self.h][..], self.pre, self.in_loop, self.post]
            .iter()
            .any(|b| defines(f, b, v))
    }

    // TRLC-LINKS: REQ-TC-241
    /// Whether `leaf` stands for the same value in both lanes once header parameters are
    /// shifted: defined outside the nest, a header parameter, or a Pre load of a word that
    /// does not depend on the iteration (the dependence test then keeps it unchanged).
    fn lane_invariant(&self, f: &Function, leaf: Value, depth: u32) -> bool {
        if self.shift.0.contains_key(&leaf) || !self.in_nest(f, leaf) {
            return true;
        }
        let Some((b, k)) = def_of(f, leaf).filter(|(b, _)| self.pre.contains(b)) else {
            return false;
        };
        let i = &f.blocks[b].insts[k];
        if i.op != Opcode::Load || i.flags.vol || depth == 0 {
            return false;
        }
        let l = linear(f, i.args[0], 8);
        let keys: Vec<Value> = l.0.keys().copied().collect();
        self.shift.apply(l.clone()) == l
            && keys.iter().all(|x| self.lane_invariant(f, *x, depth - 1))
    }

    // TRLC-LINKS: REQ-TC-241
    /// Per-iteration step of inner parameter `k` (its latch value minus itself, constant).
    fn step(&self, f: &Function, k: usize) -> Option<u32> {
        let (t, c) = linear(f, self.latch[k], 8);
        (t.len() == 1 && t.get(&self.iparams[k]) == Some(&1)).then_some(c)
    }

    // TRLC-LINKS: REQ-TC-241
    /// The inner trip count: `(counter index, bound)` for `cmp.lt k, bound` with `k` stepping
    /// by one and `bound` defined outside the inner loop.
    fn trip(&self, f: &Function) -> Option<(usize, Value)> {
        let (b, i) = def_of(f, self.cont?)?;
        let c = &f.blocks[b].insts[i];
        if c.op != Opcode::Cmp || c.imm != Imm::Cond(Cond::Lt) {
            return None;
        }
        let k = self.iparams.iter().position(|p| *p == c.args[0])?;
        let outside = !defines(f, self.in_loop, c.args[1]);
        (self.step(f, k) == Some(1) && outside && f.ty(c.args[0]).is_int())
            .then_some((k, c.args[1]))
    }

    // TRLC-LINKS: REQ-TC-241
    /// The constant trip count, if the counter starts and ends at constants: their distance as
    /// the counter's type orders them, so 20 from `0x7ffffff6` to `0x8000000a` unsigned.
    fn const_trip(&self, f: &Function) -> Option<i64> {
        let (k, bound) = self.trip(f)?;
        let (s, b) = (linear(f, self.init[k], 8), linear(f, bound, 8));
        let value = |bits: u32| match f.ty(bound) {
            Type::U32 => i64::from(bits),
            _ => i64::from(bits as i32),
        };
        (s.0.is_empty() && b.0.is_empty()).then(|| value(b.1) - value(s.1))
    }

    // TRLC-LINKS: REQ-TC-241
    /// `v` (an inner-loop address) at the first inner iteration of iteration `o`, and its
    /// step per inner iteration; `None` if not affine in the inner parameters.
    pub(crate) fn stream(&self, f: &Function, v: Value, depth: u32) -> Option<(Lin, u32)> {
        if let Some(k) = self.iparams.iter().position(|p| *p == v) {
            return Some((linear(f, self.init[k], 8), self.step(f, k)?));
        }
        if !defines(f, self.in_loop, v) {
            return Some((linear(f, v, 8), 0));
        }
        let (b, k) = def_of(f, v)?;
        let i = &f.blocks[b].insts[k];
        if depth == 0 || i.flags.sat {
            return None;
        }
        let (args, c) = fixed_coeffs(f, i).or_else(|| const_coeffs(f, i))?;
        let mut out: (Lin, u32) = ((BTreeMap::new(), c), 0);
        for (n, m) in args {
            let x = self.stream(f, i.args[n], depth - 1)?;
            out = (
                lin_add(&out.0, &x.0, m),
                out.1.wrapping_add(x.1.wrapping_mul(m)),
            );
        }
        Some(out)
    }
}

// TRLC-LINKS: REQ-TC-241
/// One-word integer or pointer values (conversions between them keep the bits).
fn word_int(t: Type) -> bool {
    matches!(t, Type::I32 | Type::U32 | Type::Ptr(_))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Region {
    Pre,
    Loop,
    Post,
}

#[derive(Clone, Copy, Debug)]
struct Acc {
    addr: Value,
    store: bool,
    region: Region,
}

// TRLC-LINKS: REQ-TC-241
fn acc_of(i: &Inst, region: Region) -> Option<Acc> {
    let store = match i.op {
        Opcode::Load => false,
        Opcode::Store => true,
        _ => return None,
    };
    Some(Acc {
        addr: i.args[0],
        store,
        region,
    })
}

// TRLC-LINKS: REQ-TC-241
fn accesses(f: &Function, p: &Parts) -> Vec<Acc> {
    let regions = [
        (p.pre, Region::Pre),
        (p.in_loop, Region::Loop),
        (p.post, Region::Post),
    ];
    let mut out = Vec::new();
    for (blocks, r) in regions {
        let insts = blocks.iter().flat_map(|b| f.blocks[*b].insts.iter());
        out.extend(insts.filter_map(|i| acc_of(i, r)));
    }
    out
}

/// The question whether `diff == step * j` for an integer `j` with `lo <= j < t` (`t`
/// unknown: unbounded).
struct Meet {
    diff: i64,
    step: i64,
    lo: i64,
    t: Option<i64>,
}

impl Meet {
    // TRLC-LINKS: REQ-TC-241
    fn possible(&self) -> bool {
        let below = |j: i64| self.t.is_none_or(|t| j < t);
        if self.step == 0 {
            return self.diff == 0 && below(self.lo);
        }
        let j = self.diff / self.step;
        self.diff % self.step == 0 && j >= self.lo && below(j)
    }
}

// TRLC-LINKS: REQ-TC-241
/// The meeting question of a moved access in `ra` and a passed one in `rb` whose addresses
/// differ by `diff` at their first iterations and step by `sa` and `sb`; `None` if they may
/// always meet.
fn meet(
    (ra, rb): (Region, Region),
    (diff, sa, sb): (i64, i64, i64),
    t: Option<i64>,
) -> Option<Meet> {
    let (step, lo) = match (ra, rb) {
        (Region::Loop, Region::Loop) if sa == sb => (sa, 1),
        (Region::Loop, Region::Loop) => return None,
        (Region::Loop, _) => (-sa, 0),
        (_, Region::Loop) => (sb, 0),
        // Pre against Post: one word each, whatever the inner loop does.
        _ => {
            return Some(Meet {
                diff,
                step: 0,
                lo: 0,
                t: None,
            })
        }
    };
    Some(Meet { diff, step, lo, t })
}

/// A pair the run-time test decides: a `Post(o)` store and a `Pre(o + 1)` or inner-loop
/// load of iteration `o + 1`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Pair {
    pub(crate) store: Value,
    pub(crate) load: Value,
    pub(crate) in_loop: bool,
}

/// The run-time alias test of a jammed nest.
pub(crate) struct Guard {
    pub(crate) pairs: Vec<Pair>,
    /// Pure Post instructions computing the store addresses.
    store_code: Vec<(usize, usize)>,
    /// Pure inner-loop instructions computing the inner load addresses.
    loop_code: Vec<(usize, usize)>,
    /// Counter index and bound of the inner loop, when a pair has an inner-loop load.
    pub(crate) trip: Option<(usize, Value)>,
    /// Step of each inner-loop load address.
    pub(crate) steps: BTreeMap<Value, u32>,
}

/// The analysis' view of one moved pair.
struct Dep<'a> {
    f: &'a Function,
    p: &'a Parts<'a>,
    t: Option<i64>,
}

impl Dep<'_> {
    // TRLC-LINKS: REQ-TC-241, REQ-TC-561
    /// The address of `a` as (first, step), shifted by `dist` outer iterations.
    fn form(&self, a: &Acc, dist: usize) -> Option<(Lin, u32)> {
        let (mut first, step) = match a.region {
            Region::Loop => self.p.stream(self.f, a.addr, 16)?,
            _ => (linear(self.f, a.addr, 8), 0),
        };
        if dist == 0 {
            return Some((first, step));
        }
        let ok = first.0.keys().all(|x| self.p.lane_invariant(self.f, *x, 4));
        if !ok {
            return None;
        }
        for _ in 0..dist {
            first = self.p.shift.apply(first);
        }
        Some((first, step))
    }

    // TRLC-LINKS: REQ-TC-241, REQ-TC-561
    /// Moved access `a` (iteration `o + dist`) and passed access `b` (iteration `o`)
    /// provably touch different words for every `dist` in `1..k`.
    fn apart(&self, a: &Acc, b: &Acc, k: usize) -> bool {
        if self.other_globals(a, b) {
            return true;
        }
        let Some((fb, sb)) = self.form(b, 0) else {
            return false;
        };
        (1..k).all(|dist| self.apart_dist(a, b, (dist, &fb, sb)))
    }

    // TRLC-LINKS: REQ-TC-241, REQ-TC-561
    /// Moved access `a` (shifted by `dist`) misses `b` (at `fb`, step `sb`).
    fn apart_dist(&self, a: &Acc, b: &Acc, (dist, fb, sb): (usize, &Lin, u32)) -> bool {
        let Some((fa, sa)) = self.form(a, dist) else {
            return false;
        };
        if fa.0 != fb.0 {
            return false;
        }
        let wide = |x: u32| i64::from(x as i32);
        let m = meet(
            (a.region, b.region),
            (wide(fa.1.wrapping_sub(fb.1)), wide(sa), wide(sb)),
            self.t,
        );
        m.is_some_and(|m| !m.possible())
    }

    // TRLC-LINKS: REQ-TC-241
    /// Both addresses point into different globals.
    fn other_globals(&self, a: &Acc, b: &Acc) -> bool {
        let root = |v: Value| crate::jam::root(self.f, v, &mut Default::default());
        matches!((root(a.addr), root(b.addr)), (Some(x), Some(y)) if x != y)
    }
}

// TRLC-LINKS: REQ-TC-241
/// Whether `b` (iteration `o`) is passed by the moved access `a` (iteration `o + 1`) and
/// one of them stores.
fn passes(a: &Acc, b: &Acc) -> bool {
    if a.region == Region::Post || b.region == Region::Pre {
        return false;
    }
    a.store || b.store
}

// TRLC-LINKS: REQ-TC-241
/// A reordered pair the run-time test can decide: a load moved past a `Post` store.
fn testable(a: &Acc, b: &Acc) -> Option<Pair> {
    let ok = !a.store && b.store && b.region == Region::Post;
    if !ok && std::env::var_os("SIR_JAM_DEBUG").is_some() {
        eprintln!("jam: dependence {:?} {:?}", a, b);
    }
    ok.then_some(Pair {
        store: b.addr,
        load: a.addr,
        in_loop: a.region == Region::Loop,
    })
}

// TRLC-LINKS: REQ-TC-240, REQ-TC-241, REQ-TC-561
/// The pairs of accesses a `k`-way jam reorders that are not proved apart; `None` if one
/// of them cannot be tested at run time either.
fn undecided(f: &Function, p: &Parts, k: usize) -> Option<Vec<Pair>> {
    // The inner header runs once more than the body: no accesses there.
    let ih = &f.blocks[p.in_loop[0]].insts;
    if ih.iter().any(|i| acc_of(i, Region::Loop).is_some()) {
        return None;
    }
    let acc = accesses(f, p);
    let d = Dep {
        f,
        p,
        t: p.const_trip(f),
    };
    acc.iter()
        .flat_map(|a| acc.iter().map(move |b| (a, b)))
        .filter(|(a, b)| passes(a, b) && !d.apart(a, b, k))
        .map(|(a, b)| testable(a, b))
        .collect()
}

// TRLC-LINKS: REQ-TC-241
fn pure(i: &Inst) -> bool {
    !(i.op.has_side_effects() || matches!(i.op, Opcode::Load | Opcode::Stack) || i.flags.vol)
}

// TRLC-LINKS: REQ-TC-241
/// Pure instructions of `blocks` computing `roots`, in program order; the leaves must not be
/// defined in `banned` blocks.
fn pure_code(
    f: &Function,
    roots: &[Value],
    (blocks, banned): (&[usize], &[usize]),
) -> Option<Vec<(usize, usize)>> {
    let mut need: Vec<(usize, usize)> = Vec::new();
    let mut work = roots.to_vec();
    let mut seen = std::collections::BTreeSet::new();
    while let Some(v) = work.pop() {
        let def = def_of(f, v).filter(|(b, _)| blocks.contains(b));
        match def {
            _ if !seen.insert(v) => {}
            None if defines(f, banned, v) => return None,
            None => {}
            Some((b, k)) => {
                let i = &f.blocks[b].insts[k];
                pure(i).then_some(())?;
                need.push((b, k));
                work.extend(i.args.iter().copied());
            }
        }
    }
    let pos = |b: usize| blocks.iter().position(|x| *x == b);
    need.sort_by_key(|(b, k)| (pos(*b), *k));
    Some(need)
}

// TRLC-LINKS: REQ-TC-240, REQ-TC-561
/// The run-time test a `k`-way jam needs, `Some(None)` if none; `None` if not legal.
pub(crate) fn plan_k(f: &Function, p: &Parts, k: usize) -> Option<Option<Guard>> {
    let pairs = undecided(f, p, k)?;
    if pairs.is_empty() {
        return Some(None);
    }
    if crate::opt::inject::on("jam_no_alias_test") {
        return Some(None);
    }
    let stores: Vec<Value> = pairs.iter().map(|x| x.store).collect();
    let inner: Vec<usize> = p.in_loop.to_vec();
    let store_code = pure_code(f, &stores, (p.post, &inner))?;
    let loads: Vec<Value> = pairs.iter().filter(|x| x.in_loop).map(|x| x.load).collect();
    let loop_code = pure_code(f, &loads, (p.in_loop, &[]))?;
    let mut steps = BTreeMap::new();
    for l in &loads {
        steps.insert(*l, p.stream(f, *l, 16)?.1);
    }
    let trip = if loads.is_empty() {
        None
    } else {
        Some(p.trip(f)?)
    };
    Some(Some(Guard {
        pairs,
        store_code,
        loop_code,
        trip,
        steps,
    }))
}

// TRLC-LINKS: REQ-TC-241
fn mapped(m: &Map, v: Value) -> Value {
    *m.get(&v).unwrap_or(&v)
}

// TRLC-LINKS: REQ-TC-241
/// Two addresses comparable by `cmp` (bit patterns when the pointer types differ).
fn comparable(g: &mut Gen, a: Value, b: Value) -> (Value, Value) {
    if g.f.ty(a) == g.f.ty(b) {
        return (a, b);
    }
    let x = g.op((Type::U32, Opcode::Bitcast, Imm::None), vec![a]);
    let y = g.op((Type::U32, Opcode::Bitcast, Imm::None), vec![b]);
    (x, y)
}

// TRLC-LINKS: REQ-TC-241
fn and_all(g: &mut Gen, vs: Vec<Value>) -> Option<Value> {
    vs.into_iter()
        .reduce(|a, b| g.op((Type::I1, Opcode::And, Imm::None), vec![a, b]))
}

// TRLC-LINKS: REQ-TC-241
/// `T - 1` (i32) and "no inner iteration" for the lane-0 values.
fn trip_values(g: &mut Gen, (k, bound): (usize, Value), (p, l0): (&Parts, &Map)) -> (Value, Value) {
    let (k0, b) = (mapped(l0, p.init[k]), mapped(l0, bound));
    let t = g.f.ty(k0);
    let none = g.cmp(Cond::Ge, k0, b);
    let n = g.op((t, Opcode::Sub, Imm::None), vec![b, k0]);
    let one = g.op((t, Opcode::Const, Imm::Int(1)), vec![]);
    let n1 = g.op((t, Opcode::Sub, Imm::None), vec![n, one]);
    let t1 = if t == Type::I32 {
        n1
    } else {
        g.op((Type::I32, Opcode::Conv, Imm::None), vec![n1])
    };
    (t1, none)
}

// TRLC-LINKS: REQ-TC-241
/// The span `[lo, hi]` of the inner-loop load at `a0` (first address) with step `s`.
fn span(g: &mut Gen, a0: Value, (s, t1): (u32, Value)) -> (Value, Value) {
    if s == 0 {
        return (a0, a0);
    }
    let sv = g.int(i64::from(s as i32));
    let ext = g.op((Type::I32, Opcode::Mul, Imm::None), vec![t1, sv]);
    let end = g.ptradd(a0, ext);
    if (s as i32) > 0 {
        (a0, end)
    } else {
        (end, a0)
    }
}

// TRLC-LINKS: REQ-TC-240
/// Emits the test into the jammed pass's entry block (after both lanes' Pre): `l0` and `l1`
/// map the original values to lane 0's and lane 1's. Returns the instructions and the
/// condition (true: the jammed pass is exact).
pub(crate) fn emit(
    (f, gd): (&mut Function, &Guard),
    p: &Parts,
    (l0, l1): (&Map, &Map),
) -> (Vec<Inst>, Value) {
    let mut g = Gen { f, out: Vec::new() };
    let mut m0 = l0.clone();
    let code = crate::jam::clone_insts(g.f, &gd.store_code, &mut m0);
    g.out.extend(code);
    let mut m1 = l1.clone();
    for (k, ip) in p.iparams.iter().enumerate() {
        m1.insert(*ip, mapped(l1, p.init[k]));
    }
    let code = crate::jam::clone_insts(g.f, &gd.loop_code, &mut m1);
    g.out.extend(code);
    let tv = gd.trip.map(|t| trip_values(&mut g, t, (p, l0)));
    let (mut pre_ok, mut loop_ok) = (Vec::new(), Vec::new());
    for x in &gd.pairs {
        let s = mapped(&m0, x.store);
        let Some((t1, _)) = tv.filter(|_| x.in_loop) else {
            // A Pre load: one word.
            let (a, b) = comparable(&mut g, s, mapped(&m1, x.load));
            pre_ok.push(g.cmp(Cond::Ne, a, b));
            continue;
        };
        let (lo, hi) = span(&mut g, mapped(&m1, x.load), (gd.steps[&x.load], t1));
        let (a, lo) = comparable(&mut g, s, lo);
        let below = g.cmp(Cond::Lt, a, lo);
        let (a, hi) = comparable(&mut g, s, hi);
        let above = g.cmp(Cond::Gt, a, hi);
        loop_ok.push(g.op((Type::I1, Opcode::Or, Imm::None), vec![below, above]));
    }
    if let (Some(l), Some((_, none))) = (and_all(&mut g, loop_ok), tv) {
        let l = g.op((Type::I1, Opcode::Or, Imm::None), vec![none, l]);
        pre_ok.push(l);
    }
    let ok = and_all(&mut g, pre_ok).expect("a guard tests at least one pair");
    (g.take(), ok)
}
