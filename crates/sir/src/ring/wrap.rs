// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Wrapped positions: ring buffers whose position wraps by itself (ADR-TC-CIRCBUF, the
//! idioms of real code beside A1's masked indices).
//!
//! A loop counter `p` (a header parameter, `i32` or `u32`) whose back-edge value is one of
//!
//! ```text
//! mask:     (p + s) & m                      m loop-invariant (constant or run time)
//! up:       q >= n ? 0 : q,  q == n ? 0 : q  q = p + 1   (and the negated compares)
//! up-sub:   q >= n ? q - n : q               q = p + s, 0 < s
//! down:     p == 0 ? n - 1 : p - 1
//! ```
//!
//! with accesses `ptradd base, p` (or of `conv p`, or at the next position) is a ring of
//! length `L` (`m + 1` or `n`) over `base` when the position starts in `[0, L)`: it then
//! stays there and each step is one `circ.add` (PGR 6-22). That start is a run-time fact,
//! so the loop is versioned: an entry test (`0 <= p0 < L`, `L < 2^30`, `|s| < L`, for a
//! run-time mask also `m & (m + 1) == 0`) selects a copy whose accesses go through `circ`
//! values; the original stays as the fallback. The position itself is still computed (it
//! is usually stored after the loop), but the accesses lose their address arithmetic and
//! the ring can live in a DAG index register (crate::circ in sharc-cc). An access at the
//! next position is a tap at offset `s`.
//!
//! Exact under the test by the argument above; sir-tv validates the pass. Pointer wraps
//! (`if (++p >= end) p = base`) and `% n` positions are not recognised: no kernel or
//! firmware block uses them per sample (the survey in ADR-TC-CIRCBUF).

use super::{br_args, defined_in, konst, loops, mk, plain_entry, Lp, New};
use crate::ir::*;
use crate::opt::{const_of, def_of};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// Largest ring length the entry test admits (keeps `p + s` far from overflow).
const MAX_LEN: i64 = 1 << 30;

/// The ring length: a constant, or a loop-invariant value plus a constant (`m + 1`, `n`).
#[derive(Clone, Copy)]
struct Len {
    v: Option<Value>,
    plus: i64,
}

/// A wrapped position `p` of a loop: its step, its length, and whether the length is a
/// run-time mask plus one (which the entry test must show to be a power of two).
#[derive(Clone, Copy)]
struct Wrapped {
    p: Value,
    s: i64,
    len: Len,
    mask: bool,
}

/// One loop of a function, for the matchers.
struct Cx<'a> {
    f: &'a Function,
    l: &'a Lp,
}

// TRLC-LINKS: REQ-TC-053
fn int(t: Type) -> bool {
    matches!(t, Type::I32 | Type::U32)
}

// TRLC-LINKS: REQ-TC-053
/// `cond` with its operands exchanged.
fn swap(c: Cond) -> Cond {
    match c {
        Cond::Lt => Cond::Gt,
        Cond::Gt => Cond::Lt,
        Cond::Le => Cond::Ge,
        Cond::Ge => Cond::Le,
        x => x,
    }
}

impl Cx<'_> {
    // TRLC-LINKS: REQ-TC-053
    /// The instruction defining `v` inside the loop.
    fn inst_in(&self, v: Value) -> Option<&Inst> {
        let (b, k) = def_of(self.f, v)?;
        (self.l.body.get(b) == Some(&true)).then(|| &self.f.blocks[b].insts[k])
    }

    // TRLC-LINKS: REQ-TC-053
    fn konst(&self, v: Value) -> Option<i64> {
        const_of(self.f, v).map(|c| c as i32 as i64)
    }

    // TRLC-LINKS: REQ-TC-053
    /// `x + c` or `x - c` (constant `c`) defined in the loop: (x, signed c).
    /// The opcode and arity are checked before the operands are read: the value may be any
    /// instruction (a one-operand load or extract under a mask).
    fn plus_const(&self, v: Value) -> Option<(Value, i64)> {
        let i = self
            .inst_in(v)
            .filter(|i| matches!(i.op, Opcode::Add | Opcode::Sub))?;
        let [a, b] = i.args[..] else { return None };
        if i.flags.sat || !int(self.f.ty(v)) {
            return None;
        }
        match (i.op, self.konst(a), self.konst(b)) {
            (Opcode::Add, _, Some(k)) => Some((a, k)),
            (Opcode::Add, Some(k), None) => Some((b, k)),
            (Opcode::Sub, _, Some(k)) => Some((a, -k)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// `n + c` / `n - c` defined before the loop (an invariant `n - 1`): (n, c).
    fn plus_const_outside(&self, v: Value) -> Option<(Value, i64)> {
        let (b, k) = def_of(self.f, v)?;
        let i = &self.f.blocks[b].insts[k];
        let [x, cv] = i.args[..] else { return None };
        let c = self.konst(cv)?;
        let inside = self.l.body.get(b) == Some(&true);
        match (i.op, i.flags.sat || inside) {
            (Opcode::Add, false) => Some((x, c)),
            (Opcode::Sub, false) => Some((x, -c)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// A loop-invariant length `v + plus`: a constant or a value defined outside the loop.
    fn len_of(&self, (v, plus): (Value, i64)) -> Option<Len> {
        if let Some(c) = self.konst(v) {
            return Some(Len {
                v: None,
                plus: c + plus,
            });
        }
        (!defined_in(self.f, self.l, v)).then_some(Len { v: Some(v), plus })
    }

    // TRLC-LINKS: REQ-TC-233
    /// Whether `a` is `q` or another `x + c` of the same `x` and `c` (the compare and the
    /// select of `p + 1u < n ? p + 1u : 0u` each compute their own `p + 1`).
    fn same(&self, a: Value, q: Value) -> bool {
        a == q
            || self
                .plus_const(a)
                .is_some_and(|x| self.plus_const(q) == Some(x))
    }

    // TRLC-LINKS: REQ-TC-053
    /// Whether compare `c` is true exactly when `q` reached `n` from below (`q >= n`, `n <=
    /// q`, or for steps of one `q == n`; `false` for the negations), and `n`.
    fn wrap_test(&self, c: Value, (q, s): (Value, i64)) -> Option<(bool, Value)> {
        let i = self.inst_in(c).filter(|i| i.op == Opcode::Cmp)?;
        let Imm::Cond(cond) = i.imm else { return None };
        let [a, b] = i.args[..] else { return None };
        let (cond, n) = match (self.same(a, q), self.same(b, q)) {
            (true, false) => (cond, b),
            (false, true) => (swap(cond), a),
            _ => return None,
        };
        match (cond, s) {
            (Cond::Ge, _) | (Cond::Eq, 1) => Some((true, n)),
            (Cond::Lt, _) | (Cond::Ne, 1) => Some((false, n)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// `v`, or what it passes on when it is a parameter of a body block other than the
    /// header with one predecessor (`br bb6(%57)` left by if-conversion).
    fn resolve(&self, mut v: Value) -> Value {
        let preds = self.f.preds();
        for _ in 0..8 {
            match self.passed(&preds, v) {
                Some(a) => v = a,
                None => break,
            }
        }
        v
    }

    // TRLC-LINKS: REQ-TC-053
    /// The value the one predecessor of `v`'s block passes for parameter `v`.
    fn passed(&self, preds: &[Vec<Block>], v: Value) -> Option<Value> {
        let (b, k) = (0..self.f.blocks.len()).find_map(|b| {
            let k = self.f.blocks[b].params.iter().position(|x| *x == v)?;
            Some((b, k))
        })?;
        let single = b != self.l.h && self.l.body.get(b) == Some(&true) && preds[b].len() == 1;
        let pb = preds[b].first().filter(|_| single)?.0 as usize;
        let ts = self.f.blocks[pb].term.targets();
        let edges: Vec<_> = ts.iter().filter(|t| t.block.0 as usize == b).collect();
        match edges[..] {
            [t] => t.args.get(k).copied(),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// The back-edge value of header parameter `p` (through [`Cx::resolve`]).
    fn next_of(&self, p: Value) -> Value {
        let ipos = self.f.blocks[self.l.h].params.iter().position(|x| *x == p);
        let next = ipos.and_then(|k| br_args(self.f, self.l.latch).get(k).copied());
        next.map_or(p, |v| self.resolve(v))
    }

    // TRLC-LINKS: REQ-TC-053
    /// The wrapped form of header parameter `p` (module doc), if its back-edge value is one.
    fn wrapped(&self, p: Value) -> Option<Wrapped> {
        if !int(self.f.ty(p)) {
            return None;
        }
        let i = self.inst_in(self.next_of(p))?;
        match i.op {
            Opcode::And => self.mask_wrap(p, i),
            Opcode::Select => self.down_wrap(p, i).or_else(|| self.up_wrap(p, i)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// `(p + s) & m`.
    fn mask_wrap(&self, p: Value, and: &Inst) -> Option<Wrapped> {
        let (x, s) = self.plus_const(and.args[0])?;
        let len = self.len_of((and.args[1], 1))?;
        let mask = len.v.is_some();
        let pow2 = mask || (len.plus > 0 && len.plus & (len.plus - 1) == 0);
        (x == p && s != 0 && pow2).then_some(Wrapped { p, s, len, mask })
    }

    // TRLC-LINKS: REQ-TC-053
    /// `p == 0 ? n - 1 : p - 1` (or `p != 0 ? p - 1 : n - 1`).
    fn down_wrap(&self, p: Value, sel: &Inst) -> Option<Wrapped> {
        let (c, t, e) = (sel.args[0], sel.args[1], sel.args[2]);
        let ci = self.inst_in(c).filter(|i| i.op == Opcode::Cmp)?;
        let on_p = self.against_zero(ci, p);
        let (wrap, keep) = match ci.imm {
            Imm::Cond(Cond::Eq) if on_p => (t, e),
            Imm::Cond(Cond::Ne) if on_p => (e, t),
            _ => return None,
        };
        let (x, s) = self.plus_const(keep)?;
        let len = match self.plus_const_outside(wrap) {
            Some((n, -1)) => self.len_of((n, 0))?,
            _ => self.len_of((wrap, 1))?,
        };
        let mask = false;
        (x == p && s == -1).then_some(Wrapped { p, s, len, mask })
    }

    // TRLC-LINKS: REQ-TC-053
    /// Whether compare `ci` compares `p` with 0 (either way round).
    fn against_zero(&self, ci: &Inst, p: Value) -> bool {
        let zero = |v: Value| self.konst(v) == Some(0);
        match ci.args[..] {
            [a, b] if a == p => zero(b),
            [a, b] if b == p => zero(a),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// `q >= n ? 0 : q` (step one) or `q >= n ? q - n : q` with `q = p + s`, and the
    /// negated compares with the arms exchanged.
    fn up_wrap(&self, p: Value, sel: &Inst) -> Option<Wrapped> {
        let (c, t, e) = (sel.args[0], sel.args[1], sel.args[2]);
        [(e, t, true), (t, e, false)]
            .into_iter()
            .find_map(|(keep, wrap, when)| self.up_arms(p, c, (keep, wrap, when)))
    }

    // TRLC-LINKS: REQ-TC-053
    /// [`Cx::up_wrap`] with `keep` the arm taken when compare `c` is `!when`.
    fn up_arms(
        &self,
        p: Value,
        c: Value,
        (keep, wrap, when): (Value, Value, bool),
    ) -> Option<Wrapped> {
        let (x, s) = self.plus_const(keep).filter(|(x, s)| *x == p && *s > 0)?;
        let (w, n) = self.wrap_test(c, (keep, s))?;
        let sub_n = self.minus(wrap, (keep, n));
        let zero = self.konst(wrap) == Some(0) && s == 1;
        let len = self.len_of((n, 0))?;
        let mask = false;
        (w == when && (sub_n || zero)).then_some(Wrapped { p: x, s, len, mask })
    }

    // TRLC-LINKS: REQ-TC-233
    /// Whether `v` is `q - n` (with `q` as [`Cx::same`] accepts it), not saturating.
    fn minus(&self, v: Value, (q, n): (Value, Value)) -> bool {
        let sub = self
            .inst_in(v)
            .filter(|i| i.op == Opcode::Sub && !i.flags.sat);
        sub.is_some_and(|i| matches!(i.args[..], [a, b] if self.same(a, q) && b == n))
    }

    // TRLC-LINKS: REQ-TC-053
    /// The accesses `ptradd base, x` of the loop with `x` the position `p` or its next value
    /// (or `conv` of either) and a loop-invariant `base`, grouped by base.
    fn accesses(&self, p: Value) -> Accesses {
        let next = self.next_of(p);
        let mut by: BTreeMap<Value, Vec<(Value, bool)>> = BTreeMap::new();
        let body = (0..self.f.blocks.len()).filter(|b| self.l.body.get(*b) == Some(&true));
        for i in body.flat_map(|b| self.f.blocks[b].insts.iter()) {
            if let Some((r, on_next)) = self.access(i, (p, next)) {
                by.entry(i.args[0]).or_default().push((r, on_next));
            }
        }
        by.into_iter().collect()
    }

    // TRLC-LINKS: REQ-TC-053
    /// `i` as an access at `p` (false) or at `next` (true): its result.
    fn access(&self, i: &Inst, (p, next): (Value, Value)) -> Option<(Value, bool)> {
        let ptr = i.op == Opcode::PtrAdd && !defined_in(self.f, self.l, i.args[0]);
        let v = i.args.get(1).copied().filter(|_| ptr)?;
        let x = match self.inst_in(v) {
            Some(c) if c.op == Opcode::Conv && self.f.ty(v) == Type::I32 => c.args[0],
            _ => v,
        };
        let x = self.resolve(x);
        let r = i.result.filter(|_| x == p || x == next)?;
        Some((r, x == next))
    }

    // TRLC-LINKS: REQ-TC-053
    /// Whether the loop is innermost and call-free, what a hardware loop with its ring in
    /// a DAG register needs; elsewhere the copy only costs (an outer loop's ring next to
    /// the inner loop's pointers measured 10-20 % slower).
    fn leaf(&self) -> bool {
        let idom = idoms(self.f);
        let body: Vec<usize> = (0..self.l.body.len()).filter(|b| self.l.body[*b]).collect();
        let call = |i: &Inst| matches!(i.op, Opcode::Call | Opcode::CallInd);
        let calls = body
            .iter()
            .any(|b| self.f.blocks[*b].insts.iter().any(call));
        let back = |b: usize, t: usize| {
            let own = b == self.l.latch && t == self.l.h;
            !own && self.l.body.get(t) == Some(&true)
                && dominates(&idom, Block(t as u32), Block(b as u32))
        };
        let inner = body.iter().any(|b| {
            let ts = self.f.blocks[*b].term.targets();
            ts.iter().any(|t| back(*b, t.block.0 as usize))
        });
        !calls && !inner
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-233
    /// The wrapped positions of the loop that have accesses (none unless [`Cx::leaf`]).
    /// A run-time mask only with `-fcircbuf`: its ring raised the proven bounds of the
    /// firmware's delay lines (ADR-TC-CIRCBUF-IDIOMS), so the default leaves it
    /// (ADR-TC-RING-DEFAULT).
    fn found(&self) -> Found {
        if !self.leaf() {
            return Vec::new();
        }
        let params = &self.f.blocks[self.l.h].params;
        params
            .iter()
            .filter_map(|p| self.wrapped(*p))
            .filter(|w| self.f.attrs.circbuf || !w.mask)
            .map(|w| (w, self.accesses(w.p)))
            .filter(|(_, a)| !a.is_empty())
            .collect()
    }
}

/// Accesses of a ring by base: (base, (result, whether at the next position)).
type Accesses = Vec<(Value, Vec<(Value, bool)>)>;

/// The wrapped positions of a loop with their accesses.
type Found = Vec<(Wrapped, Accesses)>;

/// One condition of the entry test: `cmp.cond a, b` in the position's type.
struct Test(Cond, Value, Value);

/// Instructions placed before a loop, with fresh values of `f`.
struct Emit<'a> {
    f: &'a mut Function,
    out: Vec<Inst>,
}

impl Emit<'_> {
    // TRLC-LINKS: REQ-TC-053
    /// A constant of type `t`.
    fn konst(&mut self, t: Type, c: i64) -> Value {
        let (k, mut ki) = mk(self.f, New(t, Opcode::Const, vec![]));
        ki.imm = Imm::Int(c);
        self.out.push(ki);
        k
    }

    // TRLC-LINKS: REQ-TC-053
    /// `op a, b` of type `t`.
    fn op(&mut self, t: Type, op: Opcode, args: Vec<Value>) -> Value {
        let (r, ri) = mk(self.f, New(t, op, args));
        self.out.push(ri);
        r
    }

    // TRLC-LINKS: REQ-TC-053
    /// `v op c` with a constant `c` of `v`'s type.
    fn with_const(&mut self, op: Opcode, (v, c): (Value, i64)) -> Value {
        let t = self.f.ty(v);
        let k = self.konst(t, c);
        self.op(t, op, vec![v, k])
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-590
    /// `v` as `u32` (a zero-cost `conv` when `v` is `i32`).
    fn as_u32(&mut self, v: Value) -> Value {
        match self.f.ty(v) {
            Type::U32 => v,
            _ => self.op(Type::U32, Opcode::Conv, vec![v]),
        }
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-233, REQ-TC-590
    /// The tests on a run-time length `n` (|s| < n < 2^30 as one unsigned range test
    /// `(u32)(n - (|s| + 1)) < 2^30 - (|s| + 1)`, plus power-of-two for a mask) and `n`
    /// itself; `None` when `|s| + 1 >= 2^30`.
    fn run_time_length(&mut self, w: &Wrapped, v: Value, tests: &mut Vec<Test>) -> Option<Value> {
        let lo = w.s.abs().checked_add(1)?;
        if lo >= MAX_LEN {
            return None;
        }
        let t = self.f.ty(w.p);
        let n = match w.len.plus {
            0 => v,
            plus => self.with_const(Opcode::Add, (v, plus)),
        };
        let nu = self.as_u32(n);
        let off = self.with_const(Opcode::Sub, (nu, lo));
        let span = self.konst(Type::U32, MAX_LEN - lo);
        tests.push(Test(Cond::Lt, off, span));
        if w.mask {
            // m & (m + 1) == 0 with m = n - 1.
            let m = self.with_const(Opcode::Sub, (n, 1));
            let a = self.op(t, Opcode::And, vec![m, n]);
            let z = self.konst(t, 0);
            tests.push(Test(Cond::Eq, a, z));
        }
        Some(n)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-233, REQ-TC-590
    /// The entry test of `w` entering as `p0`, and the ring length (`i32`); `None` when a
    /// constant length already fails it. Once `len` lies in `(0, 2^30)`, `(u32)p0 < (u32)len`
    /// checks `0 <= p0 < len` in one comparison for both signed and unsigned positions.
    fn entry_test(&mut self, w: &Wrapped, p0: Value) -> Option<(Vec<Test>, Value)> {
        let t = self.f.ty(w.p);
        let mut tests = Vec::new();
        let len = match w.len.v {
            None if w.len.plus <= w.s.abs() || w.len.plus >= MAX_LEN => return None,
            None => self.konst(t, w.len.plus),
            Some(v) => self.run_time_length(w, v, &mut tests)?,
        };
        let (pu, lu) = (self.as_u32(p0), self.as_u32(len));
        tests.push(Test(Cond::Lt, pu, lu));
        let len32 = match t {
            Type::I32 => len,
            _ => self.op(Type::I32, Opcode::Conv, vec![len]),
        };
        Some((tests, len32))
    }
}

// TRLC-LINKS: REQ-TC-053
/// Values of `blk` replaced through `map`.
fn subst(blk: &mut BlockData, map: &BTreeMap<Value, Value>) {
    let get = |v: &mut Value| *v = *map.get(v).unwrap_or(v);
    blk.insts
        .iter_mut()
        .for_each(|i| i.args.iter_mut().for_each(get));
    if let Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) = &mut blk.term {
        get(c);
    }
    let targets = blk.term.targets_mut();
    targets
        .into_iter()
        .for_each(|t| t.args.iter_mut().for_each(get));
}

// TRLC-LINKS: REQ-TC-053
/// Every value `blk` uses.
fn uses(blk: &BlockData) -> Vec<Value> {
    let mut out: Vec<Value> = blk.insts.iter().flat_map(|i| i.args.clone()).collect();
    if let Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) = &blk.term {
        out.push(*c);
    }
    out.extend(blk.term.targets().iter().flat_map(|t| t.args.clone()));
    out
}

// TRLC-LINKS: REQ-TC-053
/// A block of no parameters and instructions ending in `term`; its index.
fn push_block(f: &mut Function, (insts, term): (Vec<Inst>, Term)) -> usize {
    f.blocks.push(BlockData {
        params: vec![],
        insts,
        term,
        loop_count: None,
        prob: None,
        wcet_guard: None,
        private: Vec::new(),
    });
    f.blocks.len() - 1
}

// TRLC-LINKS: REQ-TC-053
/// The targets of block `b` that `to` maps elsewhere go there.
fn retarget(f: &mut Function, b: usize, to: &dyn Fn(usize) -> Option<usize>) {
    for t in f.blocks[b].term.targets_mut() {
        let nb = to(t.block.0 as usize);
        t.block = nb.map_or(t.block, |n| Block(n as u32));
    }
}

// TRLC-LINKS: REQ-TC-053
fn br(b: usize, args: Vec<Value>) -> Target {
    Target {
        block: Block(b as u32),
        args,
    }
}

/// A loop being versioned: its blocks, the one exit edge (from, to), and the values it
/// defines.
struct Shape {
    order: Vec<usize>,
    exit: (usize, usize),
    defs: BTreeSet<Value>,
}

// TRLC-LINKS: REQ-TC-053
/// The shape of `l` if it has a single exit edge, without arguments, to a block of no
/// parameters and no other predecessor.
fn shape(f: &Function, l: &Lp) -> Option<Shape> {
    let order: Vec<usize> = (0..l.body.len()).filter(|b| l.body[*b]).collect();
    let in_body = |b: usize| l.body.get(b) == Some(&true);
    let edges = order.iter().flat_map(|b| {
        let ts = f.blocks[*b].term.targets();
        let out: Vec<_> = ts
            .iter()
            .map(|t| (*b, t.block.0 as usize, t.args.len()))
            .collect();
        out
    });
    let exits: Vec<(usize, usize, usize)> = edges.filter(|e| !in_body(e.1)).collect();
    let [(from, to, 0)] = exits[..] else {
        return None;
    };
    let lone = f.preds()[to].len() == 1 && f.blocks[to].params.is_empty();
    let defs = order.iter().flat_map(|b| {
        let blk = &f.blocks[*b];
        let rs: Vec<Value> = blk.insts.iter().filter_map(|i| i.result).collect();
        blk.params.iter().copied().chain(rs).collect::<Vec<_>>()
    });
    let defs = defs.collect();
    lone.then_some(Shape {
        order,
        exit: (from, to),
        defs,
    })
}

// TRLC-LINKS: REQ-TC-053
/// Copies of the blocks of `sh` at the end of `f` with fresh values: the block map and
/// the value map.
fn copy_blocks(f: &mut Function, sh: &Shape) -> (BTreeMap<usize, usize>, BTreeMap<Value, Value>) {
    let base = f.blocks.len();
    let bmap: BTreeMap<usize, usize> = sh
        .order
        .iter()
        .enumerate()
        .map(|(n, b)| (*b, base + n))
        .collect();
    let vmap: BTreeMap<Value, Value> = sh
        .defs
        .iter()
        .map(|v| (*v, f.new_value(f.ty(*v))))
        .collect();
    for b in &sh.order {
        let mut blk = f.blocks[*b].clone();
        blk.params.iter_mut().for_each(|p| *p = vmap[p]);
        blk.insts
            .iter_mut()
            .filter_map(|i| i.result.as_mut())
            .for_each(|r| *r = vmap[r]);
        subst(&mut blk, &vmap);
        f.blocks.push(blk);
        let last = f.blocks.len() - 1;
        retarget(f, last, &|t| bmap.get(&t).copied());
    }
    (bmap, vmap)
}

// TRLC-LINKS: REQ-TC-053
/// The exit block of `sh` takes the loop values used after the loop as parameters, from
/// the original's exit (`from`) and the copy's (`from_copy`) through a stub each.
fn join_exit(f: &mut Function, sh: &Shape, (from_copy, vmap): (usize, &BTreeMap<Value, Value>)) {
    let (from, exit) = sh.exit;
    let outside: Vec<usize> = (0..f.blocks.len())
        .filter(|b| !sh.order.contains(b) && !is_copy(*b, from_copy, sh))
        .collect();
    let out: BTreeSet<Value> = outside
        .iter()
        .flat_map(|b| uses(&f.blocks[*b]))
        .filter(|v| sh.defs.contains(v))
        .collect();
    let out: Vec<Value> = out.into_iter().collect();
    let omap: BTreeMap<Value, Value> = out.iter().map(|v| (*v, f.new_value(f.ty(*v)))).collect();
    for b in outside {
        subst(&mut f.blocks[b], &omap);
    }
    f.blocks[exit].params = out.iter().map(|v| omap[v]).collect();
    let copied: Vec<Value> = out.iter().map(|v| vmap[v]).collect();
    for (src, args) in [(from, out.clone()), (from_copy, copied)] {
        let stub = push_block(f, (vec![], Term::Br(br(exit, args))));
        retarget(f, src, &|t| (t == exit).then_some(stub));
    }
}

// TRLC-LINKS: REQ-TC-053
/// Whether block `b` is one of the copies (they follow the original blocks, the copy of
/// the exiting block `from_copy` among them).
fn is_copy(b: usize, from_copy: usize, sh: &Shape) -> bool {
    let first = from_copy - sh.order.iter().position(|x| *x == sh.exit.0).unwrap_or(0);
    (first..first + sh.order.len()).contains(&b)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-590
/// The entry block `e` of a loop (a plain branch) becomes the chain of `tests` (after the
/// `pre` instructions) leading to `fast` when all hold and to `slow` otherwise. Each branch
/// tests the failure condition and puts `slow` on the taken edge so reverse post-order keeps
/// `fast` as the fall-through.
fn entry_chain(
    f: &mut Function,
    e: usize,
    (pre, tests, fast, slow): (Vec<Inst>, Vec<Test>, usize, usize),
) {
    let mut next = fast;
    for (k, Test(cond, a, b)) in tests.iter().enumerate().rev() {
        let (c, mut ci) = mk(f, New(Type::I1, Opcode::Cmp, vec![*a, *b]));
        ci.imm = Imm::Cond(cond.invert());
        let term = Term::CondBr(c, br(slow, vec![]), br(next, vec![]));
        if k > 0 {
            next = push_block(f, (vec![ci], term));
            continue;
        }
        f.blocks[e].insts.extend(pre.iter().cloned());
        f.blocks[e].insts.push(ci);
        f.blocks[e].term = term;
    }
}

// TRLC-LINKS: REQ-TC-053
/// A copy of loop `l` entered when every test holds, the original otherwise (`l` has a
/// plain entry). Returns the copy and the map from original values to the copy's.
fn version(
    f: &mut Function,
    l: &Lp,
    pre_tests: (Vec<Inst>, Vec<Test>),
) -> Option<(Lp, BTreeMap<Value, Value>)> {
    let sh = shape(f, l)?;
    let Term::Br(entry) = f.blocks[l.e].term.clone() else {
        return None;
    };
    let (bmap, vmap) = copy_blocks(f, &sh);
    join_exit(f, &sh, (bmap[&sh.exit.0], &vmap));
    let fast = push_block(f, (vec![], Term::Br(br(bmap[&l.h], entry.args.clone()))));
    let slow = push_block(f, (vec![], Term::Br(br(l.h, entry.args))));
    let (pre, tests) = pre_tests;
    let first = f.blocks.len();
    entry_chain(f, l.e, (pre, tests, fast, slow));
    let chain: Vec<usize> = std::iter::once(l.e).chain(first..f.blocks.len()).collect();
    crate::guard::mark(f, (&chain, slow), crate::guard::GuardKind::Ring);
    let mut body = vec![false; f.blocks.len()];
    bmap.values().for_each(|b| body[*b] = true);
    let copy = Lp {
        h: bmap[&l.h],
        e: fast,
        latch: bmap[&l.latch],
        body,
    };
    Some((copy, vmap))
}

/// A ring to place: its base and accesses (result, whether at the next position), and its
/// entry position, length (`i32`) and step.
struct Place<'a> {
    base: Value,
    ats: &'a [(Value, bool)],
    p0: Value,
    len: Value,
    s: i64,
}

// TRLC-LINKS: REQ-TC-053
/// Rewrites the accesses of `r` in loop `l` (the versioned copy) through a new `circ`
/// header parameter stepped by `s`, starting at `base + p0`.
fn ring(f: &mut Function, l: &Lp, r: &Place) {
    let Type::Ptr(space) = f.ty(r.base) else {
        return;
    };
    let ct = Type::Circ(space);
    let mut e = Emit { f, out: Vec::new() };
    let idx = match e.f.ty(r.p0) {
        Type::I32 => r.p0,
        _ => e.op(Type::I32, Opcode::Conv, vec![r.p0]),
    };
    let pt = e.f.ty(r.base);
    let pv = e.op(pt, Opcode::PtrAdd, vec![r.base, idx]);
    let c0 = e.op(ct, Opcode::CircNew, vec![r.base, r.len, pv]);
    let pre = e.out;
    f.blocks[l.e].insts.extend(pre);
    if let Term::Br(t) = &mut f.blocks[l.e].term {
        t.args.push(c0);
    }
    let c = f.add_param(Block(l.h as u32), ct);
    let (sv, si) = konst(f, r.s);
    let (cn, cni) = mk(f, New(ct, Opcode::CircAdd, vec![c, sv]));
    f.blocks[l.latch].insts.extend([si, cni]);
    if let Term::Br(t) = &mut f.blocks[l.latch].term {
        t.args.push(cn);
    }
    // An access at the next position is a tap at offset `s` (|s| < L by the entry test).
    for (at, on_next) in r.ats {
        let k = if *on_next { r.s } else { 0 };
        super::replace_access(f, c, &super::Access { at: *at, k });
    }
}

/// The entry test of every wrapped position of a loop: instructions, tests, and per
/// position its (entry value, length) when the test admits it.
type Entry = (Vec<Inst>, Vec<Test>, Vec<Option<(Value, Value)>>);

// TRLC-LINKS: REQ-TC-053
fn entry_of(f: &mut Function, l: &Lp, ws: &Found) -> Entry {
    let mut e = Emit { f, out: Vec::new() };
    let mut tests = Vec::new();
    let mut lens = Vec::new();
    for (w, _) in ws {
        let ipos = e.f.blocks[l.h].params.iter().position(|x| *x == w.p);
        let p0 = ipos.and_then(|k| br_args(e.f, l.e).get(k).copied());
        let t = p0.and_then(|p0| Some((p0, e.entry_test(w, p0)?)));
        lens.push(t.map(|(p0, (ts, len))| {
            tests.extend(ts);
            (p0, len)
        }));
    }
    (e.out, tests, lens)
}

// TRLC-LINKS: REQ-TC-053
/// Versions loop `l` for its wrapped positions `ws` and places their rings in the copy;
/// the copy's header, if done.
fn version_rings(f: &mut Function, l: Lp, ws: &Found) -> Option<usize> {
    let l = plain_entry(f, l);
    let (pre, tests, lens) = entry_of(f, &l, ws);
    if lens.iter().all(Option::is_none) {
        return None;
    }
    let (copy, vmap) = version(f, &l, (pre, tests))?;
    let rings = ws
        .iter()
        .zip(lens)
        .filter_map(|((w, acc), len)| Some((w.s, acc, len?)));
    for (s, acc, (p0, len)) in rings.collect::<Vec<_>>() {
        for (base, ats) in acc {
            let ats: Vec<(Value, bool)> = ats.iter().map(|(a, n)| (vmap[a], *n)).collect();
            let (base, ats) = (*base, &ats[..]);
            ring(
                f,
                &copy,
                &Place {
                    base,
                    ats,
                    p0,
                    len,
                    s,
                },
            );
        }
    }
    Some(copy.h)
}

// TRLC-LINKS: REQ-TC-053
/// Versions every loop with wrapped positions (module doc); true if any.
pub(super) fn versioned_rings(f: &mut Function) -> bool {
    let mut any = false;
    // Each loop is looked at once (its copy and the fallback are not looked at again).
    let mut done: BTreeSet<usize> = BTreeSet::new();
    for _ in 0..16 {
        let next = loops(f)
            .into_iter()
            .filter(|l| !done.contains(&l.h))
            .find_map(|l| {
                let ws = Cx { f, l: &l }.found();
                (!ws.is_empty()).then_some((l, ws))
            });
        let Some((l, ws)) = next else { break };
        done.insert(l.h);
        if let Some(h) = version_rings(f, l, &ws) {
            done.insert(h);
            any = true;
        }
    }
    any
}
