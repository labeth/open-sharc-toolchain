// ENGMODEL-OWNER-UNIT: FU-TC-SIR-RING
//! Ring-buffer idioms become circular-buffer values (plan A1 of the DAG circular buffers).
//!
//! In a loop with a counter `p` (a header parameter entering as `p0`, stepped by a constant
//! `s` on the back edge), accesses `base[(c * p + inv + k) & m]` with `c` = +1 or -1, a
//! loop-invariant sum `inv`, a constant `k`, `m = 2^j - 1` (j >= 1), a loop-invariant `base`
//! and `|c * s|, |k| < m + 1` share one `circ` header parameter per (index, mask, base):
//!
//! ```text
//! preheader: c0 = circ.new base, m + 1, ptradd base, (c * p0 + inv) & m
//! header:    ring  (parameter)
//! access:    ptr = circ.ptr ring            (k = 0)
//!            ptr = circ.ptr (circ.add ring, k)
//! back edge: circ.add ring, c * s
//! ```
//!
//! This is exact: the pointer of the ring always lies in `[base, base + m + 1)` and
//! `circ.add` wraps once (PGR 6-22: a step smaller than the length), which equals `& m` on
//! the two's-complement index. `circ` has SMT semantics (sir-smt), so sir-tv validates the
//! pass.
//!
//! The pass runs only with `FuncAttrs::circbuf` (`-fcircbuf`) until the backend keeps a
//! `circ` in a DAG register with B and L (plan A2/A3); today's backend lowers `circ.add` to
//! compares and selects. `__builtin_circptr` already produces the same `circ` form.
//! Decision ADR-TC-CIRCBUF.

use crate::ir::*;
use crate::opt::{const_of, def_of};
use crate::verify::{dominates, idoms};
use std::collections::BTreeMap;

/// One loop: header, entry block, latch and the blocks of its body.
struct Lp {
    h: usize,
    e: usize,
    latch: usize,
    body: Vec<bool>,
}

/// A ring access found in a loop: the `ptradd base, idx & m` result to replace, and its
/// constant offset from the ring's position.
struct Access {
    at: Value,
    k: i64,
}

/// A new instruction: result type, operation and operands.
struct New(Type, Opcode, Vec<Value>);

// TRLC-LINKS: REQ-TC-215
fn mk(f: &mut Function, n: New) -> (Value, Inst) {
    let r = f.new_value(n.0);
    let inst = Inst {
        result: Some(r),
        ty: Some(n.0),
        op: n.1,
        flags: Flags::default(),
        imm: Imm::None,
        args: n.2,
    };
    (r, inst)
}

// TRLC-LINKS: REQ-TC-215
fn konst(f: &mut Function, n: i64) -> (Value, Inst) {
    let (v, mut i) = mk(f, New(Type::I32, Opcode::Const, vec![]));
    i.imm = Imm::Int(n);
    (v, i)
}

// TRLC-LINKS: REQ-TC-215
/// Loops with one latch, ending in a plain branch to the header, and one entry block
/// branching to the header once (a conditional entry, such as a versioning test, gets a
/// preheader of its own before rings are placed there: [`plain_entry`]).
fn loops(f: &Function) -> Vec<Lp> {
    let preds = f.preds();
    let idom = idoms(f);
    let to = |b: usize, h: usize| {
        let ts = f.blocks[b].term.targets();
        ts.iter().filter(|t| t.block.0 as usize == h).count() == 1
    };
    let mut out = Vec::new();
    for h in (1..f.blocks.len()).filter(|h| preds[*h].len() == 2) {
        let back: Vec<usize> = preds[h]
            .iter()
            .map(|p| p.0 as usize)
            .filter(|p| dominates(&idom, Block(h as u32), Block(*p as u32)))
            .collect();
        let [latch] = back[..] else { continue };
        let e = preds[h].iter().map(|p| p.0 as usize).find(|p| *p != latch);
        if let Some(e) = e.filter(|e| to(*e, h) && to(latch, h)) {
            let body = body_of(&preds, h, latch);
            out.push(Lp { h, e, latch, body });
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-215
/// The natural loop of `h` with latch `latch`.
fn body_of(preds: &[Vec<Block>], h: usize, latch: usize) -> Vec<bool> {
    let mut body = vec![false; preds.len()];
    body[h] = true;
    body[latch] = true;
    let mut work = vec![latch];
    while let Some(x) = work.pop() {
        let fresh: Vec<usize> = if x == h {
            Vec::new()
        } else {
            preds[x]
                .iter()
                .map(|p| p.0 as usize)
                .filter(|p| !body[*p])
                .collect()
        };
        for p in fresh {
            body[p] = true;
            work.push(p);
        }
    }
    body
}

// TRLC-LINKS: REQ-TC-215
fn br_args(f: &Function, b: usize) -> &[Value] {
    match &f.blocks[b].term {
        Term::Br(t) => &t.args,
        _ => &[],
    }
}

/// A step of the loop counter: per trip `p + s`, or `(p + s) & mask` (a position kept
/// masked, `w = (w + 1) & m`; exact for accesses masked by any `m <= mask`, as
/// `((p + s) & mask) & m == (p + s) & m` for masks `2^j - 1`).
struct Step {
    s: i64,
    mask: Option<i64>,
}

// TRLC-LINKS: REQ-TC-053
/// The constant step of the loop counter `p` (an `i32` header parameter) on the back edge.
fn step_of(f: &Function, l: &Lp, p: Value) -> Option<Step> {
    let ipos = f.blocks[l.h].params.iter().position(|x| *x == p)?;
    let next = *br_args(f, l.latch).get(ipos)?;
    let (next, mask) = match masked(f, next) {
        Some((x, m)) if l_defines(f, l, next) => (x, Some(m)),
        _ => (next, None),
    };
    let s = add_step(f, l, (p, next))?;
    Some(Step { s, mask })
}

// TRLC-LINKS: REQ-TC-053
/// Whether `v` is defined by an instruction of the body of `l`.
fn l_defines(f: &Function, l: &Lp, v: Value) -> bool {
    def_of(f, v).is_some_and(|(b, _)| l.body.get(b) == Some(&true))
}

// TRLC-LINKS: REQ-TC-053
/// The constant `s` of `next = p + s` (or `p - c`) defined in the body of `l`.
fn add_step(f: &Function, l: &Lp, (p, next): (Value, Value)) -> Option<i64> {
    let (b, k) = def_of(f, next)?;
    let i = &f.blocks[b].insts[k];
    let shape = l.body.get(b) == Some(&true) && !i.flags.sat;
    if !shape || i.args.first() != Some(&p) || f.ty(p) != Type::I32 {
        return None;
    }
    let c = const_of(f, *i.args.get(1)?)? as i32 as i64;
    match i.op {
        Opcode::Add => Some(c),
        Opcode::Sub => Some(-c),
        _ => None,
    }
}

/// An index `coef * p + sum(inv) + k`: the loop counter `p` (a header parameter) with
/// coefficient +1 or -1, loop-invariant terms with their signs, and a constant.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Lin {
    p: Value,
    coef: i64,
    inv: Vec<(Value, i64)>,
    k: i64,
}

// TRLC-LINKS: REQ-TC-215
fn defined_in(f: &Function, l: &Lp, v: Value) -> bool {
    (0..f.blocks.len()).any(|b| {
        l.body.get(b) == Some(&true)
            && (f.blocks[b].params.contains(&v)
                || f.blocks[b].insts.iter().any(|x| x.result == Some(v)))
    })
}

/// One step of a linear form: what a value is.
enum Part {
    Const(i64),
    Param,
    Invariant,
    Sum(Value, Value),
    Diff(Value, Value),
}

// TRLC-LINKS: REQ-TC-215
/// What `v` contributes to an index in loop `l`.
fn part(f: &Function, l: &Lp, v: Value) -> Option<Part> {
    if let Some(c) = const_of(f, v) {
        return Some(Part::Const(c as i32 as i64));
    }
    if f.blocks[l.h].params.contains(&v) {
        return Some(Part::Param);
    }
    if !defined_in(f, l, v) {
        return Some(Part::Invariant);
    }
    compound(f, v)
}

// TRLC-LINKS: REQ-TC-215
/// A sum or difference of two values (wrapping `i32`).
fn compound(f: &Function, v: Value) -> Option<Part> {
    let (b, k) = def_of(f, v)?;
    let i = &f.blocks[b].insts[k];
    if i.flags.sat || f.ty(v) != Type::I32 {
        return None;
    }
    match i.op {
        Opcode::Add => Some(Part::Sum(i.args[0], i.args[1])),
        Opcode::Sub => Some(Part::Diff(i.args[0], i.args[1])),
        _ => None,
    }
}

impl Lin {
    // TRLC-LINKS: REQ-TC-215
    /// Adds part `pt` of value `x` with sign `sign`; sums and differences go to `work`.
    fn add(
        &mut self,
        (x, pt, sign): (Value, Part, i64),
        work: &mut Vec<(Value, i64)>,
    ) -> Option<()> {
        match pt {
            Part::Const(c) => self.k += sign * c,
            Part::Param if self.coef == 0 || self.p == x => {
                self.p = x;
                self.coef += sign;
            }
            Part::Param => return None,
            Part::Invariant => self.inv.push((x, sign)),
            Part::Sum(a, b) => work.extend([(a, sign), (b, sign)]),
            Part::Diff(a, b) => work.extend([(a, sign), (b, -sign)]),
        }
        Some(())
    }
}

// TRLC-LINKS: REQ-TC-215
/// The linear form of `v` in loop `l` (one counter at most, sums and differences of at
/// most 16 terms).
fn linear(f: &Function, l: &Lp, v: Value) -> Option<Lin> {
    let mut acc = Lin {
        p: Value(0),
        coef: 0,
        inv: Vec::new(),
        k: 0,
    };
    let mut work = vec![(v, 1i64)];
    for _ in 0..16 {
        let Some((x, sign)) = work.pop() else {
            acc.inv.sort();
            return (acc.coef.abs() == 1).then_some(acc);
        };
        acc.add((x, part(f, l, x)?, sign), &mut work)?;
    }
    None
}

/// The identity of an address base: through `ptradd`s of constants, the symbol of an
/// `addr` (several `addr @g` are one base) or the root value, and the word offset from it
/// (`d->buf` written and read through two equal `ptradd d, k` is one base).
type BaseKey = (Option<String>, Value, i64);

// TRLC-LINKS: REQ-TC-053
fn base_key(f: &Function, v: Value) -> BaseKey {
    let (mut root, mut off) = (v, 0i64);
    for _ in 0..16 {
        let Some(i) = def_of(f, root).map(|(b, k)| &f.blocks[b].insts[k]) else {
            break;
        };
        if let (Opcode::Addr, Imm::Sym(s, o)) = (i.op, &i.imm) {
            return (Some(s.clone()), Value(0), o + off);
        }
        let step = (i.op == Opcode::PtrAdd).then(|| const_of(f, i.args[1]));
        let Some(c) = step.flatten() else {
            break;
        };
        off = off.wrapping_add(c as i32 as i64);
        root = i.args[0];
    }
    (None, root, off)
}

// TRLC-LINKS: REQ-TC-215
/// The mask `m` of `v = and x, m` with `m = 2^j - 1`: (x, m).
fn masked(f: &Function, v: Value) -> Option<(Value, i64)> {
    let (b, k) = def_of(f, v)?;
    let and = &f.blocks[b].insts[k];
    if and.op != Opcode::And {
        return None;
    }
    let m = const_of(f, and.args[1])? as i32 as i64;
    (m >= 1 && m & (m + 1) == 0).then_some((and.args[0], m))
}

/// One ring: the index without its constant, its step per trip, the mask, the base, and
/// each access with its constant offset.
struct Ring {
    lin: Lin,
    step: i64,
    mask: i64,
    base: Value,
    accesses: Vec<Access>,
}

type RingKey = (Lin, i64, BaseKey);

// TRLC-LINKS: REQ-TC-215
/// `ptradd base, idx & m` in loop `l` with a linear `idx`: the ring it belongs to (with this
/// access only) and its key.
fn ring_access(f: &Function, l: &Lp, i: &Inst) -> Option<(RingKey, Ring)> {
    if i.op != Opcode::PtrAdd || defined_in(f, l, i.args[0]) {
        return None;
    }
    let (x, mask) = masked(f, i.args[1])?;
    let mut lin = linear(f, l, x)?;
    let st = step_of(f, l, lin.p)?;
    if st.mask.is_some_and(|sm| sm & mask != mask) {
        return None;
    }
    let step = lin.coef * st.s;
    let (k, len) = (lin.k, mask + 1);
    if step.abs() >= len || k.abs() >= len || len > i32::MAX as i64 {
        return None;
    }
    lin.k = 0;
    let base = i.args[0];
    let key = (lin.clone(), mask, base_key(f, base));
    let at = i.result?;
    let ring = Ring {
        lin,
        step,
        mask,
        base,
        accesses: vec![Access { at, k }],
    };
    Some((key, ring))
}

// TRLC-LINKS: REQ-TC-215
/// The rings of loop `l`: accesses grouped by (index without constant, mask, base).
fn rings(f: &Function, l: &Lp) -> Vec<Ring> {
    let mut by: BTreeMap<RingKey, Ring> = BTreeMap::new();
    let insts = f
        .blocks
        .iter()
        .enumerate()
        .filter(|(b, _)| l.body.get(*b) == Some(&true))
        .flat_map(|(_, blk)| blk.insts.iter());
    for (key, ring) in insts.filter_map(|i| ring_access(f, l, i)) {
        match by.get_mut(&key) {
            Some(r) => r.accesses.extend(ring.accesses),
            None => {
                by.insert(key, ring);
            }
        }
    }
    by.into_values().collect()
}

// TRLC-LINKS: REQ-TC-215
/// Instructions for the ring's index at loop entry (`coef * p0 + sum(inv)`) and its value.
fn entry_index(f: &mut Function, l: &Lp, r: &Ring) -> (Value, Vec<Inst>) {
    let ipos = f.blocks[l.h]
        .params
        .iter()
        .position(|x| *x == r.lin.p)
        .unwrap();
    let p0 = br_args(f, l.e)[ipos];
    let mut out = Vec::new();
    let mut cur = p0;
    if r.lin.coef < 0 {
        let (z, zi) = konst(f, 0);
        let (n, ni) = mk(f, New(Type::I32, Opcode::Sub, vec![z, p0]));
        out.extend([zi, ni]);
        cur = n;
    }
    for (v, sign) in &r.lin.inv {
        let op = if *sign > 0 { Opcode::Add } else { Opcode::Sub };
        let (n, ni) = mk(f, New(Type::I32, op, vec![cur, *v]));
        out.push(ni);
        cur = n;
    }
    (cur, out)
}

// TRLC-LINKS: REQ-TC-215
/// Rewrites the accesses of ring `r` of loop `l` through a new `circ` header parameter.
fn apply(f: &mut Function, l: &Lp, r: &Ring) {
    let Type::Ptr(space) = f.ty(r.base) else {
        return;
    };
    let ct = Type::Circ(space);
    // Entry: c0 = circ.new base, len, base + (index & m).
    let (e0, mut pre) = entry_index(f, l, r);
    let (mv, mi) = konst(f, r.mask);
    let (lv, li) = konst(f, r.mask + 1);
    let (iv, ii) = mk(f, New(Type::I32, Opcode::And, vec![e0, mv]));
    let (pv, pi) = mk(f, New(f.ty(r.base), Opcode::PtrAdd, vec![r.base, iv]));
    let (c0, ci) = mk(f, New(ct, Opcode::CircNew, vec![r.base, lv, pv]));
    pre.extend([mi, li, ii, pi, ci]);
    f.blocks[l.e].insts.extend(pre);
    if let Term::Br(t) = &mut f.blocks[l.e].term {
        t.args.push(c0);
    }
    let c = f.add_param(Block(l.h as u32), ct);
    // Back edge: circ.add c, s.
    let (sv, si) = konst(f, r.step);
    let (cn, cni) = mk(f, New(ct, Opcode::CircAdd, vec![c, sv]));
    f.blocks[l.latch].insts.extend([si, cni]);
    if let Term::Br(t) = &mut f.blocks[l.latch].term {
        t.args.push(cn);
    }
    for a in &r.accesses {
        replace_access(f, c, a);
    }
}

// TRLC-LINKS: REQ-TC-215
/// The `ptradd` of access `a` becomes `circ.ptr` of ring `c` (moved by `k` for an offset).
fn replace_access(f: &mut Function, c: Value, a: &Access) {
    let Some((b, k)) = def_of(f, a.at) else {
        return;
    };
    let pty = f.ty(a.at);
    let mut new = Vec::new();
    let mut cur = c;
    if a.k != 0 {
        let (kv, ki) = konst(f, a.k);
        let (cv, cvi) = mk(f, New(f.ty(c), Opcode::CircAdd, vec![c, kv]));
        new.extend([ki, cvi]);
        cur = cv;
    }
    new.push(Inst {
        result: Some(a.at),
        ty: Some(pty),
        op: Opcode::CircPtr,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![cur],
    });
    f.blocks[b].insts.splice(k..=k, new);
}

// TRLC-LINKS: REQ-TC-053
/// Loop `l` with an entry block that ends in a plain branch to the header: a new block
/// between a conditional entry and the header, taking over the edge's arguments.
fn plain_entry(f: &mut Function, mut l: Lp) -> Lp {
    if matches!(f.blocks[l.e].term, Term::Br(_)) {
        return l;
    }
    let pre = f.add_block();
    let mut targets = f.blocks[l.e].term.targets_mut();
    let Some(t) = targets.iter_mut().find(|t| t.block.0 as usize == l.h) else {
        return l;
    };
    let edge = std::mem::replace(
        &mut **t,
        Target {
            block: pre,
            args: Vec::new(),
        },
    );
    f.blocks[pre.0 as usize].term = Term::Br(edge);
    l.e = pre.0 as usize;
    l
}

mod taps;
mod wrap;

pub use taps::delay_taps;

// TRLC-LINKS: REQ-TC-053
/// Wrapped positions (`if (++p >= n) p = 0`, `p = (p + 1) & m` with unmasked accesses):
/// loops versioned on the position's start, rings in the copy (by default, and with
/// `FuncAttrs::circbuf`; not with `-fno-wrapped-rings` alone, nor where loops are not
/// versioned: `-Os`, `-fno-version-loops`; [`wrap`]); true if any. ADR-TC-RING-DEFAULT.
pub fn wrapped_rings(f: &mut Function) -> bool {
    rings_on(&f.attrs) && f.attrs.version() && wrap::versioned_rings(f)
}

// TRLC-LINKS: REQ-TC-233
/// Whether wrapped positions become rings: `-fcircbuf`, or by default in speed-optimised
/// code unless `-fno-wrapped-rings` (ADR-TC-RING-DEFAULT).
pub fn rings_on(a: &FuncAttrs) -> bool {
    a.circbuf || !(a.no_wrapped_rings || a.opt_size)
}

// TRLC-LINKS: REQ-TC-215
// ENGMODEL-LINKS: IF-TC-SIR-PASS, FLOW-TC-COMPILE-PASSES
/// Turns ring idioms into `circ` values (only with `FuncAttrs::circbuf`); true if any.
pub fn ring_idioms(f: &mut Function) -> bool {
    if !f.attrs.circbuf {
        return false;
    }
    let mut any = false;
    for l in loops(f) {
        let rs = rings(f, &l);
        if rs.is_empty() {
            continue;
        }
        let l = plain_entry(f, l);
        for r in rs {
            apply(f, &l, &r);
            any = true;
        }
    }
    any
}
