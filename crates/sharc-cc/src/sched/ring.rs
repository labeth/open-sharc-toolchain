// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Circular buffers in the pipeliner's alias checks. An access through a ring register
//! (crate::circ, `CircSet(i, base, ptr, len)` before the loop) wraps inside `[base, base +
//! len)` once its start lies there and no step reaches the length (PGR 6-22: a post-modify
//! wraps once). The words it touches over the whole loop are then that interval, whatever the
//! trip count, so a run-time test that the interval misses another base's whole-loop range
//! lets the schedule reorder the two bases' accesses, as [`super::alias_check`] does for two
//! linear pointers (versioning with the original loop as the fallback, REQ-TC-234).
//!
//! The test proves the start and step facts itself (they are not assumed from the pass that
//! made the ring, nor from `__builtin_circptr`): `ptr - base <u len`, `len >u step` when a
//! step exceeds one, and `base + len - 1` does not wrap. The intervals are compared unsigned.

use super::{AliasPair, MSteps};
use crate::mir::{Addr, Cc, Class, Comp, Imm, MFunc, Op1, Op2, Reg, MI};
use std::collections::BTreeMap;

/// A ring register's buffer (registers holding them at the loop's entry), its largest
/// step per access, and whether `ptr - base <u len` was already checked right before entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Ring {
    base: Reg,
    len: Reg,
    step: i64,
    pub(super) in_bounds: bool,
}

impl Ring {
    // TRLC-LINKS: REQ-TC-696
    /// The register holding the ring's buffer start at the loop's entry.
    pub(super) fn buffer(&self) -> Reg {
        self.base
    }
}

/// The ring registers of a loop body by register.
pub(super) type Rings = BTreeMap<Reg, Ring>;

// TRLC-LINKS: REQ-TC-234
/// The constant step of an access or MODIFY through `r`, if `mi` is one; `None` for any
/// other use or a definition of `r`.
fn ring_step(mi: &MI, r: Reg, ms: &MSteps) -> Option<i64> {
    let post = |a: &Addr| match a {
        // The position itself: inside the buffer like every post-modified access.
        Addr::Off(b, 0) if *b == r => Some(0),
        Addr::PostImm(b, c) if *b == r => Some(*c as i64),
        Addr::Post(b, m) if *b == r => super::const_m_step(m, ms),
        _ => None,
    };
    match mi {
        MI::Ld(d, _, a) | MI::St(d, _, a) if *d != r => post(a),
        MI::Modify(d, s, c) if *d == r && *s == r => Some(*c as i64),
        // A tap read off the ring into another register (its accesses stay unpaired).
        MI::Modify(d, s, _) if *s == r && *d != r => Some(0),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-234
/// The largest step of ring register `r` in `body`, if every operation naming it steps it by
/// a constant or reads a tap off it.
fn body_step(body: &[MI], r: Reg, ms: &MSteps) -> Option<i64> {
    let mut step = 0;
    for mi in body {
        let (d, u) = mi.defs_uses();
        if d.contains(&r) || u.contains(&r) {
            step = ring_step(mi, r, ms)?.abs().max(step);
        }
    }
    Some(step)
}

// TRLC-LINKS: REQ-TC-234, REQ-TC-622
/// The `CircSet` of `r` in the straight-line code before the loop at `d`, if neither `r` nor
/// the buffer's registers change between it and the loop; also reports whether `ptr - base <u
/// len` is already proven by a preceding `COMPU(off, len); IF GE JUMP` guard with `ptr = base
/// + off`.
fn circ_set(mf: &MFunc, d: usize, r: Reg) -> Option<(Reg, Reg, bool)> {
    let mut written: Vec<Reg> = Vec::new();
    for (idx, mi) in mf.insts[..d].iter().enumerate().rev() {
        match mi {
            MI::CircSet(i, b, p, l) if *i == r => {
                let kept = !written.contains(b) && !written.contains(l);
                let ok = kept && ptr_checked_in_bounds(mf, idx, (*b, *p, *l));
                return kept.then_some((*b, *l, ok));
            }
            MI::Label(_) | MI::Call(..) | MI::CallInd(..) | MI::Do(..) | MI::LoopEnd(_) => {
                return None
            }
            _ => written.extend(mi.defs_uses().0),
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-622
/// Whether `l` is jumped to by any instruction other than an immediate fall-through jump
/// right before `pos`.
fn has_non_fallthrough_pred(mf: &MFunc, pos: usize, l: u32) -> bool {
    mf.insts.iter().enumerate().any(|(k, mi)| match *mi {
        MI::Jump(None, t, false) if t == l && k + 1 == pos => false,
        MI::Jump(_, t, _) | MI::Do(_, t) | MI::LoopEnd(t) => t == l,
        _ => false,
    })
}

/// Straight-line value-tracking state for [`ptr_checked_in_bounds`].
#[derive(Default)]
struct BoundsTrack {
    orig: BTreeMap<Reg, Reg>,
    sum_of: BTreeMap<Reg, (Reg, Reg)>,
    /// Registers holding a constant (`Li`).
    consts: BTreeMap<Reg, u32>,
    checked: Vec<(Reg, Bound)>,
}

/// The bound of a recorded `COMPU(off, bound); IF GE JUMP` guard: the register, or the
/// constant it held at the guard (another register with that constant is the same bound).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Bound {
    Reg(Reg),
    Const(u32),
}

impl BoundsTrack {
    // TRLC-LINKS: REQ-TC-622
    fn resolve(&self, r: Reg) -> Reg {
        self.orig.get(&r).copied().unwrap_or(r)
    }

    // TRLC-LINKS: REQ-TC-622
    fn step(&mut self, insts: &[MI], k: usize) {
        match insts[k] {
            MI::Mov(None, d, s) => {
                let src = self.resolve(s);
                let c = self.consts.get(&s).copied();
                self.kill_defs(&insts[k]);
                self.orig.insert(d, src);
                if let Some(c) = c {
                    self.consts.insert(d, c);
                }
            }
            MI::Li(d, Imm::Num(c)) => {
                self.kill_defs(&insts[k]);
                self.consts.insert(d, c);
            }
            MI::Comp(None, Comp::Op2(Op2::Add, d, x, y)) => {
                let pair = (self.resolve(x), self.resolve(y));
                self.kill_defs(&insts[k]);
                self.sum_of.insert(d, pair);
            }
            MI::Jump(Some(Cc::Ge), _, false) => self.record_compu_guard(insts, k),
            _ => self.kill_defs(&insts[k]),
        }
    }

    // TRLC-LINKS: REQ-TC-622
    fn record_compu_guard(&mut self, insts: &[MI], k: usize) {
        if let Some(MI::Comp(None, Comp::CompU(a, c))) = k.checked_sub(1).map(|j| &insts[j]) {
            let bound = self.bound(*c);
            self.checked.push((self.resolve(*a), bound));
        }
    }

    // TRLC-LINKS: REQ-TC-622
    /// The bound register `c` stands for: its constant if it holds one, else its origin.
    fn bound(&self, c: Reg) -> Bound {
        match self.consts.get(&c) {
            Some(&v) => Bound::Const(v),
            None => Bound::Reg(self.resolve(c)),
        }
    }

    // TRLC-LINKS: REQ-TC-622
    fn kill_defs(&mut self, mi: &MI) {
        for d in mi.defs_uses().0 {
            self.orig.remove(&d);
            self.sum_of.remove(&d);
            self.consts.remove(&d);
            self.checked.retain(|&(a, c)| a != d && c != Bound::Reg(d));
        }
    }
}

// TRLC-LINKS: REQ-TC-622
/// Walks forward across straight-line code (including single-fallthrough labels) up to `cs`
/// tracking copy origins and `COMPU(a, c); IF GE JUMP` guards, returning whether `p` at
/// `CircSet(i, b, p, l)` equals `b + off` for an `off` already guarded by `off <u l`.
fn ptr_checked_in_bounds(mf: &MFunc, cs: usize, (b, p, l): (Reg, Reg, Reg)) -> bool {
    let mut tr = BoundsTrack::default();
    for k in straight_start(mf, cs)..cs {
        tr.step(&mf.insts, k);
    }
    let (rb, rp, rl) = (tr.resolve(b), tr.resolve(p), tr.bound(l));
    let Some((x, y)) = tr.sum_of.get(&rp).copied() else {
        return false;
    };
    let off = if x == rb {
        y
    } else if y == rb {
        x
    } else {
        return false;
    };
    let as_const = super::emit::const_reg(mf, l).map(Bound::Const);
    tr.checked.contains(&(off, rl)) || as_const.is_some_and(|c| tr.checked.contains(&(off, c)))
}

// TRLC-LINKS: REQ-TC-622
/// Earliest index reaching `cs` along straight-line code and single-fallthrough labels.
fn straight_start(mf: &MFunc, cs: usize) -> usize {
    let mut k = cs;
    while k > 0 {
        k -= 1;
        match mf.insts[k] {
            MI::Label(lbl) if has_non_fallthrough_pred(mf, k, lbl) => return k + 1,
            MI::Jump(None, lbl, false) if !matches!(mf.insts.get(k + 1), Some(MI::Label(x)) if *x == lbl) =>
            {
                return k + 1;
            }
            MI::Call(..) | MI::CallInd(..) | MI::Do(..) | MI::LoopEnd(_) | MI::JumpInd(..) => {
                return k + 1;
            }
            _ => {}
        }
    }
    0
}

// TRLC-LINKS: REQ-TC-234
/// The rings of the loop at `d` whose accesses in `body` a check can bound.
pub(super) fn rings(mf: &MFunc, (d, body): (usize, &[MI]), ms: &MSteps) -> Rings {
    let used = body.iter().flat_map(|mi| {
        let (d, u) = mi.defs_uses();
        d.into_iter().chain(u)
    });
    let mut regs: Vec<Reg> = used.filter(|r| mf.is_circ(*r)).collect();
    regs.sort();
    regs.dedup();
    regs.into_iter()
        .filter_map(|r| {
            let step = body_step(body, r, ms)?;
            let (base, len, in_bounds) = circ_set(mf, d, r)?;
            Some((
                r,
                Ring {
                    base,
                    len,
                    step,
                    in_bounds,
                },
            ))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-234
/// The ring register an access `mi` goes through, if it is one of `rings`.
pub(super) fn base(mi: &MI, rings: &Rings) -> Option<Reg> {
    match mi {
        MI::Ld(_, _, Addr::PostImm(b, _) | Addr::Post(b, _) | Addr::Off(b, 0))
        | MI::St(_, _, Addr::PostImm(b, _) | Addr::Post(b, _) | Addr::Off(b, 0)) => {
            rings.contains_key(b).then_some(*b)
        }
        _ => None,
    }
}

/// Code before a loop being emitted: the function (for fresh registers) and the list.
pub(super) struct Pre<'a> {
    pub mf: &'a mut MFunc,
    pub out: &'a mut Vec<MI>,
}

impl Pre<'_> {
    // TRLC-LINKS: REQ-TC-234
    fn reg(&mut self) -> Reg {
        self.mf.vreg(Class::R)
    }

    // TRLC-LINKS: REQ-TC-234, REQ-TC-622
    /// A data register holding `x`, reusing `x` directly when it is already a virtual `Class::R`.
    fn as_r(&mut self, x: Reg) -> Reg {
        if x.is_virtual() && self.mf.class_of(x) == Some(Class::R) {
            return x;
        }
        let r = self.reg();
        self.out.push(MI::Mov(None, r, x));
        r
    }

    // TRLC-LINKS: REQ-TC-234
    /// `op a, b` into a new data register.
    fn op2(&mut self, op: Op2, (a, b): (Reg, Reg)) -> Reg {
        let r = self.reg();
        self.out.push(MI::Comp(None, Comp::Op2(op, r, a, b)));
        r
    }

    // TRLC-LINKS: REQ-TC-234
    /// Jump to `to` when `a cc b` compared unsigned.
    fn jump_if(&mut self, (a, cc, b): (Reg, Cc, Reg), to: u32) {
        self.out.push(MI::Comp(None, Comp::CompU(a, b)));
        self.out.push(MI::Jump(Some(cc), to, false));
    }

    // TRLC-LINKS: REQ-TC-234, REQ-TC-622
    /// The words a ring touches, `[lo, hi]`, after the tests that make it so (else to
    /// `fallback`); `ptr` holds its position at the loop's entry.
    pub(super) fn ring_range(&mut self, (ptr, ring): (Reg, &Ring), fallback: u32) -> (Reg, Reg) {
        let (lo, len) = (self.as_r(ring.base), self.as_r(ring.len));
        if !ring.in_bounds {
            let off = self.op2(Op2::Sub, (ptr, lo));
            self.jump_if((off, Cc::Ge, len), fallback);
        }
        if ring.step > 1 {
            let s = self.reg();
            self.out.push(MI::Li(s, Imm::Num(ring.step as u32)));
            self.jump_if((len, Cc::Le, s), fallback);
        }
        let last = self.reg();
        self.out
            .push(MI::Comp(None, Comp::Op1(Op1::Dec, last, len)));
        let hi = self.op2(Op2::Add, (lo, last));
        self.jump_if((hi, Cc::Lt, lo), fallback);
        (lo, hi)
    }

    // TRLC-LINKS: REQ-TC-234
    /// The words one side of a pair touches: a ring's buffer ([`Pre::ring_range`]) or a
    /// linear pointer's whole-loop range over `nm1 + 1` passes.
    pub(super) fn side(&mut self, (r, s, range, g): Side, nm1: Reg, fallback: u32) -> (Reg, Reg) {
        match g {
            Some(g) => self.ring_range((r, &g), fallback),
            None => super::linear_bounds((self.mf, self.out), (r, s, range), nm1),
        }
    }

    // TRLC-LINKS: REQ-TC-622
    /// Single-compare wraparound-safe disjointness test between a ring `[base, base + len - 1]`
    /// and a unit-step linear range `[lin, lin + nm1]`: checks `ptr` in bounds (unless already
    /// proven), `len > step` (when `step > 1`), `len - 1 + nm1 < 2^32` (via `AC`), and
    /// `(u32)(base + (len - 1) - lin) >u (len - 1 + nm1)` with zero taken branches on fast path.
    ///
    /// The `AC` test is left out when the trip count (`n_const`) and the ring's length are
    /// constants whose `len - 1 + n - 1` fits in 32 bits.
    pub(super) fn ring_vs_unit_linear(
        &mut self,
        ((ptr, ring), lin, (nm1, n_const)): ((Reg, Ring), Reg, (Reg, Option<u32>)),
        fallback: u32,
    ) {
        let len_const = super::emit::const_reg(self.mf, ring.len).filter(|&c| c > 0);
        let fits = matches!((len_const, n_const), (Some(l), Some(n))
            if (l - 1).checked_add(n - 1).is_some());
        let (lo, len) = (self.as_r(ring.base), self.as_r(ring.len));
        if !ring.in_bounds {
            let off = self.op2(Op2::Sub, (ptr, lo));
            self.jump_if((off, Cc::Ge, len), fallback);
        }
        if ring.step > 1 {
            let s = self.reg();
            self.out.push(MI::Li(s, Imm::Num(ring.step as u32)));
            self.jump_if((len, Cc::Le, s), fallback);
        }
        let g = self.reg();
        self.out.push(MI::Comp(None, Comp::Op1(Op1::Dec, g, len)));
        let lim = self.op2(Op2::Add, (nm1, g));
        if !fits {
            self.out.push(MI::Jump(Some(Cc::Ac), fallback, false));
        }
        let hi = self.op2(Op2::Add, (lo, g));
        let diff = self.op2(Op2::Sub, (hi, lin));
        self.jump_if((diff, Cc::Le, lim), fallback);
    }

    // TRLC-LINKS: REQ-TC-234
    /// Jump to `fallback` unless `[lo1, hi1]` and `[lo2, hi2]` are disjoint (unsigned).
    pub(super) fn disjoint(&mut self, (a, b): ((Reg, Reg), (Reg, Reg)), fallback: u32) {
        let ok = self.mf.new_label();
        self.jump_if((a.1, Cc::Lt, b.0), ok);
        self.jump_if((b.1, Cc::Ge, a.0), fallback);
        self.out.push(MI::Label(ok));
    }
}

/// One side of a ring check: the register copied at entry, its step and offset range (a
/// linear pointer), and its ring if it is one.
pub(super) type Side = (Reg, i64, (i64, i64), Option<Ring>);

/// Accesses with a key ([`super::addr_keys`]: base and step per pass) and the offset range
/// of each keyed base.
pub(super) type Keyed<'a> = (&'a [Option<(Reg, i64)>], &'a BTreeMap<Reg, (i64, i64)>);

/// The accesses of a loop body for pairing: base per access (a ring or a keyed pointer)
/// and whether it is a store.
struct Accesses {
    base: Vec<Option<Reg>>,
    store: Vec<bool>,
}

impl Accesses {
    // TRLC-LINKS: REQ-TC-234
    fn of(body: &[MI], keys: &[Option<(Reg, i64)>], rings: &Rings) -> Accesses {
        let base = (0..body.len()).map(|k| base(&body[k], rings).or(keys[k].map(|x| x.0)));
        Accesses {
            base: base.collect(),
            store: body.iter().map(|mi| matches!(mi, MI::St(..))).collect(),
        }
    }

    // TRLC-LINKS: REQ-TC-234
    /// The normalised base pair of accesses `x` and `y` if a ring check can separate them.
    fn pair(&self, (x, y): (usize, usize), rings: &Rings) -> Option<(Reg, Reg)> {
        let (bx, by) = (self.base[x]?, self.base[y]?);
        let ring = rings.contains_key(&bx) || rings.contains_key(&by);
        let store = self.store[x] || self.store[y];
        (bx != by && ring && store).then(|| super::norm(bx, by))
    }
}

// TRLC-LINKS: REQ-TC-234
/// The pairs of a ring with another base (a ring, or a pointer with a key) that a check can
/// separate: at least one access of the pair is a store.
pub(super) fn ring_pairs(
    body: &[MI],
    (keys, ranges): Keyed,
    (rings, width): (&Rings, i64),
) -> Vec<AliasPair> {
    let acc = Accesses::of(body, keys, rings);
    let n = body.len();
    let all = (0..n).flat_map(|x| (x + 1..n).map(move |y| (x, y)));
    let mut pairs: Vec<(Reg, Reg)> = all.filter_map(|xy| acc.pair(xy, rings)).collect();
    pairs.dedup();
    let mut seen = std::collections::BTreeSet::new();
    pairs.retain(|p| seen.insert(*p));
    let step = |b: Reg| keys.iter().flatten().find(|k| k.0 == b).map_or(0, |k| k.1);
    // The words of a pointer over the loop are computed with a shift (alias::linear_bounds).
    let shifts = |b: Reg| rings.contains_key(&b) || super::alias::pow2_step(step(b));
    pairs.retain(|(b1, b2)| shifts(*b1) && shifts(*b2));
    let range = |b: Reg| ranges.get(&b).copied().unwrap_or((0, 0));
    pairs
        .into_iter()
        .map(|(b1, b2)| AliasPair {
            b1,
            b2,
            s1: step(b1),
            s2: step(b2),
            range1: range(b1),
            range2: range(b2),
            cs: Vec::new(),
            width,
            rings: (of(rings, b1), of(rings, b2)),
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-234
/// The ring of `r`, if it is one.
pub(super) fn of(rings: &Rings, r: Reg) -> Option<Ring> {
    rings.get(&r).copied()
}
