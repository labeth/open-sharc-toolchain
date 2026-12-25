// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Memory address analysis and run-time alias checks for modulo-scheduled hardware loops
//! (docs/architecture.md, PGR 6-9, PGR 9-17).

use super::emit::PlanCx;
use super::ring;
use crate::mir::{Addr, Cc, Class, Comp, Imm, MFunc, Op1, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// How two different base registers are known not to alias in a versioned loop.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Indep {
    /// Same step: accesses of different iterations never meet (those of one iteration
    /// may: an in-place loop with two pointers to one array).
    Window,
    /// No access through one base meets one through the other.
    Full,
}

pub(super) type Assume = BTreeMap<(Reg, Reg), Indep>;

/// What is known about registers at a loop's entry for the memory dependence test.
#[derive(Clone, Default)]
pub(super) struct MSteps {
    /// Modify registers holding a known constant (register, value).
    pub(super) m: BTreeMap<Reg, i64>,
    /// Pointers that hold the same address as another one at the entry and step alike in
    /// every iteration (`split_post_modify`): their accesses are compared as the other's.
    pub(super) twin: BTreeMap<Reg, Reg>,
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-1522
/// A modify register, allocated or not yet.
fn is_m(mf: &MFunc, r: Reg) -> bool {
    matches!(r, Reg::M(_)) || matches!(mf.class_of(r), Some(Class::M1 | Class::M2))
}

// TRLC-LINKS: REQ-TC-053
/// The constants that the straight-line code before the loop at `d` loads into modify
/// registers (`Mk = c`, for example the stride lane pairing sets in M4 and M12 before its
/// SIMD region, crate::slp), so that post-modifies by them are constant steps too. The walk
/// goes back to the first label, call or jump; a register written any other way on the way
/// is unknown.
pub(super) fn msteps(mf: &MFunc, d: usize) -> MSteps {
    let mut known: BTreeMap<Reg, i64> = BTreeMap::new();
    let mut other: BTreeSet<Reg> = BTreeSet::new();
    for mi in mf.insts[..d].iter().rev() {
        match mi {
            MI::Label(_)
            | MI::Call(..)
            | MI::CallInd(..)
            | MI::Jump(..)
            | MI::JumpInd(..)
            | MI::Raw(..)
            | MI::Asm(..)
            | MI::Do(..)
            | MI::LoopEnd(_) => break,
            MI::Li(m, Imm::Num(c)) if is_m(mf, *m) && !other.contains(m) => {
                known.entry(*m).or_insert(*c as i32 as i64);
            }
            _ => other.extend(mi.defs_uses().0.into_iter().filter(|r| is_m(mf, *r))),
        }
    }
    for (m, c) in px_step_regs(mf) {
        known.entry(m).or_insert(c);
    }
    MSteps {
        m: known,
        twin: BTreeMap::new(),
    }
}

// TRLC-LINKS: REQ-TC-1561
/// The modify registers that hold the step of a 40-bit access for the whole function
/// (`postmod::fold_loops` loads them before the outermost loop around the access, out of
/// the walk of [`msteps`]): virtual registers that a PX access post-modifies by and whose
/// only definition is a constant load.
fn px_step_regs(mf: &MFunc) -> BTreeMap<Reg, i64> {
    let step = |mi: &MI| match mi {
        MI::Ld(r, _, Addr::Post(_, m)) | MI::St(r, _, Addr::Post(_, m))
            if crate::bundle::is_px(*r) && m.is_virtual() =>
        {
            Some(*m)
        }
        _ => None,
    };
    let parts = |mi: &MI| match mi {
        MI::Multi(v) => v.iter().filter_map(step).collect(),
        m => step(m).into_iter().collect::<Vec<Reg>>(),
    };
    let regs: BTreeSet<Reg> = mf.insts.iter().flat_map(parts).collect();
    regs.into_iter()
        .filter_map(|m| Some((m, super::emit::const_reg(mf, m)? as i32 as i64)))
        .collect()
}

// TRLC-LINKS: REQ-TC-622
/// Finds distinct pointer bases in `body` that copy the same register in straight-line code
/// before the loop at `d` and step by the exact same constant per iteration, recording each
/// duplicate in `ms.twin` so alias analysis treats them as one base without redundant checks.
pub(super) fn record_entry_twins(mf: &MFunc, (d, body): (usize, &[MI]), ms: &mut MSteps) {
    let orig = entry_copy_origins(mf, d);
    if orig.is_empty() {
        return;
    }
    let keys = addr_keys(mf, body, ms);
    let mut first_for: BTreeMap<(Reg, i64), Reg> = BTreeMap::new();
    for (b, _, step) in keys.into_iter().flatten() {
        let root = orig.get(&b).copied().unwrap_or(b);
        match first_for.get(&(root, step)) {
            Some(&canon) if canon != b => {
                ms.twin.entry(b).or_insert(canon);
            }
            None => {
                first_for.insert((root, step), b);
            }
            _ => {}
        }
    }
}

// TRLC-LINKS: REQ-TC-622
/// Copy origins (`dst -> root_src`) across straight-line instructions reaching `d`.
pub(super) fn entry_copy_origins(mf: &MFunc, d: usize) -> BTreeMap<Reg, Reg> {
    let start = straight_line_start(mf, d);
    let mut orig: BTreeMap<Reg, Reg> = BTreeMap::new();
    for mi in &mf.insts[start..d] {
        step_copy_origin(mi, &mut orig);
    }
    orig
}

// TRLC-LINKS: REQ-TC-622
/// Earliest index `<= d` whose straight-line sequence reaches `d` with no side entry or call.
fn straight_line_start(mf: &MFunc, d: usize) -> usize {
    let mut start = d;
    while start > 0 {
        start -= 1;
        if breaks_straight_line(mf, start) {
            return start + 1;
        }
    }
    0
}

// TRLC-LINKS: REQ-TC-622
fn breaks_straight_line(mf: &MFunc, idx: usize) -> bool {
    match mf.insts[idx] {
        MI::Label(l) => has_non_fallthrough_target(&mf.insts, idx, l),
        MI::Jump(None, l, false) => !matches!(mf.insts.get(idx + 1), Some(MI::Label(x)) if *x == l),
        MI::Call(..) | MI::CallInd(..) | MI::Do(..) | MI::LoopEnd(_) | MI::JumpInd(..) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-622
fn has_non_fallthrough_target(insts: &[MI], idx: usize, l: u32) -> bool {
    insts.iter().enumerate().any(|(k, m)| match *m {
        MI::Jump(None, t, false) if t == l && k + 1 == idx => false,
        MI::Jump(_, t, _) | MI::Do(_, t) | MI::LoopEnd(t) => t == l,
        _ => false,
    })
}

// TRLC-LINKS: REQ-TC-622
fn step_copy_origin(mi: &MI, orig: &mut BTreeMap<Reg, Reg>) {
    let root = |r: Reg| orig.get(&r).copied().unwrap_or(r);
    if let MI::Mov(None, dst, src) = *mi {
        let of = root(src);
        // Where `dst` is `src` or a copy of it, it keeps its value.
        if of != root(dst) {
            overwrite(dst, orig);
            orig.insert(dst, of);
        }
        return;
    }
    for def in mi.defs_uses().0 {
        overwrite(def, orig);
    }
}

// TRLC-LINKS: REQ-TC-622
/// Forgets the value of `reg`. Its copies keep that value, and count as copies of the first.
fn overwrite(reg: Reg, orig: &mut BTreeMap<Reg, Reg>) {
    orig.remove(&reg);
    let heir = orig.iter().find(|(_, root)| **root == reg).map(|(r, _)| *r);
    if let Some(heir) = heir {
        orig.remove(&heir);
        let copies = orig.values_mut().filter(|root| **root == reg);
        copies.for_each(|root| *root = heir);
    }
}

// TRLC-LINKS: REQ-TC-053
/// Canonical order of a base register pair for alias map lookups.
pub(super) fn norm(a: Reg, b: Reg) -> (Reg, Reg) {
    if a <= b {
        (a, b)
    } else {
        (b, a)
    }
}

/// Two bases of a loop body with a store through at least one of them, for a run-time alias
/// check: steps per iteration, word offsets of the accesses (relative to the base's value at
/// the start of the iteration) and the offset differences `o1 - o2` of the access pairs
/// with a store.
#[derive(Clone, Debug)]
pub(super) struct AliasPair {
    pub(super) b1: Reg,
    pub(super) b2: Reg,
    pub(super) s1: i64,
    pub(super) s2: i64,
    pub(super) range1: (i64, i64),
    pub(super) range2: (i64, i64),
    pub(super) cs: Vec<i64>,
    /// Words each access moves (2 in a SIMD loop).
    pub(super) width: i64,
    /// `b1`, `b2` as rings ([`ring`]): their accesses stay in their buffers.
    pub(super) rings: (Option<ring::Ring>, Option<ring::Ring>),
}

// TRLC-LINKS: REQ-TC-053
/// Whether `s` is 0 or a small power-of-two step (so `s * (n - 1)` shifts without a multiply).
pub(super) fn pow2_step(s: i64) -> bool {
    s == 0 || (s.unsigned_abs().is_power_of_two() && s.abs() <= 1 << 16)
}

impl AliasPair {
    // TRLC-LINKS: REQ-TC-146
    pub(super) fn kind(&self) -> Indep {
        if self.rings.0.is_some() || self.rings.1.is_some() {
            Indep::Full
        } else if self.s1 == self.s2 && self.s1.abs() >= self.width {
            Indep::Window
        } else {
            Indep::Full
        }
    }

    // TRLC-LINKS: REQ-TC-146
    /// Whether the test of the offset differences ([`CheckEmit::window_check`]) decides the
    /// pair. Not where an access is wider than the step: accesses at one address then count as
    /// independent, and the words of the whole loop have to be apart.
    pub(super) fn by_window(&self) -> bool {
        let narrow = self.width == 1 || self.s1.abs() >= self.width;
        self.s1 == self.s2 && self.rings == (None, None) && narrow
    }

    // TRLC-LINKS: REQ-TC-053
    /// A check is needed: with one stage no iteration overlaps another, so a `Window`
    /// schedule keeps the original order.
    pub(super) fn needed(&self, stages: i32) -> bool {
        self.kind() == Indep::Full || stages > 1
    }
}

// TRLC-LINKS: REQ-TC-234
/// The constant an M register holds: the ABI constants (0, 1, -1 in M5-M7 and M13-M15) or
/// a constant loaded before the loop.
pub(super) fn const_m_step(m: &Reg, ms: &MSteps) -> Option<i64> {
    match m {
        Reg::M(5) | Reg::M(13) => Some(0),
        Reg::M(6) | Reg::M(14) => Some(1),
        Reg::M(7) | Reg::M(15) => Some(-1),
        _ => ms.m.get(m).copied(),
    }
}

/// Effect of one body instruction on address tracking in [`addr_keys`].
#[derive(Default)]
struct AccessStep {
    key: Option<(Reg, i64)>,
    step: Option<(Reg, i64)>,
    bad: Option<Reg>,
}

// TRLC-LINKS: REQ-TC-053
/// Address offset and pointer step for a single load or store address `a`.
fn addr_step(a: &Addr, cum: &BTreeMap<Reg, i64>, ms: &MSteps) -> AccessStep {
    match a {
        Addr::Off(b, o) => AccessStep {
            key: Some((*b, *cum.get(b).unwrap_or(&0) + *o as i64)),
            ..Default::default()
        },
        Addr::PostImm(b, c) => AccessStep {
            key: Some((*b, *cum.get(b).unwrap_or(&0))),
            step: Some((*b, *c as i64)),
            bad: None,
        },
        Addr::Post(b, m) => match const_m_step(m, ms) {
            Some(c) => AccessStep {
                key: Some((*b, *cum.get(b).unwrap_or(&0))),
                step: Some((*b, c)),
                bad: None,
            },
            None => AccessStep {
                bad: Some(*b),
                ..Default::default()
            },
        },
        _ => AccessStep::default(),
    }
}

// TRLC-LINKS: REQ-TC-053
/// Address key and step contribution of one body instruction `mi`.
fn inst_step(mi: &MI, cum: &BTreeMap<Reg, i64>, ms: &MSteps) -> AccessStep {
    match mi {
        MI::Ld(_, _, a) | MI::St(_, _, a) => addr_step(a, cum, ms),
        MI::Modify(d, s, c) if d == s => AccessStep {
            step: Some((*d, *c as i64)),
            ..Default::default()
        },
        _ => AccessStep::default(),
    }
}

/// Running state of [`addr_keys`] across a loop body.
struct KeyScan<'a> {
    ms: &'a MSteps,
    cum: BTreeMap<Reg, i64>,
    bad: BTreeSet<Reg>,
    raw: Vec<Option<(Reg, i64)>>,
}

impl<'a> KeyScan<'a> {
    // TRLC-LINKS: REQ-TC-053
    /// Records one body instruction's address key, pointer step and non-step writes.
    fn visit(&mut self, mi: &MI) {
        let st = inst_step(mi, &self.cum, self.ms);
        self.bad.extend(st.bad);
        let stepped = st.step.map(|x| x.0);
        for d in mi.defs_uses().0 {
            if Some(d) != stepped {
                self.bad.insert(d);
            }
        }
        if let Some((b, c)) = st.step {
            *self.cum.entry(b).or_insert(0) += c;
        }
        self.raw.push(st.key);
    }

    // TRLC-LINKS: REQ-TC-053
    /// Resolves raw `(base, offset)` entries against valid bases, total steps and twins.
    fn finish(self) -> Vec<Option<(Reg, i64, i64)>> {
        self.raw
            .into_iter()
            .map(|k| {
                k.filter(|(b, _)| !self.bad.contains(b)).map(|(b, o)| {
                    let step = *self.cum.get(&b).unwrap_or(&0);
                    (self.ms.twin.get(&b).copied().unwrap_or(b), o, step)
                })
            })
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-053
/// For each memory access of the body: (base register, offset from the base's value at the
/// start of the iteration, per-iteration step of the base), when the base is only changed by
/// constant post-modifies and `MODIFY(b, c)` within the body. Not a circular-buffer index
/// ([`MFunc::circ`]): its address wraps, so equal offsets are not equal words.
pub(super) fn addr_keys(mf: &MFunc, body: &[MI], ms: &MSteps) -> Vec<Option<(Reg, i64, i64)>> {
    let mut scan = KeyScan {
        ms,
        cum: BTreeMap::new(),
        bad: mf.circ.iter().map(|v| Reg::V(*v)).collect(),
        raw: Vec::new(),
    };
    for mi in body {
        scan.visit(mi);
    }
    scan.finish()
}

/// Ordered pair of accesses through two different bases that a run-time check can separate.
struct PairAccess {
    b1: Reg,
    b2: Reg,
    s1: i64,
    s2: i64,
    c: i64,
    width: i64,
}

// TRLC-LINKS: REQ-TC-053
/// Word offset bounds `[min, max]` touched through each tracked base in one pass.
fn access_ranges(
    body: &[MI],
    keys: &[Option<(Reg, i64, i64)>],
    width: i64,
) -> BTreeMap<Reg, (i64, i64)> {
    let mut ranges: BTreeMap<Reg, (i64, i64)> = BTreeMap::new();
    for (k, mi) in body.iter().enumerate() {
        if !matches!(mi, MI::Ld(..) | MI::St(..)) {
            continue;
        }
        let Some((b, o, _)) = keys[k] else { continue };
        let r = ranges.entry(b).or_insert((o, o));
        r.0 = r.0.min(o);
        r.1 = r.1.max(o + width - 1);
    }
    ranges
}

// TRLC-LINKS: REQ-TC-053
/// Whether two base steps can be tested at run time (equal steps, or both powers of two).
fn steps_compatible(s1: i64, s2: i64) -> bool {
    s1 == s2 || (pow2_step(s1) && pow2_step(s2))
}

// TRLC-LINKS: REQ-TC-053
/// Returns the canonicalised pair access if `body[x]` and `body[y]` form a checkable pair.
fn pair_access(
    body: &[MI],
    keys: &[Option<(Reg, i64, i64)>],
    (x, y, width): (usize, usize, i64),
) -> Option<PairAccess> {
    let (kx, ky) = (keys[x]?, keys[y]?);
    let has_store = matches!(body[x], MI::St(..)) || matches!(body[y], MI::St(..));
    if kx.0 == ky.0 || !has_store || !steps_compatible(kx.2, ky.2) {
        return None;
    }
    let ((b1, o1, s1), (b2, o2, s2)) = if kx.0 <= ky.0 { (kx, ky) } else { (ky, kx) };
    Some(PairAccess {
        b1,
        b2,
        s1,
        s2,
        c: o1 - o2,
        width,
    })
}

// TRLC-LINKS: REQ-TC-053
/// Adds `pa` into `out`, merging offset differences for an already-seen `(b1, b2)` pair.
fn record_alias_pair(out: &mut Vec<AliasPair>, ranges: &BTreeMap<Reg, (i64, i64)>, pa: PairAccess) {
    if let Some(p) = out.iter_mut().find(|p| p.b1 == pa.b1 && p.b2 == pa.b2) {
        if !p.cs.contains(&pa.c) {
            p.cs.push(pa.c);
        }
        return;
    }
    out.push(AliasPair {
        b1: pa.b1,
        b2: pa.b2,
        s1: pa.s1,
        s2: pa.s2,
        range1: ranges[&pa.b1],
        range2: ranges[&pa.b2],
        cs: vec![pa.c],
        width: pa.width,
        rings: (None, None),
    });
}

// TRLC-LINKS: REQ-TC-1524
/// The words an access of `body` moves, for the memory dependence test: the loop's width,
/// and 2 when a long-word move of PX is in it (every access is then taken as two words wide,
/// which only adds dependences).
pub(super) fn mem_width(body: &[MI], cx: &PlanCx) -> i64 {
    if body.iter().any(MI::is_lw) {
        cx.width.max(2)
    } else {
        cx.width
    }
}

// TRLC-LINKS: REQ-TC-053
/// The base pairs of a body that a run-time check can separate (see [`alias_check`]).
pub(super) fn alias_pairs(mf: &MFunc, body: &[MI], cx: &PlanCx) -> Vec<AliasPair> {
    let (ms, width) = (&cx.ms, mem_width(body, cx));
    let keys = addr_keys(mf, body, ms);
    let ranges = access_ranges(body, &keys, width);
    let mut out: Vec<AliasPair> = Vec::new();
    let pairs = (0..body.len()).flat_map(|x| (x + 1..body.len()).map(move |y| (x, y)));
    for (x, y) in pairs {
        if let Some(pa) = pair_access(body, &keys, (x, y, width)) {
            record_alias_pair(&mut out, &ranges, pa);
        }
    }
    let rings = ring::rings(mf, (cx.span.0, body), ms);
    let keyed: Vec<Option<(Reg, i64)>> = keys.iter().map(|k| k.map(|(b, _, s)| (b, s))).collect();
    out.extend(ring::ring_pairs(body, (&keyed, &ranges), (&rings, width)));
    out
}

// TRLC-LINKS: REQ-TC-696
/// Whether the two bases of `p` point into different globals ([`crate::ptr_roots`]; a ring
/// by its buffer's start), so that no run-time test is needed.
pub(super) fn pair_apart(mf: &MFunc, p: &AliasPair) -> bool {
    let b1 = p.rings.0.map_or(p.b1, |g| g.buffer());
    let b2 = p.rings.1.map_or(p.b2, |g| g.buffer());
    crate::ptr_roots::apart_by_objects(mf, b1, b2)
}

/// Emitter for run-time alias guards before a pipelined loop, sharing base-to-R copies and
/// small immediate constants across checks.
pub(super) struct CheckEmit<'a> {
    mf: &'a mut MFunc,
    pre: &'a mut Vec<MI>,
    base_r: BTreeMap<Reg, Reg>,
    consts: BTreeMap<u32, Reg>,
}

impl<'a> CheckEmit<'a> {
    // TRLC-LINKS: REQ-TC-146, REQ-TC-622
    pub(super) fn new(mf: &'a mut MFunc, pre: &'a mut Vec<MI>) -> Self {
        Self {
            mf,
            pre,
            base_r: BTreeMap::new(),
            consts: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-146
    /// Allocates a fresh data register.
    fn reg(&mut self) -> Reg {
        self.mf.vreg(Class::R)
    }

    // TRLC-LINKS: REQ-TC-622
    /// Returns a data register holding `b`, caching the `Mov` across multiple alias checks.
    fn base_as_r(&mut self, b: Reg) -> Reg {
        if let Some(&r) = self.base_r.get(&b) {
            return r;
        }
        let r = self.reg();
        self.pre.push(MI::Mov(None, r, b));
        self.base_r.insert(b, r);
        r
    }

    // TRLC-LINKS: REQ-TC-146, REQ-TC-622
    /// A data register holding the constant `v`, cached across checks in the same guard block.
    fn li(&mut self, v: i64) -> Reg {
        let bits = v as i32 as u32;
        if let Some(&k) = self.consts.get(&bits) {
            return k;
        }
        let k = self.reg();
        self.pre.push(MI::Li(k, Imm::Num(bits)));
        self.consts.insert(bits, k);
        k
    }

    // TRLC-LINKS: REQ-TC-146
    /// `x + v` in a data register (`x` itself for 0).
    fn add_const(&mut self, x: Reg, v: i64) -> Reg {
        if v == 0 {
            return x;
        }
        let k = self.li(v);
        let y = self.reg();
        self.pre.push(MI::Comp(None, Comp::Op2(Op2::Add, y, x, k)));
        y
    }

    // TRLC-LINKS: REQ-TC-146
    /// `diff - c` in a data register (`diff` itself for 0).
    fn sub_const(&mut self, diff: Reg, c: i64) -> Reg {
        if c == 0 {
            return diff;
        }
        let kc = self.li(c);
        let t = self.reg();
        self.pre
            .push(MI::Comp(None, Comp::Op2(Op2::Sub, t, diff, kc)));
        t
    }

    // TRLC-LINKS: REQ-TC-146
    /// The words `[lo, hi]` a base `rb` stepped by `s` per pass touches over a loop of
    /// `nm1 + 1` passes, its accesses at offsets `omin..=omax` of each pass.
    fn linear_bounds(
        &mut self,
        (rb, s, (omin, omax)): (Reg, i64, (i64, i64)),
        nm1: Reg,
    ) -> (Reg, Reg) {
        let span = if s.abs() > 1 {
            let x = self.reg();
            let sh = s.unsigned_abs().trailing_zeros() as i8;
            self.pre
                .push(MI::Comp(None, Comp::Op1(Op1::LshiftI(sh), x, nm1)));
            x
        } else {
            nm1
        };
        let lo = self.add_const(rb, omin);
        let hi = self.add_const(rb, omax);
        let op = match s {
            s if s < 0 => Op2::Sub,
            s if s > 0 => Op2::Add,
            _ => return (lo, hi),
        };
        let y = self.reg();
        let end = if s < 0 { lo } else { hi };
        self.pre.push(MI::Comp(None, Comp::Op2(op, y, end, span)));
        if s < 0 {
            (y, hi)
        } else {
            (lo, y)
        }
    }

    // TRLC-LINKS: REQ-TC-146, REQ-TC-622
    /// Emits the check for one offset difference `c` of a same-step pair: jumps to `fallback`
    /// iff `1 <= |diff - c| <= K` via the single unsigned test `(u32)(|diff - c| - 1) <u K`
    /// (zero taken branch on the fast path; `diff - c == 0` wraps to `u32::MAX >=u K`).
    fn window_offset_check(
        &mut self,
        (p, diff, c): (&AliasPair, Reg, i64),
        (stages, fallback): (i32, u32),
    ) {
        if p.s1 == 0 {
            let kc = self.li(c);
            self.pre.push(MI::Comp(None, Comp::Comp(diff, kc)));
            self.pre.push(MI::Jump(Some(Cc::Eq), fallback, false));
            return;
        }
        let t = self.sub_const(diff, c);
        let a = self.reg();
        self.pre.push(MI::Comp(None, Comp::Op1(Op1::Abs, a, t)));
        let a1 = self.reg();
        self.pre.push(MI::Comp(None, Comp::Op1(Op1::Dec, a1, a)));
        let kk = self.li((stages as i64 - 1) * p.s1.abs() + p.width - 1);
        self.pre.push(MI::Comp(None, Comp::CompU(a1, kk)));
        self.pre.push(MI::Jump(Some(Cc::Lt), fallback, false));
    }

    // TRLC-LINKS: REQ-TC-146
    /// The [`alias_check`] of two bases with the same step: every offset difference `c` of
    /// the pair is 0 or farther than the pipeline reorders.
    fn window_check(&mut self, p: &AliasPair, (r1, r2, stages, fallback): (Reg, Reg, i32, u32)) {
        let diff = self.reg();
        self.pre
            .push(MI::Comp(None, Comp::Op2(Op2::Sub, diff, r2, r1)));
        for &c in &p.cs {
            self.window_offset_check((p, diff, c), (stages, fallback));
        }
    }

    // TRLC-LINKS: REQ-TC-146
    /// Emits the disjoint-range check for two linear pointers over `nm1 + 1` passes.
    fn linear_disjoint(&mut self, p: &AliasPair, (r1, r2, nm1, fallback): (Reg, Reg, Reg, u32)) {
        let (lo1, hi1) = self.linear_bounds((r1, p.s1, p.range1), nm1);
        let (lo2, hi2) = self.linear_bounds((r2, p.s2, p.range2), nm1);
        let ok = self.mf.new_label();
        self.pre.push(MI::Comp(None, Comp::Comp(hi1, lo2)));
        self.pre.push(MI::Jump(Some(Cc::Lt), ok, false));
        self.pre.push(MI::Comp(None, Comp::Comp(hi2, lo1)));
        self.pre.push(MI::Jump(Some(Cc::Ge), fallback, false));
        self.pre.push(MI::Label(ok));
    }
}

// TRLC-LINKS: REQ-TC-146
/// The words `[lo, hi]` a base `rb` stepped by `s` per pass touches over a loop of
/// `nm1 + 1` passes, its accesses at offsets `omin..=omax` of each pass.
pub(super) fn linear_bounds(
    (mf, pre): (&mut MFunc, &mut Vec<MI>),
    spec: (Reg, i64, (i64, i64)),
    nm1: Reg,
) -> (Reg, Reg) {
    CheckEmit::new(mf, pre).linear_bounds(spec, nm1)
}

// TRLC-LINKS: REQ-TC-146, REQ-TC-622
/// Emits the run-time test that the accesses through `p.b1` and `p.b2` do not meet in the
/// pipelined schedule of `stages` stages, branching to `fallback` (the original loop) if
/// they may. Pointer values are those at loop entry; `n` is the trip count.
pub(super) fn alias_check(
    em: &mut CheckEmit<'_>,
    p: &AliasPair,
    (n, stages, fallback): (Reg, i32, u32),
) {
    if p.by_window() {
        let (r1, r2) = (em.base_as_r(p.b1), em.base_as_r(p.b2));
        em.window_check(p, (r1, r2, stages, fallback));
        return;
    }
    let nm1 = em.reg();
    em.pre.push(MI::Comp(None, Comp::Op1(Op1::Dec, nm1, n)));
    if p.rings != (None, None) {
        let n_const = super::emit::const_reg(em.mf, n).filter(|&c| c > 0);
        ring_alias_check(em, p, ((nm1, n_const), fallback));
        return;
    }
    let (r1, r2) = (em.base_as_r(p.b1), em.base_as_r(p.b2));
    em.linear_disjoint(p, (r1, r2, nm1, fallback));
}

// TRLC-LINKS: REQ-TC-622
/// Emits the disjointness guard for an [`AliasPair`] involving at least one circular buffer.
/// `n_const` is the trip count when it is a known constant above 0 (`nm1` = its value - 1).
fn ring_alias_check(
    em: &mut CheckEmit<'_>,
    p: &AliasPair,
    ((nm1, n_const), fallback): ((Reg, Option<u32>), u32),
) {
    let side_reg = |em: &mut CheckEmit<'_>, b: Reg, g: Option<ring::Ring>| {
        if g.is_some_and(|x| x.in_bounds) {
            b
        } else {
            em.base_as_r(b)
        }
    };
    let r1 = side_reg(em, p.b1, p.rings.0);
    let r2 = side_reg(em, p.b2, p.rings.1);
    let mut out = ring::Pre {
        mf: em.mf,
        out: em.pre,
    };
    if let Some((ring, lin_r, 1, (0, 0))) = single_ring_pair(p, (r1, r2)) {
        out.ring_vs_unit_linear((ring, lin_r, (nm1, n_const)), fallback);
        return;
    }
    let a = out.side((r1, p.s1, p.range1, p.rings.0), nm1, fallback);
    let b = out.side((r2, p.s2, p.range2, p.rings.1), nm1, fallback);
    out.disjoint((a, b), fallback);
}

/// Unpacked `(ring_side, linear_reg, linear_step, linear_range)` for a single-ring pair.
type SingleRingPair = ((Reg, ring::Ring), Reg, i64, (i64, i64));

// TRLC-LINKS: REQ-TC-622
/// Unpacks a `(ring, linear)` pair when exactly one side of `p` is a ring.
fn single_ring_pair(p: &AliasPair, (r1, r2): (Reg, Reg)) -> Option<SingleRingPair> {
    match p.rings {
        (Some(g), None) => Some(((r1, g), r2, p.s2, p.range2)),
        (None, Some(g)) => Some(((r2, g), r1, p.s1, p.range1)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053
/// Whether run-time alias checks for `pairs` cost less than a kernel `saved` instructions
/// shorter saves over `trip` passes (each check about 11 cycles for the first offset
/// difference of a pair, 6 for each further one: alias_check, measured on conv_cmac.c).
/// SIMD loops only: their checks are new with the strides of crate::slp and their passes
/// short; SISD loops keep versioning whenever the kernel is shorter. `test`: the cycles of
/// the trip-count test the schedule adds ([`trip_test`]).
pub(super) fn versioning_pays(pairs: &[AliasPair], saved: i32, (trip, test): (i32, i64)) -> bool {
    let cost: i64 = pairs.iter().map(|p| 3 + 5 * p.cs.len() as i64).sum();
    i64::from(saved) * i64::from(trip) > cost + test
}

// TRLC-LINKS: REQ-TC-053
/// Cycles of the trip-count test a pipelined loop of `stages` stages needs when its count is
/// not a known constant (`if n < S goto fallback`: the constant, the compare and the
/// not-taken jump after it, 4; the kernel count `n - (S - 1)`, 1), for [`versioning_pays`].
pub(super) fn trip_test(stages: i32, counted: bool) -> i64 {
    if stages > 1 && !counted {
        5
    } else {
        0
    }
}
