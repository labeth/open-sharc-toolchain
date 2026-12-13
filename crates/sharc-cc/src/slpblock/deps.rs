// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Run-local address spans, non-escaping `noalias` disjointness and dependence edges for
//! [`super`]: extends [`crate::addrspan`] with `ModifyM` (`MODIFY(base, idx)`), `Min` (mirror
//! wrap writes), reaching definitions inside a straight-line run (such as hard-wired `M4`
//! reloads before a mirrored tap), and disjointness between a non-escaping `noalias N`
//! parameter's object and pointers not derived from it (such as `inputs[0]` / `outputs[k]`).

use crate::mir::{Addr, Comp, Imm, MFunc, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// The values a register or address can hold: `root + [lo, hi]` (`root` `None`: absolute).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Span {
    pub(super) root: Option<Reg>,
    pub(super) lo: i64,
    pub(super) hi: i64,
}

impl Span {
    // TRLC-LINKS: REQ-TC-352
    fn exact(root: Option<Reg>, v: i64) -> Span {
        Span { root, lo: v, hi: v }
    }

    // TRLC-LINKS: REQ-TC-352
    /// Sum of two spans, at most one rooted.
    fn plus(self, o: Span) -> Option<Span> {
        let root = match (self.root, o.root) {
            (Some(_), Some(_)) => return None,
            (a, b) => a.or(b),
        };
        Some(Span {
            root,
            lo: self.lo.checked_add(o.lo)?,
            hi: self.hi.checked_add(o.hi)?,
        })
    }

    // TRLC-LINKS: REQ-TC-352
    /// Minimum of two unrooted spans: `min(a, b) in [min(a.lo, b.lo), min(a.hi, b.hi)]`.
    fn min_of(self, o: Span) -> Option<Span> {
        (self.root.is_none() && o.root.is_none()).then_some(Span {
            root: None,
            lo: self.lo.min(o.lo),
            hi: self.hi.min(o.hi),
        })
    }

    // TRLC-LINKS: REQ-TC-352
    /// Rooted at a register and at least `k` words above it.
    pub(super) fn rooted_from(&self, k: i64) -> bool {
        self.root.is_some() && self.lo >= k
    }
}

/// A non-escaping `noalias` parameter: its extent in words and every register derived from it.
#[derive(Clone, Debug)]
struct PrivateRoot {
    extent: i64,
    derived: BTreeSet<Reg>,
}

/// Function-wide span analysis with non-escaping `noalias` roots.
#[derive(Clone)]
pub(super) struct RunSpans<'a> {
    mf: &'a MFunc,
    defs: crate::addrspan::Defs,
    private: BTreeMap<Reg, PrivateRoot>,
}

const DEPTH: u32 = 8;

impl<'a> RunSpans<'a> {
    // TRLC-LINKS: REQ-TC-352, REQ-TC-540
    pub(super) fn new(mf: &'a MFunc) -> RunSpans<'a> {
        RunSpans::with_defs(mf, crate::addrspan::defs_of(mf))
    }

    // TRLC-LINKS: REQ-TC-352, REQ-TC-540
    pub(super) fn with_defs(mf: &'a MFunc, defs: crate::addrspan::Defs) -> RunSpans<'a> {
        let private = find_private_roots(mf, &defs);
        RunSpans { mf, defs, private }
    }

    // TRLC-LINKS: REQ-TC-470
    /// Keys of non-escaping `noalias` roots (for [`super::memo`]).
    pub(super) fn private_keys(&self) -> Vec<(Reg, i64)> {
        self.private.iter().map(|(r, p)| (*r, p.extent)).collect()
    }

    // TRLC-LINKS: REQ-TC-352
    pub(super) fn orig_spans(&self) -> crate::addrspan::Spans<'a> {
        crate::addrspan::Spans::with_defs(self.mf, self.defs.clone())
    }

    // TRLC-LINKS: REQ-TC-352
    fn circular(&self, r: Reg) -> bool {
        matches!(r, Reg::V(n) if self.mf.circ.contains(&n))
    }

    // TRLC-LINKS: REQ-TC-352
    fn value(&self, r: Reg, depth: u32) -> Option<Span> {
        let d = match self.defs.get(&r).map(Vec::as_slice) {
            Some(&[d]) => d,
            _ => return None,
        };
        if depth == 0 {
            return None;
        }
        self.def_span(&self.mf.insts[d], r, depth - 1)
    }

    // TRLC-LINKS: REQ-TC-352
    fn def_span(&self, mi: &MI, r: Reg, depth: u32) -> Option<Span> {
        match mi {
            MI::Mov(None, _, s) if s.is_virtual() => self.value(*s, depth),
            MI::Mov(None, _, _) => Some(Span::exact(Some(r), 0)),
            MI::Li(_, Imm::Num(n)) => Some(Span::exact(None, i64::from(*n as i32))),
            MI::Modify(_, s, c) => self.modified((r, *s), (*c).into(), depth),
            MI::ModifyM(_, s, m) => self.modified_m((r, *s, *m), depth),
            MI::Comp(None, c) => self.comp_span(c, depth),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-352
    fn comp_span(&self, c: &Comp, depth: u32) -> Option<Span> {
        match c {
            Comp::Op2(Op2::And, _, a, b) => mask_span(self.value(*a, depth), self.value(*b, depth)),
            Comp::Op2(Op2::Add, _, a, b) => self.value(*a, depth)?.plus(self.value(*b, depth)?),
            Comp::Op2(Op2::Min, _, a, b) => self.value(*a, depth)?.min_of(self.value(*b, depth)?),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-352
    fn modified(&self, (r, s): (Reg, Reg), c: i64, depth: u32) -> Option<Span> {
        if self.circular(r) || self.circular(s) {
            return None;
        }
        self.value(s, depth)?.plus(Span::exact(None, c))
    }

    // TRLC-LINKS: REQ-TC-352
    fn modified_m(&self, (r, s, m): (Reg, Reg, Reg), depth: u32) -> Option<Span> {
        if self.circular(r) || self.circular(s) || self.circular(m) {
            return None;
        }
        self.value(s, depth)?.plus(self.value(m, depth)?)
    }

    // TRLC-LINKS: REQ-TC-352
    /// Function-wide span of `a` (used by [`super::fuse`] and [`super::gather`]).
    pub(super) fn of(&self, a: &Addr) -> Option<Span> {
        addr_span(a, &|r| self.value(r, DEPTH))
    }

    // TRLC-LINKS: REQ-TC-352
    /// Per-instruction spans of a straight-line run, tracking reaching definitions inside it.
    pub(super) fn run_spans(&self, ops: &[MI]) -> Vec<Option<Span>> {
        let mut local: BTreeMap<Reg, Option<Span>> = BTreeMap::new();
        let mut out = Vec::with_capacity(ops.len());
        for mi in ops {
            let sp = addr_of(mi).and_then(|(a, _)| addr_span(a, &|r| lookup(self, &local, r)));
            out.push(sp);
            self.step_local(mi, &mut local);
        }
        out
    }

    // TRLC-LINKS: REQ-TC-352
    fn step_local(&self, mi: &MI, local: &mut BTreeMap<Reg, Option<Span>>) {
        let sp = self.local_def_span(mi, local);
        let defs = mi.defs_uses().0;
        if let (Some((d, val)), 1) = (sp, defs.len()) {
            local.insert(d, val);
        } else {
            for r in defs {
                local.insert(r, None);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-595
    fn local_def_span(
        &self,
        mi: &MI,
        local: &BTreeMap<Reg, Option<Span>>,
    ) -> Option<(Reg, Option<Span>)> {
        let get = |r: Reg| lookup(self, local, r);
        match mi {
            MI::Mov(None, d, s) if s.is_virtual() => Some((*d, get(*s))),
            MI::Li(d, Imm::Num(n)) => Some((*d, Some(Span::exact(None, i64::from(*n as i32))))),
            MI::Modify(d, s, c) => Some((*d, self.local_mod((*d, *s, *c), get(*s)))),
            MI::ModifyM(d, s, m) => Some((*d, self.local_mod_m((*d, *s, *m), (get(*s), get(*m))))),
            MI::Comp(None, Comp::Op2(op, d, a, b)) => local_op2(*op, *d, (get(*a), get(*b))),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-595
    fn local_mod(&self, (d, s, c): (Reg, Reg, i32), sp: Option<Span>) -> Option<Span> {
        (!self.circular(d) && !self.circular(s))
            .then(|| sp?.plus(Span::exact(None, i64::from(c))))
            .flatten()
    }

    // TRLC-LINKS: REQ-TC-595
    fn local_mod_m(
        &self,
        (d, s, m): (Reg, Reg, Reg),
        (sp, mp): (Option<Span>, Option<Span>),
    ) -> Option<Span> {
        let linear = !self.circular(d) && !self.circular(s) && !self.circular(m);
        linear.then(|| sp?.plus(mp?)).flatten()
    }

    // TRLC-LINKS: REQ-TC-352
    /// Whether two accesses (with their computed spans) provably touch different words.
    pub(super) fn apart_access(&self, a: (&Addr, Option<Span>), b: (&Addr, Option<Span>)) -> bool {
        if let (Some(x), Some(y)) = (a.1, b.1) {
            if self.apart(&x, &y) {
                return true;
            }
        }
        self.private_disjoint(a.1, b.0) || self.private_disjoint(b.1, a.0)
    }

    // TRLC-LINKS: REQ-TC-352
    /// Two spans certainly touch different words (same root apart, or `noalias` extent).
    pub(super) fn apart(&self, a: &Span, b: &Span) -> bool {
        if a.root == b.root {
            return a.hi < b.lo || b.hi < a.lo;
        }
        self.owns(a, b) || self.owns(b, a)
    }

    // TRLC-LINKS: REQ-TC-352
    fn owns(&self, a: &Span, b: &Span) -> bool {
        self.in_noalias(a) && b.root.is_none_or(|r| self.mf.noalias.contains_key(&r))
    }

    // TRLC-LINKS: REQ-TC-352
    fn in_noalias(&self, s: &Span) -> bool {
        let n = s.root.and_then(|r| self.mf.noalias.get(&r));
        n.is_some_and(|n| s.lo >= 0 && s.hi < i64::from(*n))
    }

    // TRLC-LINKS: REQ-TC-352
    /// `span` lies strictly inside a non-escaping `noalias` parameter `p`'s object and `other`
    /// names no register derived from `p`.
    fn private_disjoint(&self, span: Option<Span>, other: &Addr) -> bool {
        let Some(s) = span else { return false };
        let Some(root) = s.root else { return false };
        let Some(pr) = self.private.get(&root) else {
            return false;
        };
        if s.lo < 0 || s.hi >= pr.extent {
            return false;
        }
        addr_regs(other)
            .into_iter()
            .all(|r| !pr.derived.contains(&r))
    }
}

// TRLC-LINKS: REQ-TC-352
fn lookup(spans: &RunSpans, local: &BTreeMap<Reg, Option<Span>>, r: Reg) -> Option<Span> {
    match local.get(&r) {
        Some(v) => *v,
        None => spans.value(r, DEPTH),
    }
}

// TRLC-LINKS: REQ-TC-352
fn mask_span(a: Option<Span>, b: Option<Span>) -> Option<Span> {
    let k = [a, b]
        .into_iter()
        .flatten()
        .find(|s| s.root.is_none() && s.lo == s.hi && s.lo >= 0)?;
    Some(Span {
        root: None,
        lo: 0,
        hi: k.lo,
    })
}

// TRLC-LINKS: REQ-TC-352
fn addr_span(a: &Addr, get: &dyn Fn(Reg) -> Option<Span>) -> Option<Span> {
    match a {
        Addr::Off(p, o) => get(*p)?.plus(Span::exact(None, (*o).into())),
        Addr::PreM(m, i) => get(*m)?.plus(get(*i)?),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-352
fn addr_regs(a: &Addr) -> Vec<Reg> {
    match a {
        Addr::Off(p, _) | Addr::PostImm(p, _) => vec![*p],
        Addr::Post(p, m) | Addr::PreM(p, m) => vec![*p, *m],
        Addr::Abs(..) | Addr::Slot(..) => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-352
pub(super) fn addr_of(mi: &MI) -> Option<(&Addr, bool)> {
    match mi {
        MI::Ld(_, _, a) | MI::LdC(_, _, a) => Some((a, false)),
        MI::St(_, _, a) | MI::StC(_, _, a) => Some((a, true)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-595
fn local_op2(op: Op2, d: Reg, (a, b): (Option<Span>, Option<Span>)) -> Option<(Reg, Option<Span>)> {
    let sp = match op {
        Op2::And => mask_span(a, b),
        Op2::Add => a.and_then(|x| x.plus(b?)),
        Op2::Min => a.and_then(|x| x.min_of(b?)),
        _ => return None,
    };
    Some((d, sp))
}

// TRLC-LINKS: REQ-TC-595
/// Finds every `noalias N` parameter of `mf` whose value and derived registers never escape
/// to memory, calls, physical registers or inline assembly.
fn find_private_roots(mf: &MFunc, defs: &crate::addrspan::Defs) -> BTreeMap<Reg, PrivateRoot> {
    if mf.noalias.is_empty()
        || mf
            .insts
            .iter()
            .any(|m| matches!(m, MI::Asm(_) | MI::Raw(_)))
    {
        return BTreeMap::new();
    }
    mf.noalias
        .iter()
        .filter_map(|(&root, &ext)| private_root_of(mf, defs, (root, ext)))
        .collect()
}

// TRLC-LINKS: REQ-TC-595
fn private_root_of(
    mf: &MFunc,
    defs: &crate::addrspan::Defs,
    (root, extent): (Reg, u32),
) -> Option<(Reg, PrivateRoot)> {
    if !root.is_virtual() || defs.get(&root).is_none_or(|v| v.len() != 1) {
        return None;
    }
    let derived = non_escaping_derived(mf, root)?;
    Some((
        root,
        PrivateRoot {
            extent: i64::from(extent),
            derived,
        },
    ))
}

// TRLC-LINKS: REQ-TC-595
/// Transitive set of virtual registers derived from `root`, or `None` if any escapes.
fn non_escaping_derived(mf: &MFunc, root: Reg) -> Option<BTreeSet<Reg>> {
    let mut derived = BTreeSet::from([root]);
    loop {
        let before = derived.len();
        if !mf.insts.iter().all(|mi| check_use_safe(mi, &mut derived)) {
            return None;
        }
        if derived.len() == before {
            return Some(derived);
        }
    }
}

// TRLC-LINKS: REQ-TC-595
/// Checks whether `mi`'s uses of registers in `derived` are non-escaping, adding any virtual
/// destination that carries a derived pointer.
fn check_use_safe(mi: &MI, derived: &mut BTreeSet<Reg>) -> bool {
    if !mi.defs_uses().1.iter().any(|r| derived.contains(r)) {
        return true;
    }
    if let Some(ok) = check_mem_safe(mi, derived) {
        return ok;
    }
    match mi {
        MI::Mov(None, d, s) | MI::Modify(d, s, _) => check_copy_safe((*d, *s), derived),
        MI::ModifyM(d, s, m) => check_mod_m((*d, *s, *m), derived),
        MI::Comp(None, c) => check_comp_safe(c, derived),
        MI::Use(_) | MI::Def(_) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-595
fn check_mem_safe(mi: &MI, derived: &BTreeSet<Reg>) -> Option<bool> {
    match mi {
        MI::Ld(_, _, a) | MI::LdC(_, _, a) => Some(addr_use_only(a, derived)),
        MI::St(v, _, a) | MI::StC(v, _, a) => {
            Some(!derived.contains(v) && addr_use_only(a, derived))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-595
fn check_copy_safe((d, s): (Reg, Reg), derived: &mut BTreeSet<Reg>) -> bool {
    derived.contains(&s) && derive_virtual(d, derived)
}

// TRLC-LINKS: REQ-TC-595
fn check_mod_m((d, s, m): (Reg, Reg, Reg), derived: &mut BTreeSet<Reg>) -> bool {
    derived.contains(&s) && !derived.contains(&m) && derive_virtual(d, derived)
}

// TRLC-LINKS: REQ-TC-595
fn check_comp_safe(c: &Comp, derived: &mut BTreeSet<Reg>) -> bool {
    match c {
        Comp::Op2(Op2::Add, d, a, b) => {
            (derived.contains(a) ^ derived.contains(b)) && derive_virtual(*d, derived)
        }
        Comp::Op2(Op2::Sub, d, a, b) => {
            derived.contains(a) && !derived.contains(b) && derive_virtual(*d, derived)
        }
        Comp::Comp(..) | Comp::CompU(..) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-595
fn derive_virtual(d: Reg, derived: &mut BTreeSet<Reg>) -> bool {
    if d.is_virtual() {
        derived.insert(d);
        true
    } else {
        false
    }
}

// TRLC-LINKS: REQ-TC-595
fn addr_use_only(a: &Addr, derived: &BTreeSet<Reg>) -> bool {
    match a {
        Addr::PreM(_, m) | Addr::Post(_, m) => !derived.contains(m),
        _ => true,
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-595
/// Register, memory and flag dependences of a straight-line run, refining
/// [`crate::blockdeps::deps`] by dropping memory-only edges that [`RunSpans`] proves disjoint.
pub(super) fn deps(
    (ops, fl): (&[MI], crate::blockdeps::FlagsAfter),
    spans: &RunSpans,
    run_sp: &[Option<Span>],
) -> Vec<(usize, usize)> {
    let orig = crate::addrspan::Spans::with_defs(spans.mf, spans.defs.clone());
    let mut out = crate::blockdeps::deps(ops, fl, &orig);
    out.retain(|&ab| !false_mem_edge((ops, run_sp), spans, ab));
    out
}

// TRLC-LINKS: REQ-TC-356, REQ-TC-595
/// Register and memory dependences of `ops`, refining [`crate::blockdeps::data_deps`].
pub(super) fn data_deps(
    ops: &[MI],
    spans: &RunSpans,
    run_sp: &[Option<Span>],
) -> Vec<(usize, usize)> {
    let orig = crate::addrspan::Spans::with_defs(spans.mf, spans.defs.clone());
    let mut out = crate::blockdeps::data_deps(ops, &orig);
    out.retain(|&ab| !false_mem_edge((ops, run_sp), spans, ab));
    out
}

// TRLC-LINKS: REQ-TC-595
/// Whether edge `(a, b)` is purely a conservative memory edge between two accesses that
/// [`RunSpans::apart_access`] proves touch different words (and has no register or flag edge).
fn false_mem_edge(
    (ops, run_sp): (&[MI], &[Option<Span>]),
    spans: &RunSpans,
    (a, b): (usize, usize),
) -> bool {
    let (Some((aa, sa)), Some((ab, sb))) = (addr_of(&ops[a]), addr_of(&ops[b])) else {
        return false;
    };
    let apart = (sa || sb) && spans.apart_access((aa, run_sp[a]), (ab, run_sp[b]));
    apart && !flag_or_reg_dep(&ops[a], &ops[b])
}

// TRLC-LINKS: REQ-TC-595
fn flag_or_reg_dep(ma: &MI, mb: &MI) -> bool {
    if crate::blockdeps::reads_flags(ma) || crate::blockdeps::reads_flags(mb) {
        return true;
    }
    let ((da, ua), (db, ub)) = (ma.defs_uses(), mb.defs_uses());
    da.iter().any(|r| db.contains(r) || ub.contains(r)) || ua.iter().any(|r| db.contains(r))
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-356
/// The flag groups `mi` reads ([`crate::blockdeps::flag_groups_read`]).
pub(super) fn flags_read(mi: &MI) -> Vec<u8> {
    crate::blockdeps::flag_groups_read(mi)
}
