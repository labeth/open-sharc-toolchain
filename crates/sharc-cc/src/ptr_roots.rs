// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The global a pointer register points into, for the memory order checks of lane pairing
//! ([`crate::slp`]): a register whose every definition is the address of one global
//! (`I = _sym`), a copy or MODIFY of a register rooted at that global, or a post-modify step
//! of itself, points into that global (the C rule `sir::jam` also uses: pointer arithmetic
//! stays within its object). Accesses through pointers rooted at different globals touch
//! different words.

use crate::mir::{Addr, Imm, MFunc, Reg, MI};

#[derive(PartialEq)]
enum Object {
    Global(String),
    Slot(u32),
}

impl Object {
    // TRLC-LINKS: REQ-TC-241
    fn global(self) -> Option<String> {
        match self {
            Self::Global(s) => Some(s),
            Self::Slot(_) => None,
        }
    }
}

/// What one definition says about the register's root.
enum Def {
    /// A step of the register itself (post-modify, `MODIFY(I, x)`): no new root.
    Step,
    /// Derived from this register (copy, MODIFY of another register).
    From(Reg),
    Base(Object),
    Unknown,
}

// TRLC-LINKS: REQ-TC-241
fn def_kind(mi: &MI, r: Reg) -> Def {
    match mi {
        MI::Li(_, Imm::Sym(s, _)) => Def::Base(Object::Global(s.clone())),
        MI::SlotAddr(_, slot, _) => Def::Base(Object::Slot(*slot)),
        MI::Mov(None, _, q) | MI::Modify(_, q, _) | MI::ModifyM(_, q, _) if *q == r => Def::Step,
        MI::Mov(None, _, q) | MI::Modify(_, q, _) | MI::ModifyM(_, q, _) => Def::From(*q),
        _ if post_modifies(mi, r) => Def::Step,
        _ => Def::Unknown,
    }
}

// TRLC-LINKS: REQ-TC-241
/// Whether `mi` is an access that steps its pointer `r` and does not load `r`.
fn post_modifies(mi: &MI, r: Reg) -> bool {
    match mi {
        MI::Ld(x, _, Addr::Post(i, _) | Addr::PostImm(i, _))
        | MI::LdC(x, _, Addr::Post(i, _) | Addr::PostImm(i, _)) => *i == r && *x != r,
        MI::St(_, _, Addr::Post(i, _) | Addr::PostImm(i, _))
        | MI::StC(_, _, Addr::Post(i, _) | Addr::PostImm(i, _)) => *i == r,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-241
/// The instructions of `mf`, bundles flattened.
fn flat(mf: &MFunc) -> impl Iterator<Item = &MI> {
    mf.insts.iter().flat_map(|mi| match mi {
        MI::Multi(v) => v.iter().collect::<Vec<_>>(),
        other => vec![other],
    })
}

// TRLC-LINKS: REQ-TC-241
/// The global `r` points into, if every definition of `r` in `mf` roots it there.
pub fn root(mf: &MFunc, r: Reg) -> Option<String> {
    root_at(mf, r, (6, false)).and_then(Object::global)
}

// TRLC-LINKS: REQ-TC-696, REQ-TC-1604
/// [`root`], also rooting the parameters of a specialised copy at the globals every caller
/// passes ([`MFunc::objects`]).
pub fn root_by_objects(mf: &MFunc, r: Reg) -> Option<String> {
    root_at(mf, r, (6, true)).and_then(Object::global)
}

// TRLC-LINKS: REQ-TC-241, REQ-TC-696
/// [`root`] searching `depth` copies deep; with `objects`, a parameter of a specialised copy
/// that every caller passes into one global ([`MFunc::objects`]) is rooted there.
fn root_at(mf: &MFunc, r: Reg, (depth, objects): (u32, bool)) -> Option<Object> {
    if depth == 0 {
        return None;
    }
    if let Some(g) = mf.objects.get(&r).filter(|_| objects) {
        return Some(Object::Global(g.clone()));
    }
    defs_root(mf, r, (depth, objects))
}

// TRLC-LINKS: REQ-TC-241
/// The single global or stack slot that all definitions derive from.
fn defs_root(mf: &MFunc, r: Reg, (depth, objects): (u32, bool)) -> Option<Object> {
    let mut out = None;
    for mi in flat(mf).filter(|mi| mi.defs_uses().0.contains(&r)) {
        let s = match def_kind(mi, r) {
            Def::Step => continue,
            Def::Base(s) => s,
            Def::From(q) => root_at(mf, q, (depth - 1, objects))?,
            Def::Unknown => return None,
        };
        if out.as_ref().is_some_and(|o| *o != s) {
            return None;
        }
        out = Some(s);
    }
    out
}

// TRLC-LINKS: REQ-TC-241
/// Accesses through `a` and `b` touch different words: both rooted, at different globals.
pub fn apart(mf: &MFunc, a: Reg, b: Reg) -> bool {
    match (root(mf, a), root(mf, b)) {
        (Some(x), Some(y)) => x != y,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-696
/// [`apart`], also rooting the parameters of a specialised copy at their globals
/// ([`MFunc::objects`]). Lane packing and its validator use only global names.
pub fn apart_by_objects(mf: &MFunc, a: Reg, b: Reg) -> bool {
    matches!((root_by_objects(mf, a), root_by_objects(mf, b)), (Some(x), Some(y)) if x != y)
}

// TRLC-LINKS: REQ-TC-696
/// The pipeliner can also distinguish two local arrays. Offsets within a
/// single slot are deliberately not a proof of separate objects.
pub fn streams_apart(mf: &MFunc, a: Reg, b: Reg) -> bool {
    match (root_at(mf, a, (6, true)), root_at(mf, b, (6, true))) {
        (Some(Object::Global(x)), Some(Object::Global(y))) => x != y,
        (Some(Object::Slot(x)), Some(Object::Slot(y))) => x != y,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::Addr;

    // TRLC-LINKS: REQ-TC-241
    #[test]
    fn roots_follow_copies_and_steps() {
        let mut mf = MFunc::default();
        let (p, q, r, x) = (Reg::V(1), Reg::V(2), Reg::V(3), Reg::V(4));
        mf.insts = vec![
            MI::Li(p, Imm::Sym("_a".into(), 0)),
            MI::Mov(None, q, p),
            MI::Modify(q, q, 3),
            MI::Ld(x, false, Addr::PostImm(q, 2)),
            MI::Li(r, Imm::Sym("_b".into(), 4)),
        ];
        assert_eq!(root(&mf, q).as_deref(), Some("_a"));
        assert!(apart(&mf, q, r));
        // A second definition from another global: no root.
        mf.insts.push(MI::Mov(None, q, r));
        assert_eq!(root(&mf, q), None);
        assert!(!apart(&mf, q, r));
        // Loaded pointers have no root.
        mf.insts.push(MI::Ld(p, false, Addr::Off(r, 0)));
        assert_eq!(root(&mf, p), None);
    }

    // TRLC-LINKS: REQ-TC-696
    #[test]
    fn local_streams_need_distinct_slots_on_every_path() {
        let (p, q, r) = (Reg::V(1), Reg::V(2), Reg::V(3));
        let mut mf = MFunc {
            insts: vec![
                MI::SlotAddr(p, 0, 0),
                MI::Mov(None, q, p),
                MI::Modify(q, q, 1),
                MI::SlotAddr(r, 1, 0),
            ],
            ..Default::default()
        };
        assert!(streams_apart(&mf, q, r));
        assert!(!streams_apart(&mf, q, p));
        mf.insts.push(MI::SlotAddr(q, 1, 4));
        assert!(!streams_apart(&mf, q, r));
    }
}
