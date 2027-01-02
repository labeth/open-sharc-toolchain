// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Pointers a SIMD access may not go through because they may lead to external memory.
//!
//! The core of the ADSP-2137x makes SIMD accesses to internal memory only: PGR 4-103 names the
//! ADSP-214xx as the products whose external memory takes part. The compiler cannot know where
//! every pointer leads, so on such a core a loop or a run is paired only where every access goes
//! to internal memory for certain (docs/abi.md "SIMD and external memory"):
//!
//! - the stack, a global this module defines outside the `.ext*` sections, an absolute address
//!   of internal memory, and a parameter that every caller passes into such a global;
//! - with `-finternal-pointers`, also a pointer of unknown origin. A pointer made from an
//!   external address or an `.ext*` object in the same function stays out.
//!
//! The analysis does not follow the control flow: a register is what its definitions make it,
//! wherever they are.

use crate::mir::{Addr, Comp, Imm, MFunc, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// External memory starts here on every bank (ADSP-21371 data sheet, table 5).
const EXTERNAL: u32 = 0x20_0000;
/// Past the last bank (table 5): a larger number is no address.
const EXTERNAL_END: u32 = 0x1000_0000;

/// Where the objects a function names lie.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Places {
    /// SIMD accesses reach external memory: nothing is barred from them, and only the silicon
    /// anomalies ask where an access goes ([`crate::silicon`]).
    pub simd_reaches: bool,
    /// `-finternal-pointers`.
    pub assume_internal: bool,
    /// Globals of this module in internal memory.
    pub near: BTreeSet<String>,
    /// Globals of this module in an `.ext*` section.
    pub far: BTreeSet<String>,
}

impl Places {
    // TRLC-LINKS: REQ-TC-091
    /// The places of the globals of `m`.
    pub fn of(m: &sir::Module, assume_internal: bool) -> Places {
        let external =
            |g: &&sir::Global| g.section.as_deref().is_some_and(|s| s.starts_with(".ext"));
        let (far, near): (Vec<_>, Vec<_>) = m.globals.iter().partition(external);
        let names = |v: Vec<&sir::Global>| v.into_iter().map(|g| g.name.clone()).collect();
        Places {
            simd_reaches: crate::target::cpu().external_simd(),
            assume_internal,
            near: names(near),
            far: names(far),
        }
    }

    // TRLC-LINKS: REQ-TC-091
    /// Whether the absolute address `a` may be external.
    pub fn beyond(&self, a: &Addr) -> bool {
        match a {
            Addr::Abs(s, n) if s.is_empty() => number(*n as u32) == FAR,
            Addr::Abs(s, _) => match self.symbol(s) {
                NEAR => false,
                FAR => true,
                _ => !self.assume_internal,
            },
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-091
    fn symbol(&self, s: &str) -> Origin {
        match () {
            () if self.far.contains(s) => FAR,
            () if self.near.contains(s) => NEAR,
            () => UNKNOWN,
        }
    }
}

/// What a register may be made from: a set of the bits below.
type Origin = u8;
/// A number that is no external address.
const NUMBER: Origin = 1;
const NEAR: Origin = 2;
const FAR: Origin = 4;
const UNKNOWN: Origin = 8;

// TRLC-LINKS: REQ-TC-091
fn number(n: u32) -> Origin {
    if (EXTERNAL..EXTERNAL_END).contains(&n) {
        FAR
    } else {
        NUMBER
    }
}

// TRLC-LINKS: REQ-TC-091
/// The sum of two values: where one is known to be an address, the other is an offset.
fn sum(a: Origin, b: Origin) -> Origin {
    let address = |x: Origin| x & (NEAR | FAR) != 0;
    match (address(a), address(b)) {
        (true, false) => a,
        (false, true) => b,
        _ => a | b,
    }
}

/// The analysis of one function.
struct Scan<'a> {
    mf: &'a MFunc,
    places: &'a Places,
    of: BTreeMap<Reg, Origin>,
}

impl Scan<'_> {
    // TRLC-LINKS: REQ-TC-091
    /// What is known of `r`; nothing yet for a virtual register no definition of which was seen.
    fn get(&self, r: Reg) -> Origin {
        match r {
            Reg::I(6 | 7) => NEAR,
            _ if r.is_virtual() => self.of.get(&r).copied().unwrap_or(0),
            _ => UNKNOWN,
        }
    }

    // TRLC-LINKS: REQ-TC-091
    /// Adds `o` to the origins of `r`; whether that is new.
    fn add(&mut self, r: Reg, o: Origin) -> bool {
        let e = self.of.entry(r).or_default();
        let old = *e;
        *e |= o;
        *e != old
    }

    // TRLC-LINKS: REQ-TC-091
    /// The definitions of `mi` (no bundle) with their origins.
    fn defs(&self, mi: &MI) -> Vec<(Reg, Origin)> {
        let (r, origin) = match mi {
            MI::Li(r, Imm::Num(n)) => (r, number(*n)),
            MI::Li(r, Imm::Sym(s, _)) => (r, self.places.symbol(s)),
            MI::SlotAddr(r, ..) => (r, NEAR),
            MI::Mov(_, r, q) => (r, self.get(*q)),
            MI::Modify(r, q, k) => (r, sum(self.get(*q), number(*k as u32))),
            MI::ModifyM(r, a, b) | MI::Comp(_, Comp::Op2(Op2::Add | Op2::Sub, r, a, b)) => {
                (r, sum(self.get(*a), self.get(*b)))
            }
            _ => return self.other_defs(mi),
        };
        vec![(*r, origin)]
    }

    // TRLC-LINKS: REQ-TC-091
    /// A post-modify step of a pointer stays in its object; everything else (a load, a
    /// call's result) is not known, except that it may carry on an operand's address.
    fn other_defs(&self, mi: &MI) -> Vec<(Reg, Origin)> {
        let (d, u) = mi.defs_uses();
        let far = u.iter().fold(0, |o, r| o | self.get(*r)) & FAR;
        let far = if matches!(mi, MI::Comp(..)) { far } else { 0 };
        let step = |r: &Reg| step_of(mi) == Some(*r);
        d.into_iter()
            .filter(|r| !step(r))
            .map(|r| (r, UNKNOWN | far))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-091
    fn run(&mut self) {
        for (r, g) in &self.mf.objects {
            self.add(*r, self.places.symbol(g));
        }
        while self.pass() {}
    }

    // TRLC-LINKS: REQ-TC-091
    /// Adds what every definition says; whether any of it is new.
    fn pass(&mut self) -> bool {
        let mf = self.mf;
        let mut new = false;
        for mi in mf.insts.iter().flat_map(parts) {
            for (r, o) in self.defs(mi) {
                // The entry's copy of a parameter with a known object.
                new |= !mf.objects.contains_key(&r) && self.add(r, o);
            }
        }
        new
    }

    // TRLC-LINKS: REQ-TC-091
    /// Whether a SIMD access through `r` may leave internal memory.
    fn out_of_reach(&self, r: Reg) -> bool {
        let o = self.get(r);
        let near = self.places.assume_internal || (o != 0 && o & UNKNOWN == 0);
        o & FAR != 0 || !near
    }
}

// TRLC-LINKS: REQ-TC-091
/// The instructions of a bundle, or the instruction itself.
fn parts(mi: &MI) -> &[MI] {
    match mi {
        MI::Multi(v) => v,
        other => std::slice::from_ref(other),
    }
}

// TRLC-LINKS: REQ-TC-091
/// The address of a memory access.
fn address(mi: &MI) -> Option<&Addr> {
    match mi {
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => Some(a),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-091
/// The index register an access steps.
fn step_of(mi: &MI) -> Option<Reg> {
    match address(mi)? {
        Addr::Post(i, _) | Addr::PostImm(i, _) => Some(*i),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-091
/// The index registers of `mf` through which an access may leave internal memory.
pub fn far_pointers(mf: &MFunc) -> BTreeSet<Reg> {
    let asked = |p: &&Places| !p.simd_reaches || p.assume_internal;
    let Some(places) = mf.places.as_ref().filter(asked) else {
        return BTreeSet::new();
    };
    let mut s = Scan {
        mf,
        places,
        of: BTreeMap::new(),
    };
    s.run();
    let base = |mi: &MI| match address(mi)? {
        Addr::Off(i, _) | Addr::Post(i, _) | Addr::PostImm(i, _) | Addr::PreM(_, i) => Some(*i),
        _ => None,
    };
    let bases = mf.insts.iter().flat_map(parts).filter_map(base);
    bases.filter(|r| s.out_of_reach(*r)).collect()
}

// TRLC-LINKS: REQ-TC-091
/// The places of `mf` where some of them are out of a SIMD access's reach.
fn barring(mf: &MFunc) -> Option<&Places> {
    mf.places.as_ref().filter(|p| !p.simd_reaches)
}

// TRLC-LINKS: REQ-TC-091
/// Whether a SIMD access must not go through `r` ([`MFunc::far`]).
pub fn barred(mf: &MFunc, r: &Reg) -> bool {
    barring(mf).is_some() && mf.far.contains(r)
}

// TRLC-LINKS: REQ-TC-091
/// Whether an access of `insts` may leave internal memory where a SIMD access must not:
/// through a register of [`MFunc::far`] or to a global not known to be internal.
pub fn leaves(mf: &MFunc, insts: &[MI]) -> bool {
    let Some(places) = barring(mf) else {
        return false;
    };
    let out = |mi: &MI| match address(mi) {
        Some(Addr::Off(i, _) | Addr::Post(i, _) | Addr::PostImm(i, _) | Addr::PreM(_, i)) => {
            mf.far.contains(i)
        }
        Some(a) => places.beyond(a),
        None => false,
    };
    insts.iter().flat_map(parts).any(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-091
    fn func(assume_internal: bool, insts: Vec<MI>) -> MFunc {
        let set = |s: &str| BTreeSet::from([s.to_string()]);
        MFunc {
            places: Some(Places {
                simd_reaches: false,
                assume_internal,
                near: set("_in"),
                far: set("_ext"),
            }),
            insts,
            ..MFunc::default()
        }
    }

    // TRLC-LINKS: REQ-TC-091
    /// A load through register `r`.
    fn load(r: u32) -> MI {
        MI::Ld(Reg::V(90), false, Addr::PostImm(Reg::V(r), 1))
    }

    // TRLC-LINKS: REQ-TC-091
    #[test]
    fn only_proven_or_assumed_internal_pointers_pair() {
        let v = Reg::V;
        let sym = |s: &str| Imm::Sym(s.into(), 0);
        let insts = vec![
            MI::Li(v(1), sym("_in")),
            MI::Li(v(2), sym("_ext")),
            MI::Li(v(3), sym("_other")),
            MI::Mov(None, v(4), Reg::R(4)),
            // The external address plus an unknown index, and the internal global plus it.
            MI::Li(v(10), Imm::Num(0x0408_0000)),
            MI::Comp(None, Comp::Op2(Op2::Add, v(5), v(10), v(4))),
            MI::Comp(None, Comp::Op2(Op2::Add, v(6), v(4), v(1))),
            MI::Li(v(7), Imm::Num(0xB_8000)),
            // Either of the two globals.
            MI::Mov(None, v(8), v(1)),
            MI::Mov(None, v(8), v(2)),
        ];
        let all: Vec<MI> = insts.into_iter().chain((1..9).map(load)).collect();
        let far = |assume| far_pointers(&func(assume, all.clone()));
        let regs = |r: &[u32]| r.iter().map(|r| Reg::V(*r)).collect::<BTreeSet<_>>();
        assert_eq!(far(false), regs(&[2, 3, 4, 5, 8]));
        assert_eq!(far(true), regs(&[2, 5, 8]));
    }

    // TRLC-LINKS: REQ-TC-091
    #[test]
    fn a_target_with_external_simd_has_no_far_pointer() {
        let mf = MFunc {
            insts: vec![MI::Li(Reg::V(1), Imm::Num(0x20_0000)), load(1)],
            ..MFunc::default()
        };
        assert!(far_pointers(&mf).is_empty() && !leaves(&mf, &mf.insts));
    }
}
