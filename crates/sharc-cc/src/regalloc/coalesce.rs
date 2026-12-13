// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Copy coalescing before register allocation: removes non-interfering copies between
//! virtual registers whose live hulls nest (docs/architecture.md, docs/abi.md).

use super::cfg::{cfg, overlaps, segments};
use crate::carried::Carried;
use crate::mir::{MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// State accumulated while scanning candidate copies in [`coalesce`].
struct CoalesceState<'a> {
    flex: &'a BTreeSet<u32>,
    carried: Carried,
    seg: BTreeMap<Reg, Vec<(usize, usize)>>,
    rep: BTreeMap<Reg, Reg>,
}

impl<'a> CoalesceState<'a> {
    // TRLC-LINKS: REQ-TC-052
    fn find(&self, mut r: Reg) -> Reg {
        while let Some(&x) = self.rep.get(&r) {
            r = x;
        }
        r
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-252
    fn try_merge(&mut self, mf: &mut MFunc, (i, mi): (usize, &MI)) {
        let Some((d, s, copy_def)) = copy_regs(mi, i, &self.carried) else {
            return;
        };
        let (d, s) = (self.find(d), self.find(s));
        let (Reg::V(dn), Reg::V(sn)) = (d, s) else {
            return;
        };
        if !self.can_merge(mf, (dn, sn), copy_def) {
            return;
        }
        let moved = self.seg.remove(&s).unwrap();
        self.seg.get_mut(&d).unwrap().extend(moved);
        self.rep.insert(s, d);
        merge_vreg_attrs(mf, dn, sn);
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-252
    fn can_merge(&self, mf: &MFunc, (dn, sn): (u32, u32), copy_def: Option<usize>) -> bool {
        if !may_merge(mf, (self.flex, &self.carried), (dn, sn)) {
            return false;
        }
        let (Some(sd), Some(ss)) = (self.seg.get(&Reg::V(dn)), self.seg.get(&Reg::V(sn))) else {
            return false;
        };
        if !hulls_nest(sd, ss) {
            return false;
        }
        // Test switch `coalesce_interfering`: interfering copies merged too.
        !interferes(sd, ss, copy_def) || crate::hooks::inject::on("coalesce_interfering")
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-252
/// Copy coalescing before allocation: a copy `d = s` between virtual registers of one
/// class whose live segments do not interfere, and where one live range's hull contains the
/// other's (so the contiguous interval of the linear scan does not grow), is removed by
/// renaming `s` to `d`. This removes most block-parameter (phi) copies. Copies into the
/// old values split off by [`crate::carried::split_carried`] (first) stay; the latch copies of
/// the split registers may merge where only the copy makes them overlap.
pub fn coalesce(mf: &mut MFunc, flex: &BTreeSet<u32>, origin: &mut Vec<Option<usize>>) {
    let carried = crate::carried::split_carried(mf, origin);
    let g = cfg(mf);
    let mut st = CoalesceState {
        flex,
        carried,
        seg: segments(mf, &g),
        rep: BTreeMap::new(),
    };
    for i in 0..mf.insts.len() {
        let mi = mf.insts[i].clone();
        st.try_merge(mf, (i, &mi));
    }
    if st.rep.is_empty() {
        return;
    }
    apply_coalesce(mf, &st, origin);
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-252
fn apply_coalesce(mf: &mut MFunc, st: &CoalesceState, origin: &mut Vec<Option<usize>>) {
    for mi in &mut mf.insts {
        mi.map_regs(&mut |r, _| st.find(r));
    }
    let old = std::mem::take(&mut mf.insts);
    let old_origin = std::mem::take(origin);
    for (mi, o) in old.into_iter().zip(old_origin) {
        if keep_after_coalesce(&mi) {
            mf.insts.push(mi);
            origin.push(o);
        }
    }
}

// TRLC-LINKS: REQ-TC-052
fn keep_after_coalesce(mi: &MI) -> bool {
    !matches!(mi, MI::Mov(None, a, b) | MI::MrCopy(a, b, _) if a == b)
        && !matches!(mi, MI::Modify(a, b, 0) if a == b)
}

// TRLC-LINKS: REQ-TC-052
fn hull(s: &[(usize, usize)]) -> (usize, usize) {
    (
        s.iter().map(|x| x.0).min().unwrap_or(0),
        s.iter().map(|x| x.1).max().unwrap_or(0),
    )
}

// TRLC-LINKS: REQ-TC-052
fn hull_contains(a: (usize, usize), b: (usize, usize)) -> bool {
    a.0 <= b.0 && b.1 <= a.1
}

// TRLC-LINKS: REQ-TC-052
fn hulls_nest(sd: &[(usize, usize)], ss: &[(usize, usize)]) -> bool {
    let (hd, hs) = (hull(sd), hull(ss));
    hull_contains(hd, hs) || hull_contains(hs, hd)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-342
fn merge_vreg_attrs(mf: &mut MFunc, dn: u32, sn: u32) {
    if let Some(m) = merged_pref(mf, dn, sn) {
        mf.prefs.insert(dn, m);
    }
    if mf.wide.contains(&sn) {
        mf.wide.insert(dn);
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-252
/// The registers of a copy `d = s` at `i` that coalescing considers, and the definition
/// position of a split register's latch copy: a plain copy's destination starts with the
/// source's value, so the piece of overlap that begins there is no interference (Chaitin).
fn copy_regs(mi: &MI, i: usize, carried: &Carried) -> Option<(Reg, Reg, Option<usize>)> {
    let copy_def = match mi {
        MI::Mov(None, Reg::V(d), _) if carried.joined.contains(d) => Some(2 * i + 1),
        _ => None,
    };
    match mi {
        MI::Mov(None, d, s) | MI::MrCopy(d, s, _) | MI::Modify(d, s, 0) => Some((*d, *s, copy_def)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-252
/// Whether the virtual registers `d` and `s` may be merged: different, both mergeable, of one
/// class, both or neither a flexible pointer (one that may use DAG2 stays apart from one that
/// may not), and `d` not an old value split off ([`Carried::apart`]).
fn may_merge(mf: &MFunc, (flex, carried): (&BTreeSet<u32>, &Carried), (d, s): (u32, u32)) -> bool {
    let both = prefs_mergeable(mf, d, s) && !carried.apart.contains(&d);
    let alike =
        flex.contains(&d) == flex.contains(&s) && mf.vclass[d as usize] == mf.vclass[s as usize];
    d != s && both && alike
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-252
/// Whether two sets of live segments overlap anywhere but in a piece that starts at
/// `copy_def`, the definition of one of them by a plain copy from the other: there both hold
/// the same value until one is written again, which starts a new segment.
pub fn interferes(a: &[(usize, usize)], b: &[(usize, usize)], copy_def: Option<usize>) -> bool {
    a.iter().any(|x| {
        b.iter().any(|y| {
            let start = x.0.max(y.0);
            overlaps(*x, *y) && Some(start) != copy_def
        })
    })
}

// TRLC-LINKS: REQ-TC-053
/// Whether copies into or out of `v` may be merged: not a register with a preference
/// (multifunction operand groups) nor a circular-buffer index ([`MFunc::circ`]).
fn mergeable(mf: &MFunc, v: u32) -> bool {
    !mf.prefs.contains_key(&v) && !mf.circ.contains(&v)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-342
/// Whether `d` and `s` may be merged as far as preferences and circular buffers go: neither
/// has a preference ([`mergeable`]); or, while multiplier/ALU pairs are scheduled
/// (crate::mfpair), their preferences leave a register in common (a scheduled pair's
/// operand groups would otherwise keep every copy of its operands).
fn prefs_mergeable(mf: &MFunc, d: u32, s: u32) -> bool {
    if mergeable(mf, d) && mergeable(mf, s) {
        return true;
    }
    let circ = mf.circ.contains(&d) || mf.circ.contains(&s);
    let common = merged_pref(mf, d, s).is_none_or(|m| m != 0);
    crate::mfpair::pairing_on() && !circ && common
}

// TRLC-LINKS: REQ-TC-342
/// The register preference of `d` and `s` merged (the registers both allow), if either has
/// one.
fn merged_pref(mf: &MFunc, d: u32, s: u32) -> Option<u16> {
    match (mf.prefs.get(&d), mf.prefs.get(&s)) {
        (None, None) => None,
        (a, b) => Some(a.copied().unwrap_or(0xFFFF) & b.copied().unwrap_or(0xFFFF)),
    }
}
