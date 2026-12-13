// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! S-register homes of loop invariants (part of [`super::shome`]): a SIMD region in a `DO`
//! loop copies its broadcast inputs into their PEy halves at every `SimdOn` (`Sd = Rs`). When
//! neither `d` nor `s` changes in the loop, the copy moves before the `DO`, into a SIMD
//! start and end of its own, and runs once per loop instead of once per iteration.
//!
//! The PEy half of `d` then has to survive the whole loop: no call (S0-S15 are scratch), no
//! other copy into `d`, no `Swap` of `d`, no write of `d` in the loop. `d` is read in the
//! loop and not written there, so it is live in the whole loop and keeps one register, which
//! no SIMD region in the loop writes. If the allocator spills or splits `d`, the allocation
//! starts again with `d`'s copies left in the loop (the `keep` set).

use crate::mir::{MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// A loop's copies that move: `(d, s)` pairs, and the index of its `DO`.
struct Hoist {
    at: usize,
    pairs: Vec<(Reg, Reg)>,
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
/// Moves the invariant SIMD-start copies of every `DO` loop of `mf` before it (except copies
/// into the registers in `keep`). Returns the indices of the new SIMD starts in the new code
/// and the indices of the old code where instructions went in (two before each).
pub(super) fn hoist(mf: &mut MFunc, keep: &BTreeSet<Reg>) -> (BTreeSet<usize>, Vec<usize>) {
    let (at, _) = crate::simd::simd_states(mf);
    let plans: Vec<Hoist> = loops(mf)
        .into_iter()
        .filter(|&(a, _)| at[a] == Some(false))
        .filter_map(|lp| plan(mf, lp, keep))
        .collect();
    if std::env::var_os("SHARC_CC_SHOME_TRACE").is_some() {
        let n: Vec<usize> = plans.iter().map(|h| h.pairs.len()).collect();
        eprintln!("shloop {}: keep {} hoisted {:?}", mf.name, keep.len(), n);
    }
    apply(mf, &plans)
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// The `(DO, loop end)` index pairs of `mf`.
fn loops(mf: &MFunc) -> Vec<(usize, usize)> {
    let mut ends: BTreeMap<u32, usize> = BTreeMap::new();
    for (i, mi) in mf.insts.iter().enumerate() {
        if let MI::LoopEnd(l) = mi {
            ends.insert(*l, i);
        }
    }
    mf.insts
        .iter()
        .enumerate()
        .filter_map(|(a, mi)| match mi {
            MI::Do(_, l) => Some((a, *ends.get(l)?)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// The copies of loop `a..=b` that move (see the module documentation).
fn plan(mf: &MFunc, (a, b): (usize, usize), keep: &BTreeSet<Reg>) -> Option<Hoist> {
    let body = &mf.insts[a..=b];
    if body.iter().any(clobbers_pey) {
        return None;
    }
    let written = written(body);
    let mut src: BTreeMap<Reg, BTreeSet<Reg>> = BTreeMap::new();
    for (d, s) in body.iter().flat_map(copies) {
        src.entry(d).or_default().insert(s);
    }
    let pairs: Vec<(Reg, Reg)> = src
        .into_iter()
        .filter(|(d, s)| s.len() == 1 && !keep.contains(d))
        .filter_map(|(d, s)| Some((d, s.into_iter().next()?)))
        .filter(|&(d, s)| invariant(&written, d) && invariant(&written, s))
        .collect();
    (!pairs.is_empty()).then_some(Hoist { at: a, pairs })
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// Whether `mi` may write PEy halves the analysis does not see: calls and inline assembly.
fn clobbers_pey(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Call(_) | MI::CallInd(_) | MI::Asm(_) | MI::Raw(..) | MI::JumpInd(..) | MI::Ret
    )
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// The registers `body` writes, a `Swap` operand counting as written in both halves.
fn written(body: &[MI]) -> BTreeSet<Reg> {
    let mut out = BTreeSet::new();
    for mi in body {
        out.extend(mi.defs_uses().0);
        if let MI::Swap(x, y) = mi {
            out.extend([*x, *y]);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// Whether virtual register `r` keeps its value through a loop that writes `written`.
fn invariant(written: &BTreeSet<Reg>, r: Reg) -> bool {
    matches!(r, Reg::V(_)) && !written.contains(&r)
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// The SIMD-start copies of `mi`.
fn copies(mi: &MI) -> Vec<(Reg, Reg)> {
    match mi {
        MI::SimdOn(c, _) => c.clone(),
        _ => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// `mf` with the copies of `plans` moved (module documentation).
fn apply(mf: &mut MFunc, plans: &[Hoist]) -> (BTreeSet<usize>, Vec<usize>) {
    let by_at: BTreeMap<usize, &Hoist> = plans.iter().map(|h| (h.at, h)).collect();
    let mut active: BTreeMap<u32, &[(Reg, Reg)]> = BTreeMap::new();
    let old = std::mem::take(&mut mf.insts);
    let (mut starts, mut points) = (BTreeSet::new(), Vec::new());
    for (k, mut mi) in old.into_iter().enumerate() {
        if let (Some(h), MI::Do(_, l)) = (by_at.get(&k), &mi) {
            active.insert(*l, &h.pairs);
            starts.insert(mf.insts.len());
            points.push(k);
            mf.insts.push(MI::SimdOn(h.pairs.clone(), 0));
            mf.insts.push(MI::SimdOff(0));
        }
        match &mut mi {
            MI::SimdOn(c, _) => c.retain(|p| !active.values().any(|g| g.contains(p))),
            MI::LoopEnd(l) => {
                active.remove(l);
            }
            _ => {}
        }
        mf.insts.push(mi);
    }
    (starts, points)
}

#[cfg(test)]
mod tests {
    use super::hoist;
    use crate::mir::{Addr, Class, Comp, MFunc, Op2, Reg, MI};
    use std::collections::BTreeSet;

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175
    /// A `DO` loop whose SIMD region copies the invariant `k` and the loaded `a` into their
    /// PEy halves; `extra` goes into the loop body. Returns the function and `k`.
    fn loop_func(extra: Vec<MI>) -> (MFunc, Reg) {
        let mut mf = MFunc {
            name: "shloop".into(),
            ..Default::default()
        };
        let (p, n, k, a, t) = (
            mf.vreg(Class::I1),
            mf.vreg(Class::R),
            mf.vreg(Class::R),
            mf.vreg(Class::R),
            mf.vreg(Class::R),
        );
        mf.insts.push(MI::Mov(None, p, Reg::I(4)));
        mf.insts.push(MI::Ld(n, false, Addr::Off(p, 0)));
        mf.insts.push(MI::Ld(k, false, Addr::Off(p, 1)));
        mf.insts.push(MI::Do(n, 1));
        mf.insts.push(MI::Ld(a, false, Addr::Off(p, 2)));
        mf.insts.extend(extra);
        mf.insts.push(MI::SimdOn(vec![(k, k), (a, a)], 0));
        mf.insts.push(MI::Comp(None, Comp::Op2(Op2::FMul, t, a, k)));
        mf.insts.push(MI::SimdOff(0));
        mf.insts.push(MI::St(t, false, Addr::Off(p, 3)));
        mf.insts.push(MI::LoopEnd(1));
        mf.insts.push(MI::Ret);
        (mf, k)
    }

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175
    /// The invariant's copy moves before the `DO` into a SIMD start of its own; the loaded
    /// value's copy stays. A call or a write of the invariant in the loop keeps it there,
    /// and so does `keep`.
    #[test]
    fn invariant_copy_moves_before_the_loop() {
        let (mut mf, k) = loop_func(Vec::new());
        let (starts, points) = hoist(&mut mf, &BTreeSet::new());
        assert_eq!((starts.len(), points), (1, vec![3]), "\n{}", mf.listing());
        assert_eq!(mf.insts[3], MI::SimdOn(vec![(k, k)], 0));
        assert!(matches!(mf.insts[4], MI::SimdOff(0)) && matches!(mf.insts[5], MI::Do(..)));
        let inner = mf.insts.iter().skip(6).find_map(|m| match m {
            MI::SimdOn(c, _) => Some(c.clone()),
            _ => None,
        });
        assert_eq!(inner.map(|c| c.len()), Some(1));
        for extra in [
            vec![MI::Call("_f".into())],
            vec![MI::Li(k, crate::mir::Imm::Num(0))],
        ] {
            let (mut mf, _) = loop_func(extra.clone());
            assert!(hoist(&mut mf, &BTreeSet::new()).0.is_empty(), "{extra:?}");
        }
        let (mut kept, k) = loop_func(Vec::new());
        assert!(hoist(&mut kept, &BTreeSet::from([k])).0.is_empty());
    }
}
