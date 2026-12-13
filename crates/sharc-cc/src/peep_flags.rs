// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Local flag and redundant-spill peepholes after register allocation:
//! 1. Drop `d2 = PASS x` immediately following `x = a OR/AND/XOR b` (PGR 3-20:
//!    bitwise ALU ops set identical `AZ, AN, AV, AC` flags to `PASS`) when `d2 == x`
//!    or `d2` is dead before its next write.
//! 2. Drop dead overwritten frame/window stores (`DM(off, base) = r1` followed by
//!    `DM(off, base) = r2` in the same basic block with no intervening aliasing
//!    access or base modification, only on private stack/window bases so MMIO
//!    volatile stores are never touched).

use crate::mir::{Addr, Comp, MFunc, Op1, Op2, Reg, MI};
use std::collections::BTreeSet;

// TRLC-LINKS: REQ-TC-600
/// Runs redundant-PASS and dead-frame-store elimination on `mf`.
pub(super) fn run(mf: &mut MFunc) {
    drop_redundant_bitwise_pass(mf);
    drop_dead_frame_stores(mf);
}

// TRLC-LINKS: REQ-TC-600
fn bitwise_def(mi: &MI) -> Option<Reg> {
    match mi {
        MI::Comp(None, Comp::Op2(Op2::Or | Op2::And | Op2::Xor, d @ Reg::R(_), ..)) => Some(*d),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
fn is_plain_pass(mi: &MI) -> Option<(Reg, Reg)> {
    match mi {
        MI::Comp(None, Comp::Op1(Op1::Pass, d @ Reg::R(_), x @ Reg::R(_))) => Some((*d, *x)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
/// Whether `mi` is a control-flow, mode, or opaque boundary that ends a straight-line run.
fn is_boundary(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Label(_)
            | MI::Jump(..)
            | MI::JumpInd(..)
            | MI::Call(_)
            | MI::CallInd(_)
            | MI::Ret
            | MI::Rti
            | MI::RestoreRet(_)
            | MI::Do(..)
            | MI::LoopEnd(_)
            | MI::SimdOn(..)
            | MI::SimdOff(_)
            | MI::Raw(_)
            | MI::Asm { .. }
            | MI::Multi(_)
    )
}

// TRLC-LINKS: REQ-TC-600
fn clobbers_bitwise_flags(mi: &MI, r: Reg) -> bool {
    is_boundary(mi) || matches!(mi, MI::Comp(..)) || mi.defs_uses().0.contains(&r)
}

// TRLC-LINKS: REQ-TC-600
fn is_uncond_def(mi: &MI, r: Reg) -> bool {
    let cond = matches!(mi, MI::Comp(Some(_), _) | MI::Mov(Some(_), ..));
    !cond && mi.defs_uses().0.contains(&r)
}

// TRLC-LINKS: REQ-TC-600
/// Whether `r` is overwritten before being read within the rest of the current basic block.
fn dead_locally(insts: &[MI], start: usize, r: Reg) -> bool {
    for mi in &insts[start..] {
        if is_boundary(mi) || mi.defs_uses().1.contains(&r) {
            return false;
        }
        if is_uncond_def(mi, r) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-600
fn simd_step(mi: &MI, simd: bool) -> Option<bool> {
    match mi {
        MI::SimdOn(..) => Some(true),
        MI::SimdOff(_) => Some(false),
        _ => simd.then_some(true),
    }
}

// TRLC-LINKS: REQ-TC-600
fn pass_is_redundant(insts: &[MI], k: usize, active: Option<Reg>) -> bool {
    let (Some(a), Some((d2, x))) = (active, is_plain_pass(&insts[k])) else {
        return false;
    };
    x == a && (d2 == a || dead_locally(insts, k + 1, d2))
}

// TRLC-LINKS: REQ-TC-600
fn remove_indices(insts: &mut Vec<MI>, indices: Vec<usize>) {
    for k in indices.into_iter().rev() {
        insts.remove(k);
    }
}

// TRLC-LINKS: REQ-TC-600
/// Removes `d2 = PASS x` whose ALU flags are already set identically by an earlier
/// `x = a OR/AND/XOR b` in the same basic block (outside SIMD).
fn drop_redundant_bitwise_pass(mf: &mut MFunc) {
    let mut simd = false;
    let mut active: Option<Reg> = None;
    let mut drop_idx = Vec::new();
    for (k, mi) in mf.insts.iter().enumerate() {
        if let Some(next_simd) = simd_step(mi, simd) {
            simd = next_simd;
            active = None;
            continue;
        }
        if let Some(d) = bitwise_def(mi) {
            active = Some(d);
            continue;
        }
        if pass_is_redundant(&mf.insts, k, active) {
            drop_idx.push(k);
            continue;
        }
        if active.is_some_and(|r| clobbers_bitwise_flags(mi, r)) {
            active = None;
        }
    }
    remove_indices(&mut mf.insts, drop_idx);
}

// TRLC-LINKS: REQ-TC-600
/// Private stack-frame base registers (`I6`, `I7`, and frame-anchored window registers).
fn frame_bases(mf: &MFunc) -> BTreeSet<Reg> {
    let mut s = BTreeSet::from([Reg::I(6), Reg::I(7)]);
    for w in &mf.windows {
        if matches!(w.1, Reg::I(6 | 7)) && !matches!(w.0, Reg::I(6 | 7)) {
            s.insert(w.0);
        }
    }
    s
}

// TRLC-LINKS: REQ-TC-600
fn frame_store_key(mi: &MI, bases: &BTreeSet<Reg>) -> Option<(bool, Reg, i32)> {
    match *mi {
        MI::St(_, pm, Addr::Off(b, o)) if bases.contains(&b) => Some((pm, b, o)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
fn off_aliases(
    (pm, base, off): (bool, Reg, i32),
    (apm, ab, ao): (bool, Reg, i32),
    bases: &BTreeSet<Reg>,
) -> bool {
    if apm != pm || !bases.contains(&ab) {
        return false;
    }
    ab != base || ao == off
}

// TRLC-LINKS: REQ-TC-600
fn mem_access_interferes(mi: &MI, key: (bool, Reg, i32), bases: &BTreeSet<Reg>) -> bool {
    match *mi {
        MI::Ld(_, pm, Addr::Off(b, o)) | MI::St(_, pm, Addr::Off(b, o)) => {
            off_aliases(key, (pm, b, o), bases)
        }
        MI::Ld(_, pm, _) | MI::LdC(_, pm, _) | MI::St(_, pm, _) | MI::StC(_, pm, _) => pm == key.0,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-600
/// Whether `mi` may read `(pm, base, off)` or modify `base` (frame privacy already holds).
fn interferes_frame_slot(mi: &MI, key: (bool, Reg, i32), bases: &BTreeSet<Reg>) -> bool {
    if is_boundary(mi) || mi.defs_uses().0.contains(&key.1) {
        return true;
    }
    mem_access_interferes(mi, key, bases)
}

// TRLC-LINKS: REQ-TC-600
fn is_overwritten_frame_store(insts: &[MI], k: usize, bases: &BTreeSet<Reg>) -> bool {
    let Some(key) = frame_store_key(&insts[k], bases) else {
        return false;
    };
    for mi in &insts[k + 1..] {
        if frame_store_key(mi, bases) == Some(key) {
            return true;
        }
        if interferes_frame_slot(mi, key, bases) {
            return false;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-600
/// Drops private frame/window stores immediately overwritten in the same basic block
/// with no intervening load or base modification (outside SIMD).
fn drop_dead_frame_stores(mf: &mut MFunc) {
    if !crate::slotfill::frame_private(mf) {
        return;
    }
    let bases = frame_bases(mf);
    let mut simd = false;
    let mut drop_idx = Vec::new();
    for (k, mi) in mf.insts.iter().enumerate() {
        if let Some(next_simd) = simd_step(mi, simd) {
            simd = next_simd;
            continue;
        }
        if is_overwritten_frame_store(&mf.insts, k, &bases) {
            drop_idx.push(k);
        }
    }
    remove_indices(&mut mf.insts, drop_idx);
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-600
    #[test]
    fn drops_redundant_pass_after_or() {
        let mut mf = MFunc {
            name: "t".into(),
            insts: vec![
                MI::Comp(None, Comp::Op2(Op2::Or, Reg::R(4), Reg::R(4), Reg::R(2))),
                MI::Comp(None, Comp::Op1(Op1::Pass, Reg::R(4), Reg::R(4))),
                MI::Jump(Some(crate::mir::Cc::Ne), 1, false),
            ],
            ..Default::default()
        };
        run(&mut mf);
        assert_eq!(mf.insts.len(), 2);
        assert!(matches!(
            mf.insts[1],
            MI::Jump(Some(crate::mir::Cc::Ne), 1, false)
        ));
    }

    // TRLC-LINKS: REQ-TC-600
    #[test]
    fn drops_dead_overwritten_frame_store() {
        let mut mf = MFunc {
            name: "t".into(),
            insts: vec![
                MI::St(Reg::R(8), false, Addr::Off(Reg::I(6), -5)),
                MI::Mov(Some(crate::mir::Cc::Lt), Reg::R(8), Reg::R(11)),
                MI::Ld(Reg::R(0), false, Addr::Off(Reg::I(6), -1)),
                MI::St(Reg::R(8), false, Addr::Off(Reg::I(6), -5)),
                MI::Ret,
            ],
            ..Default::default()
        };
        run(&mut mf);
        assert_eq!(mf.insts.len(), 4);
        assert!(matches!(
            mf.insts[0],
            MI::Mov(Some(crate::mir::Cc::Lt), Reg::R(8), Reg::R(11))
        ));
    }
}
