// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! SIMD mode dataflow along control flow and region cleanliness / stack-access verification.

use crate::mir::{Addr, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-054, REQ-TC-386
fn merge_label(cur: Option<bool>, incoming: Option<&Vec<bool>>) -> (Option<bool>, bool) {
    let mut ins = incoming.cloned().unwrap_or_default();
    if let Some(c) = cur {
        ins.push(c);
    }
    if ins.is_empty() {
        return (cur, false);
    }
    if ins.iter().all(|&x| x) {
        return (Some(true), false);
    }
    if !ins.iter().any(|&x| x) {
        return (Some(false), false);
    }
    (None, true)
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-386
fn record_jump(jumps: &mut BTreeMap<u32, Vec<bool>>, label: u32, cur: Option<bool>) {
    let Some(v) = cur else {
        return;
    };
    let entry = jumps.entry(label).or_default();
    if !entry.contains(&v) {
        entry.push(v);
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-386
fn step_simd_mode(
    mi: &MI,
    cur: Option<bool>,
    jumps: &mut BTreeMap<u32, Vec<bool>>,
) -> Option<bool> {
    match mi {
        MI::SimdOn(..) => cur.map(|_| true),
        MI::SimdOff(_) => cur.map(|_| false),
        MI::Jump(c, l, _) => {
            record_jump(jumps, *l, cur);
            if c.is_none() {
                None
            } else {
                cur
            }
        }
        MI::Ret | MI::Rti | MI::RestoreRet(_) | MI::JumpInd(..) => None,
        _ => cur,
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-386
fn simd_pass(insts: &[MI], at: &mut [Option<bool>], jumps: &mut BTreeMap<u32, Vec<bool>>) -> bool {
    let mut mixed = false;
    let mut cur: Option<bool> = Some(false);
    for (mi, slot) in insts.iter().zip(at.iter_mut()) {
        if let MI::Label(l) = mi {
            let (next, m) = merge_label(cur, jumps.get(l));
            cur = next;
            mixed |= m;
        }
        *slot = cur;
        cur = step_simd_mode(mi, cur, jumps);
    }
    mixed
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-386
/// SIMD mode before each instruction along the control flow (`None`: unreachable or
/// inconsistent; a merge of SIMD and SISD paths is `None` too).
pub(crate) fn simd_states(mf: &MFunc) -> (Vec<Option<bool>>, bool) {
    let mut mixed = false;
    let mut at = vec![None; mf.insts.len()];
    let mut jumps = BTreeMap::new();
    for _ in 0..4 {
        mixed = simd_pass(&mf.insts, &mut at, &mut jumps);
    }
    (at, mixed)
}

// TRLC-LINKS: REQ-TC-386
/// Final check of finished code: no stack access (a spill slot, or a word addressed from the
/// frame pointer I6 or the stack pointer I7) executes in SIMD mode, where it would also move
/// the next word for PEy (PGR table 6-4) and overwrite a neighbouring slot, a saved register
/// or the return address. Modes are taken along the control flow ([`simd_states`]; an unknown
/// mode counts as SIMD). Independent of how the allocator and the later passes placed the code.
pub fn check_stack_free(mf: &MFunc) -> Result<(), String> {
    let (at, mixed) = simd_states(mf);
    for (k, mi) in mf.insts.iter().enumerate() {
        let on = at[k].unwrap_or(mixed) && !matches!(mi, MI::SimdOn(..));
        if let Some(a) = on.then(|| stack_access(mi)).flatten() {
            return Err(format!(
                "{}: stack access in SIMD mode (it moves two words): {}",
                mf.name,
                a.asm(&mf.name)
            ));
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-386
/// Whether `mi` (or a part of it) accesses the stack.
pub(crate) fn stack_access_of(mi: &MI) -> bool {
    stack_access(mi).is_some()
}

// TRLC-LINKS: REQ-TC-386
/// The first stack access of `mi` (in a multifunction instruction, any of its parts).
fn stack_access(mi: &MI) -> Option<&MI> {
    match mi {
        MI::Multi(v) => v.iter().find_map(stack_access),
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => {
            stack_addr(a).then_some(mi)
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-386
/// Whether `a` addresses the stack: a spill slot, or a word from I6 or I7.
fn stack_addr(a: &Addr) -> bool {
    match a {
        Addr::Slot(..) => true,
        Addr::Off(r, _) | Addr::Post(r, _) | Addr::PostImm(r, _) | Addr::PreM(_, r) => {
            matches!(r, Reg::I(6 | 7))
        }
        Addr::Abs(..) => false,
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-386
fn in_region_forward(mf: &MFunc, simd_at: &[Option<bool>], target: (usize, u32)) -> bool {
    let (k, label) = target;
    mf.insts
        .iter()
        .position(|m| matches!(m, MI::Label(x) if *x == label))
        .is_some_and(|t| simd_at[t] == Some(true) && simd_at[k] == Some(true))
}

// TRLC-LINKS: REQ-TC-386
fn is_region_safe_addr(a: &Addr) -> bool {
    !matches!(a, Addr::Slot(..) | Addr::Off(Reg::I(6), _) | Addr::Abs(..))
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-386
fn is_region_allowed_op(mi: &MI) -> bool {
    matches!(
        mi,
        MI::SimdOff(_)
            | MI::Comp(..)
            | MI::Mov(..)
            | MI::Li(Reg::R(_), crate::mir::Imm::Num(_))
            | MI::Modify(..)
            | MI::ModifyM(..)
            | MI::Do(..)
            | MI::LoopEnd(_)
            | MI::Label(_)
            | MI::Multi(_)
            | MI::Use(_)
            | MI::Def(_)
            | MI::Loc(..)
            | MI::FromS(..)
            | MI::Swap(..)
            | MI::Nop
            | MI::Bit(_, crate::mir::Sys::Mode1, crate::mir::RND32)
    )
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-386
fn dump_unclean_region(mf: &MFunc, mi: &MI) {
    if std::env::var_os("SHARC_CC_DUMP").is_none() {
        return;
    }
    eprintln!("simd region not clean: {:?}", mi);
    if std::env::var_os("SHARC_CC_DUMP_REGION").is_some() {
        eprintln!("{}", mf.listing());
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-386
fn inst_clean_in_simd(
    mf: &MFunc,
    (simd_at, pairs): (&[Option<bool>], &BTreeSet<u32>),
    item: (usize, &MI),
) -> bool {
    let (k, mi) = item;
    match mi {
        MI::Ld(_, false, Addr::Slot(s, 0)) | MI::St(_, false, Addr::Slot(s, 0))
            if pairs.contains(s) =>
        {
            true
        }
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => {
            is_region_safe_addr(a)
        }
        MI::Jump(None, l, false) if in_region_forward(mf, simd_at, (k, *l)) => true,
        MI::MrCopy(..) => false,
        _ if is_region_allowed_op(mi) => true,
        m => {
            dump_unclean_region(mf, m);
            false
        }
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-386
/// After allocation: a SIMD region must not contain stack accesses (spill code would move
/// two words in SIMD mode), except the accesses of spill slots that become 2-word slots of
/// the pair-spill area (crate::pairspill), when a register is free to address it.
pub fn regions_clean(mf: &MFunc) -> bool {
    // SIMD mode at each instruction, along the control flow: a pipelined loop's paths
    // join with unconditional jumps between SIMD regions. Such a jump tests no condition,
    // so SIMD mode does not change it (PGR 4-94); a jump from a region must arrive in
    // one (and a jump from SISD code in SISD code).
    let (simd_at, mixed) = simd_states(mf);
    if mixed {
        return false;
    }
    // Spill slots that become 2-word slots of the pair-spill area (crate::pairspill).
    let pairs = crate::pairspill::pair_slots(mf);
    for (k, mi) in mf.insts.iter().enumerate() {
        let on = simd_at[k] == Some(true) && !matches!(mi, MI::SimdOn(..));
        if on && !inst_clean_in_simd(mf, (&simd_at, &pairs), (k, mi)) {
            return false;
        }
    }
    crate::pairspill::placeable(mf, &pairs)
}

#[cfg(test)]
mod stack_tests {
    use super::*;

    /// A latch copy through a spilled register (as in trk's region on agent/integ7: the spill
    /// store `DM(-2, I6) = R15` also wrote S15 over the return address at `DM(-1, I6)`), in
    /// SIMD mode when `simd`.
    fn latch_copy(simd: bool) -> MFunc {
        let mut insts = vec![
            MI::Ld(Reg::R(15), false, Addr::Off(Reg::I(4), 171)),
            MI::St(Reg::R(15), false, Addr::Off(Reg::I(6), -2)),
            MI::Ld(Reg::R(15), false, Addr::Off(Reg::I(6), -2)),
            MI::St(Reg::R(15), false, Addr::Off(Reg::I(4), 169)),
        ];
        if simd {
            insts.insert(0, MI::SimdOn(Vec::new(), 0));
            insts.push(MI::SimdOff(0));
        }
        insts.push(MI::Ret);
        MFunc {
            name: "_computetrk".into(),
            insts,
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-386
    /// Seeded: the stack store in the SIMD region is refused with its instruction; the same
    /// code in SISD mode, and a region of only non-stack accesses, are accepted.
    #[test]
    fn stack_access_in_simd_mode_is_refused() {
        assert_eq!(check_stack_free(&latch_copy(false)), Ok(()));
        let e = check_stack_free(&latch_copy(true)).unwrap_err();
        assert!(e.contains("DM(-2, I6)"), "{e}");
        let mut clean = latch_copy(true);
        clean.insts.retain(|m| {
            !matches!(
                m,
                MI::St(_, _, Addr::Off(Reg::I(6), _)) | MI::Ld(_, _, Addr::Off(Reg::I(6), _))
            )
        });
        assert_eq!(check_stack_free(&clean), Ok(()));
        let mut multi = latch_copy(true);
        multi.insts[2] = MI::Multi(vec![multi.insts[2].clone()]);
        assert!(check_stack_free(&multi).is_err());
    }
}
