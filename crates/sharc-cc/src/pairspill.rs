// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! SIMD pair spills (REQ-TC-385, REQ-TC-386): a spill slot that the allocator accesses in
//! SIMD mode becomes a 2-word slot of a dedicated pair-spill area, reached through an index
//! register that addresses nothing else (not the frame pointer I6 or the stack pointer I7).
//!
//! In SIMD mode a data move also moves the next word for PEy (PGR table 6-4): a store writes
//! Rx to word o and Sx to word o + 1, a load reads both back. In the area both words belong to
//! the slot, so a SIMD spill stores and reloads a lane pair in one instruction and overwrites
//! nothing else (unlike a frame slot, whose next word the frame layout decides).
//!
//! Lane safety: a slot is a pair slot only if every access is a 32-bit DM load or store of a
//! data register at word 0 of a 1-word spill slot, and, when any load runs in SIMD mode, every
//! store does too (so word o + 1 holds the PEy half the reload expects). A SISD reload of a
//! pair slot reads word o only, the PEx half.
//!
//! The area is one frame slot of 2 words per pair slot: its size is fixed at compile time and
//! lies in the function's frame, so it is bounded, part of the stack size the frame reports,
//! and private to each activation (a nested call or an interrupt handler, which runs below I7,
//! never sees it). Its pointer is a DAG1 index register the allocated function does not name:
//! I0, I2, I3, I5 (callee-saved, so the frame saves and restores it, docs/abi.md; their L
//! registers are 0 on entry, so it addresses linearly) or I1 when no region uses the broadcast
//! pointers (crate::slpblock::bdcst). Not I4 (the frame's save-area base and the fast
//! interrupt's shared register), I6/I7 (frame, stack), the register kept free for struct
//! streams (regalloc::reserved), DAG2 (DM accesses use DAG1). Interrupt handlers save every
//! register they use and start with PEYEN clear (docs/abi.md), so the pointer survives them.
//! Off unless `SHARC_CC_SIMD_PAIRSPILL=1`.

use crate::mir::{Addr, Class, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-385, REQ-TC-386
/// Whether SIMD pair spills are on (`SHARC_CC_SIMD_PAIRSPILL=1`, or [`with_pairspill`]).
pub fn enabled() -> bool {
    static ENV: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    FORCE.with(std::cell::Cell::get).unwrap_or_else(|| {
        *ENV.get_or_init(|| std::env::var("SHARC_CC_SIMD_PAIRSPILL").as_deref() == Ok("1"))
    })
}

thread_local! {
    /// [`with_pairspill`]'s setting, over the environment's.
    pub(crate) static FORCE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-385
/// Runs `f` with pair spills on or off (tests).
pub fn with_pairspill<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = FORCE.with(|c| c.replace(Some(on)));
    let out = f();
    FORCE.with(|c| c.set(old));
    out
}

/// What one slot's accesses allow.
#[derive(Default, Clone, Copy)]
struct Use {
    /// Accessed in SIMD mode.
    simd: bool,
    /// Loaded in SIMD mode.
    simd_load: bool,
    /// Stored in SISD mode.
    sisd_store: bool,
    /// An access other than a 32-bit DM load or store of a data register at word 0.
    other: bool,
}

impl Use {
    // TRLC-LINKS: REQ-TC-385
    /// Adds a plain access: a load if `load`, in SIMD mode if `simd`, of the pair-slot form
    /// if `plain`.
    fn add(&mut self, (load, simd, plain): (bool, bool, bool)) {
        self.simd |= simd;
        self.simd_load |= simd && load;
        self.sisd_store |= !simd && !load;
        self.other |= !plain;
    }

    // TRLC-LINKS: REQ-TC-385
    /// Whether a slot of `words` words with these accesses is a pair slot.
    fn pairs(&self, words: Option<&u32>) -> bool {
        let lanes_ok = !(self.simd_load && self.sisd_store);
        let plain = words == Some(&1) && !self.other;
        self.simd && plain && lanes_ok
    }
}

// TRLC-LINKS: REQ-TC-385
/// Whether `r` is a data register (physical or of the data class).
fn data_reg(mf: &MFunc, r: Reg) -> bool {
    match r {
        Reg::R(_) => true,
        Reg::V(n) => mf.vclass.get(n as usize) == Some(&Class::R) && !mf.wide.contains(&n),
        _ => false,
    }
}

/// The accesses of each slot noted so far.
type Uses = BTreeMap<u32, Use>;

// TRLC-LINKS: REQ-TC-385
/// Notes the slot access of `mi` (or of its parts) in mode `simd`.
fn note(mf: &MFunc, (mi, simd): (&MI, bool), uses: &mut Uses) {
    match mi {
        MI::Multi(v) => v.iter().for_each(|m| note(mf, (m, simd), uses)),
        MI::Ld(r, pm, Addr::Slot(s, o)) | MI::St(r, pm, Addr::Slot(s, o)) => {
            let plain = !*pm && *o == 0 && data_reg(mf, *r);
            let load = matches!(mi, MI::Ld(..));
            uses.entry(*s).or_default().add((load, simd, plain));
        }
        MI::LdC(_, _, Addr::Slot(s, _))
        | MI::StC(_, _, Addr::Slot(s, _))
        | MI::SlotAddr(_, s, _) => uses.entry(*s).or_default().other = true,
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-385, REQ-TC-386
/// The spill slots of `mf` that SIMD-mode code accesses and that may become pair slots (see
/// the module notes); empty when pair spills are off.
pub fn pair_slots(mf: &MFunc) -> BTreeSet<u32> {
    if !enabled() || mf.interrupt || mf.fast_interrupt {
        return BTreeSet::new();
    }
    let (at, mixed) = crate::simd::simd_states(mf);
    let mut uses = Uses::new();
    for (k, mi) in mf.insts.iter().enumerate() {
        let simd = at[k].unwrap_or(mixed) && !matches!(mi, MI::SimdOn(..));
        note(mf, (mi, simd), &mut uses);
    }
    uses.into_iter()
        .filter(|(s, u)| u.pairs(mf.slots.get(*s as usize)))
        .map(|(s, _)| s)
        .collect()
}

// TRLC-LINKS: REQ-TC-385
/// The index register for the pair-spill area of the allocated `mf` (module notes), if one is
/// free.
pub fn pointer(mf: &MFunc) -> Option<Reg> {
    let mut named = BTreeSet::new();
    let mut broadcast = false;
    for mi in &mf.insts {
        let (d, u) = mi.defs_uses();
        named.extend(d);
        named.extend(u);
        broadcast |= matches!(mi, MI::SimdOn(_, extra) if *extra != 0);
    }
    let reserved = crate::regalloc::reserved();
    let ones: &[u8] = if broadcast { &[] } else { &[1] };
    [0u8, 2, 3, 5]
        .iter()
        .chain(ones)
        .map(|n| Reg::I(*n))
        .find(|r| !named.contains(r) && Some(*r) != reserved)
}

// TRLC-LINKS: REQ-TC-385, REQ-TC-386
/// Whether the SIMD-mode slot accesses of the allocated `mf` that are pair slots can be
/// placed (a free pointer register, [`pointer`]): those of `slots`, none if `slots` is empty.
pub fn placeable(mf: &MFunc, slots: &BTreeSet<u32>) -> bool {
    slots.is_empty() || pointer(mf).is_some()
}

// TRLC-LINKS: REQ-TC-385
/// `SHARC_CC_PAIRSPILL_TRACE`: the SIMD-mode stack accesses of `mf` and its pair slots.
fn trace(mf: &MFunc, slots: &BTreeSet<u32>) {
    if std::env::var_os("SHARC_CC_PAIRSPILL_TRACE").is_none() {
        return;
    }
    let (at, _) = crate::simd::simd_states(mf);
    let n = (0..mf.insts.len())
        .filter(|k| at[*k] == Some(true) && crate::simd::stack_access_of(&mf.insts[*k]))
        .count();
    eprintln!(
        "pairspill {}: {} SIMD stack accesses, pair slots {:?}",
        mf.name, n, slots
    );
}

// TRLC-LINKS: REQ-TC-385, REQ-TC-386
/// Moves the pair slots of the allocated `mf` ([`pair_slots`]) into one pair-spill area
/// addressed by a free index register ([`pointer`]), set up at the function's entry and added
/// to `used` (so the frame saves it). False, with `mf` unchanged, when there are pair slots
/// but no free register.
pub fn lower(mf: &mut MFunc, used: &mut BTreeSet<Reg>) -> bool {
    let slots = pair_slots(mf);
    trace(mf, &slots);
    if slots.is_empty() {
        return true;
    }
    let Some(p) = pointer(mf) else {
        return false;
    };
    let n = slots.len() as i32;
    // The pointer sits mid-area once the area outgrows an imm6 offset (-32..31, PGR 9-12).
    let base = if 2 * n > 32 { 32 } else { 0 };
    let word: BTreeMap<u32, i32> = slots
        .iter()
        .enumerate()
        .map(|(k, s)| (*s, 2 * k as i32 - base))
        .collect();
    let area = mf.slot(2 * n as u32);
    for mi in &mut mf.insts {
        relocate(mi, (&word, p));
    }
    for s in &slots {
        mf.slots[*s as usize] = 0;
    }
    mf.insts.insert(0, MI::SlotAddr(p, area, base));
    used.insert(p);
    true
}

// TRLC-LINKS: REQ-TC-385
/// Rewrites the pair-slot accesses of `mi` to their area words through `p`.
fn relocate(mi: &mut MI, (word, p): (&BTreeMap<u32, i32>, Reg)) {
    match mi {
        MI::Multi(v) => v.iter_mut().for_each(|m| relocate(m, (word, p))),
        MI::Ld(_, _, a) | MI::St(_, _, a) => relocate_addr(a, (word, p)),
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-385
/// `a` moved to its area word through `p` if it is word 0 of a pair slot.
fn relocate_addr(a: &mut Addr, (word, p): (&BTreeMap<u32, i32>, Reg)) {
    let o = match a {
        Addr::Slot(s, 0) => word.get(s).copied(),
        _ => None,
    };
    if let Some(o) = o {
        *a = Addr::Off(p, o);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A value stored and reloaded inside a SIMD region through spill slot 0, and a SISD
    /// reload after the region.
    fn spilled() -> MFunc {
        MFunc {
            name: "_f".into(),
            insts: vec![
                MI::SimdOn(Vec::new(), 0),
                MI::St(Reg::R(3), false, Addr::Slot(0, 0)),
                MI::Ld(Reg::R(5), false, Addr::Slot(0, 0)),
                MI::SimdOff(0),
                MI::Ld(Reg::R(6), false, Addr::Slot(0, 0)),
                MI::Ret,
            ],
            slots: vec![1],
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-385, REQ-TC-386
    /// The slot becomes 2 area words through a free DAG1 register (not I4/I6/I7), set up at
    /// entry; the finished-code check then finds no stack access in SIMD mode. A SISD store
    /// before a SIMD reload keeps it out (its PEy word would be stale).
    #[test]
    fn simd_spill_moves_to_the_pair_area() {
        with_pairspill(true, || {
            let mut mf = spilled();
            assert!(crate::simd::check_stack_free(&mf).is_err());
            assert_eq!(pair_slots(&mf), BTreeSet::from([0]));
            let mut used = BTreeSet::new();
            assert!(lower(&mut mf, &mut used));
            let placed = (used, mf.insts[0].clone(), mf.slots.clone());
            let want = (
                BTreeSet::from([Reg::I(0)]),
                MI::SlotAddr(Reg::I(0), 1, 0),
                vec![0, 2],
            );
            assert_eq!(placed, want);
            assert_eq!(crate::simd::check_stack_free(&mf), Ok(()));
            let mut mixed = spilled();
            mixed
                .insts
                .insert(0, MI::St(Reg::R(3), false, Addr::Slot(0, 0)));
            assert!(pair_slots(&mixed).is_empty());
        });
        with_pairspill(false, || assert!(pair_slots(&spilled()).is_empty()));
    }

    /// A straight-line SIMD region holding `n` loaded values live at once (all stored after
    /// the last load, in reverse order).
    fn pressure(n: i32) -> MFunc {
        let mut mf = MFunc {
            name: "_p".into(),
            ..Default::default()
        };
        let p = mf.vreg(Class::I1);
        let vals: Vec<Reg> = (0..n).map(|_| mf.vreg(Class::R)).collect();
        mf.insts.push(MI::Mov(None, p, Reg::I(4)));
        mf.insts.push(MI::SimdOn(Vec::new(), 0));
        for (k, v) in vals.iter().enumerate() {
            mf.insts.push(MI::Ld(*v, false, Addr::Off(p, 2 * k as i32)));
        }
        for (k, v) in vals.iter().enumerate().rev() {
            mf.insts
                .push(MI::St(*v, false, Addr::Off(p, 64 + 2 * k as i32)));
        }
        mf.insts.push(MI::SimdOff(0));
        mf.insts.push(MI::Ret);
        mf
    }

    // TRLC-LINKS: REQ-TC-385, REQ-TC-386
    /// 18 lane pairs live at once in a region: with pair spills the allocation spills some of
    /// them inside the region to pair slots (the region stays clean), and the finished code
    /// addresses them through the area pointer only. Without, the region is not clean.
    #[test]
    fn region_pressure_spills_to_pair_slots() {
        with_pairspill(true, || {
            let mut mf = pressure(18);
            let mut used = crate::regalloc::allocate(&mut mf).expect("allocates");
            assert!(mf.ra_check_failed.is_none(), "{:?}", mf.ra_check_failed);
            let clean = crate::simd::regions_clean(&mf) && !pair_slots(&mf).is_empty();
            assert!(clean, "{}", mf.listing());
            assert!(lower(&mut mf, &mut used));
            assert_eq!(
                crate::simd::check_stack_free(&mf),
                Ok(()),
                "{}",
                mf.listing()
            );
        });
        with_pairspill(false, || {
            let mut mf = pressure(18);
            let _ = crate::regalloc::allocate(&mut mf);
            assert!(!crate::simd::regions_clean(&mf));
        });
    }
}
