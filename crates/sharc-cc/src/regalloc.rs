// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Register allocation: liveness over the MIR control-flow graph, then linear scan
//! (Poletto and Sarkar, "Linear Scan Register Allocation", 1999) per register class, with
//! spilling to stack slots and re-allocation until every virtual register has a home.
//!
//! Physical registers that appear in the MIR (argument and return registers, I6/I7,
//! M4/M12) get exact live segments and block allocation where they overlap. Intervals
//! that span a call only receive callee-saved registers (docs/abi.md, docs/architecture.md).

use crate::legalize::Unsupported;
use crate::mir::{Class, MFunc, Reg, MI};
use std::collections::BTreeSet;

mod cfg;
mod coalesce;
mod flex;
mod index;
mod live;
mod pxsafe;
mod scan;
mod shloop;
mod shome;
mod simd;
mod spill;
mod split;

use cfg::tracked;
pub use cfg::{
    cfg, cold_blocks, estimate_frequencies, frequencies, frequencies_scaled, loop_depths,
    loop_entries, natural_loops, segments, terminator, Cfg,
};
pub use coalesce::{coalesce, interferes};
pub(crate) use flex::m_rotation_enabled;
pub(crate) use flex::settings;
pub use flex::{
    expand_mr_copies, flip_spaces, rotate_fixed_m, steer_differs, with_lru_data, with_m_rotation,
    with_steering, ROTATE_WINDOWS,
};
pub(crate) use flex::{LRU_DATA, ROTATE_M, STEER};
pub use pxsafe::{px_spilled, PX_SPILLED};
pub use scan::{allocate, circ_spilled, CIRC_SPILLED};
pub use shome::{has_read_backs, may_home, shome_on, sunk_code, with_shome};
pub(crate) use shome::{tracking_homes, ON as SHOME_ON};
pub(crate) use spill::{region_remat, without_region_remat, NO_REGION_REMAT, REMATS, SPILL_COST};
pub use spill::{remats, spill_cost};

// TRLC-LINKS: REQ-TC-052, REQ-TC-546
/// Allocation order per class: caller-saved first (no save/restore cost); without the
/// register [`with_reserved`] keeps free.
pub fn order(c: Class) -> Vec<Reg> {
    let all = full_order(c);
    match reserved() {
        Some(r) => all.into_iter().filter(|x| *x != r).collect(),
        None => all,
    }
}

thread_local! {
    pub(crate) static RESERVED: std::cell::Cell<Option<Reg>> = const { std::cell::Cell::new(None) };
    /// The spill budget of the next allocations ([`with_spill_budget`]).
    pub(crate) static SPILL_BUDGET: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// The spill slots plus rematerialisations ([`remats`]) the running allocation may reach.
    pub(crate) static SPILL_LIMIT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-546
/// Runs `f` with register `r` (if any) kept out of allocation and of the constant pool's base
/// (crate::cpool), so a pass after allocation finds it free (crate::sstream).
pub fn with_reserved<T>(r: Option<Reg>, f: impl FnOnce() -> T) -> T {
    let old = RESERVED.with(|c| c.replace(r));
    let out = f();
    RESERVED.with(|c| c.set(old));
    out
}

// TRLC-LINKS: REQ-TC-546
/// The register [`with_reserved`] keeps free, if any.
pub fn reserved() -> Option<Reg> {
    RESERVED.with(std::cell::Cell::get)
}

// TRLC-LINKS: REQ-TC-052
/// Allocation order per class, every allocatable register.
fn full_order(c: Class) -> Vec<Reg> {
    match c {
        Class::R => [0, 1, 2, 4, 8, 12, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15]
            .iter()
            .map(|n| Reg::R(*n))
            .collect(),
        Class::I1 => [4, 0, 1, 2, 3, 5].iter().map(|n| Reg::I(*n)).collect(),
        Class::I2 => [12, 13, 8, 9, 10, 11, 14, 15]
            .iter()
            .map(|n| Reg::I(*n))
            .collect(),
        Class::Mr => vec![Reg::Mr(false), Reg::Mr(true)],
        // M5-M7 and M13-M15 hold the ABI constants 0, 1, -1 (docs/abi.md, loopcheck
        // check_abi); M2 and M10 are the SIMD step registers (crate::simd). M4/M12 first:
        // caller-saved.
        Class::M1 => [4, 0, 1, 3].iter().map(|n| Reg::M(*n)).collect(),
        Class::M2 => [12, 8, 9, 11].iter().map(|n| Reg::M(*n)).collect(),
    }
}

// TRLC-LINKS: REQ-TC-052
/// True if the call `call` may write `r`. A direct call to a callee with an entry in
/// [`MFunc::call_clobbers`] (whole-program compilation: what the callee writes, transitively)
/// writes only those registers, and never more than the caller-saved set; any other call
/// writes the caller-saved registers of docs/abi.md. The allocator and its checker both use
/// this.
pub fn clobbered_by(mf: &MFunc, call: &MI, r: Reg) -> bool {
    if !caller_saved(r) {
        return false;
    }
    match call {
        MI::Call(f) => mf.call_clobbers.get(f).is_none_or(|s| s.contains(&r)),
        _ => true,
    }
}

// TRLC-LINKS: REQ-TC-052
/// Caller-saved (call-clobbered) registers, docs/abi.md.
pub fn caller_saved(r: Reg) -> bool {
    match r {
        Reg::R(n) => matches!(n, 0 | 1 | 2 | 4 | 8 | 12),
        Reg::I(n) => matches!(n, 4 | 12 | 13),
        Reg::M(n) => matches!(n, 4 | 12),
        Reg::Mr(_) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-170, REQ-TC-543
/// Allocates registers in place. Returns the set of physical registers used.
/// With a spill budget ([`with_spill_budget`]): fails with [`OVER_BUDGET`] as soon as the
/// allocation has added more spill slots and rematerialisations than the budget (counted from
/// here, as the callers count them; the attempt a broken pair repeats is not cut short).
pub fn allocate_dp(mf: &mut MFunc) -> Result<BTreeSet<Reg>, Unsupported> {
    let limit = SPILL_BUDGET
        .with(std::cell::Cell::get)
        .map(|b| (mf.slots.len() + remats()).saturating_add(b));
    let before = crate::dp::any(mf).then(|| mf.clone());
    let first = with_limit(limit.filter(|_| before.is_none()), || allocate(mf));
    match (first, before) {
        (Err(e), Some(b)) if e.0 == crate::dp::PAIR_BROKEN => {
            *mf = b;
            crate::dp::precolor(mf);
            with_limit(limit, || allocate(mf))
        }
        (r, _) => r,
    }
}

/// The error of an allocation stopped by its spill budget ([`with_spill_budget`]).
pub const OVER_BUDGET: &str = "register allocation over its spill budget";

// TRLC-LINKS: REQ-TC-543
/// Runs `f` with the allocations in it ([`allocate_dp`]) stopped once they add more than
/// `budget` spill slots and rematerialisations (`None`: no limit). For trial allocations judged
/// only by whether they stay within that many: one over it is rejected either way, and the
/// spilling after that point is skipped.
pub fn with_spill_budget<T>(budget: Option<usize>, f: impl FnOnce() -> T) -> T {
    let old = SPILL_BUDGET.with(|c| c.replace(budget));
    let r = f();
    SPILL_BUDGET.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-543
/// The budget [`with_spill_budget`] set.
pub fn spill_budget() -> Option<usize> {
    SPILL_BUDGET.with(std::cell::Cell::get)
}

// TRLC-LINKS: REQ-TC-543
/// Runs the allocation `f` with the absolute spill limit `limit` ([`SPILL_LIMIT`]).
fn with_limit<T>(limit: Option<usize>, f: impl FnOnce() -> T) -> T {
    let old = SPILL_LIMIT.with(|c| c.replace(limit));
    let r = f();
    SPILL_LIMIT.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-543
/// [`OVER_BUDGET`] once `mf` has more spill slots plus rematerialisations than the running
/// allocation's limit: both only grow while it runs, so it would end over the limit anyway.
pub(super) fn within_limit(mf: &MFunc) -> Result<(), Unsupported> {
    match SPILL_LIMIT.with(std::cell::Cell::get) {
        Some(l) if mf.slots.len() + remats() > l => Err(Unsupported(OVER_BUDGET.into())),
        _ => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-219
/// The allocation checker runs on every function in debug builds and with
/// `SHARC_CC_CHECK_RA=1`; on functions with 40-bit values it always runs (scan.rs).
/// The test switch `check_ra` ([`crate::hooks::inject`]) turns it on for one thread.
pub(super) fn check_enabled() -> bool {
    cfg!(debug_assertions)
        || std::env::var_os("SHARC_CC_CHECK_RA").is_some()
        || crate::hooks::inject::on("check_ra")
}

// TRLC-LINKS: REQ-TC-219
/// Independent check of the whole allocation of a function ([`crate::racheck`]): covers the
/// spill, split and rematerialisation rewriting and the coalescing as well as the assignment.
pub fn check_assignment(alloc: &crate::racheck::Allocation) -> Result<(), String> {
    crate::racheck::check(alloc)
}

#[cfg(test)]
mod tests {
    use super::cfg::{calls_across, live_across, live_into_entry, merged};
    use super::flex::{flexible_pointers, private_taps};
    use super::spill::spill;
    use super::*;
    use crate::mir::Addr;

    // TRLC-LINKS: REQ-TC-546
    /// A reserved register is in no class order while the reservation lasts.
    #[test]
    fn reserved_register_leaves_the_order() {
        let i5 = Reg::I(5);
        assert!(order(Class::I1).contains(&i5));
        with_reserved(Some(i5), || {
            assert!(!order(Class::I1).contains(&i5));
            assert_eq!(order(Class::I1).len(), 5);
            assert_eq!(order(Class::I2), full_order(Class::I2));
        });
        assert!(order(Class::I1).contains(&i5));
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-096
    /// A delay-line tap `M4 = R; DM(M4, base)` lets its base live in DAG2 (only when every
    /// M4/M12 use is such a pair), and after allocation the pair names M12 and the PM bus.
    #[test]
    fn dag2_tap_uses_m12() {
        let (m4, r0, r1) = (Reg::M(4), Reg::R(0), Reg::R(1));
        let tap = |b: Reg| vec![MI::Mov(None, m4, r0), MI::Ld(r1, false, Addr::PreM(b, m4))];
        let mut mf = MFunc {
            name: "f".into(),
            insts: tap(Reg::V(0)),
            vclass: vec![Class::I1],
            ..Default::default()
        };
        assert!(flexible_pointers(&mf).contains(&0));
        // A second reader of the same M4 value: not a private tap.
        mf.insts.push(MI::St(r1, false, Addr::PreM(Reg::V(0), m4)));
        assert!(flexible_pointers(&mf).is_empty());
        // A SIMD step in M4 (crate::slp): no taps anywhere.
        mf.insts = tap(Reg::V(0));
        mf.insts.push(MI::Ld(r1, false, Addr::Post(Reg::I(1), m4)));
        assert!(private_taps(&mf).is_empty());
        // After allocation in I8: M12 and PM; one in I0 keeps M4 and DM.
        let mut done = MFunc {
            insts: [tap(Reg::I(8)), tap(Reg::I(0))].concat(),
            ..Default::default()
        };
        flip_spaces(&mut done);
        let m12 = Reg::M(12);
        assert_eq!(
            done.insts,
            vec![
                MI::Mov(None, m12, r0),
                MI::Ld(r1, true, Addr::PreM(Reg::I(8), m12)),
                MI::Mov(None, m4, r0),
                MI::Ld(r1, false, Addr::PreM(Reg::I(0), m4)),
            ]
        );
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-950
    /// Three hard-wired `M12` taps, the third ten instructions after the first's access: a
    /// rotation window of 8 gives it `M12` again, the window of 16 a third register.
    #[test]
    fn the_rotation_window_decides_reuse() {
        let (r0, r1, i8_, m12) = (Reg::R(0), Reg::R(1), Reg::I(8), Reg::M(12));
        let tap = || {
            vec![
                MI::Mov(None, m12, r0),
                MI::Ld(r1, true, Addr::PreM(i8_, m12)),
            ]
        };
        let mut insts = [tap(), tap()].concat();
        insts.extend(std::iter::repeat_n(MI::Nop, 8));
        insts.extend([tap(), vec![MI::Ret]].concat());
        let third = |window: usize| -> Reg {
            let mut mf = MFunc {
                name: "f".into(),
                insts: insts.clone(),
                ..Default::default()
            };
            let mut used = BTreeSet::new();
            assert!(with_m_rotation(Some(window), || rotate_fixed_m(
                &mut mf, &mut used
            )));
            match mf.insts[12] {
                MI::Mov(None, m, _) => m,
                ref mi => panic!("{mi:?}"),
            }
        };
        assert_eq!(ROTATE_WINDOWS, [crate::dagdist::WINDOW, 8]);
        assert_eq!(third(8), m12);
        assert_ne!(third(16), m12);
    }

    // TRLC-LINKS: REQ-TC-096
    /// Two taps `Mv = R; DM(Mv, I2)` one after the other: allocated plainly both take M4;
    /// with M rotation the second gets another M register.
    #[test]
    fn rotation_gives_the_second_tap_another_m() {
        let (r0, r1, i2) = (Reg::R(0), Reg::R(1), Reg::I(2));
        let tap = |m: u32| {
            vec![
                MI::Mov(None, Reg::V(m), r0),
                MI::Ld(r1, false, Addr::PreM(i2, Reg::V(m))),
            ]
        };
        let func = || MFunc {
            name: "f".into(),
            insts: [tap(0), tap(1), vec![MI::Ret]].concat(),
            vclass: vec![Class::M1; 2],
            ..Default::default()
        };
        let ms = |mf: &MFunc| -> Vec<Reg> {
            mf.insts
                .iter()
                .filter_map(|m| match m {
                    MI::Mov(None, d, _) => Some(*d),
                    _ => None,
                })
                .collect()
        };
        let mut plain = func();
        allocate(&mut plain).unwrap();
        assert_eq!(ms(&plain), vec![Reg::M(4), Reg::M(4)]);
        let mut rotated = func();
        with_m_rotation(Some(crate::dagdist::WINDOW), || allocate(&mut rotated)).unwrap();
        let got = ms(&rotated);
        assert_eq!(got[0], Reg::M(4));
        assert!(matches!(got[1], Reg::M(n) if n != 4), "{got:?}");
    }

    // TRLC-LINKS: REQ-TC-555
    /// A constant used in a loop is reloaded before the loop when spilled; the hoisted
    /// register spilled again gets a reload right before its use, and that reload spilled
    /// again is not hoisted a second time (smartKeyboard_acGuitar.sir and graphicEqLab.c at
    /// SHARC+: two such reloads before one instruction took turns being hoisted and the
    /// allocation of `_computefd` never converged).
    #[test]
    fn reloads_of_a_respilled_constant_stay_at_their_use() {
        use crate::mir::{Cc, Comp, Imm, Op2};
        let imm = Imm::Num(0x3E2A_AAAB);
        let (v, x) = (Reg::V(0), Reg::V(1));
        let mut mf = MFunc {
            name: "f".into(),
            insts: vec![
                MI::Li(v, imm.clone()),
                MI::Label(1),
                MI::Comp(None, Comp::Op2(Op2::Add, x, x, v)),
                MI::Jump(Some(Cc::Eq), 1, false),
                MI::Ret,
            ],
            vclass: vec![Class::R; 2],
            ..Default::default()
        };
        let mut origin: Vec<Option<usize>> = (0..mf.insts.len()).map(Some).collect();
        let mut no_hoist = BTreeSet::new();
        let hoisted_before_loop = |mf: &MFunc| {
            let head = mf.insts.iter().position(|m| *m == MI::Label(1)).unwrap();
            mf.insts[..head]
                .iter()
                .filter(|m| matches!(m, MI::Li(..)))
                .count()
        };
        // The constant's register: hoisted before the loop.
        let mut cur = 0;
        spill(&mut mf, (cur, Some(&imm)), (&mut no_hoist, &mut origin)).unwrap();
        assert_eq!(hoisted_before_loop(&mf), 1, "{:?}", mf.insts);
        for _ in 0..3 {
            // The register the use reads now, spilled again: a reload right before the use.
            cur = match mf.insts.iter().find(|m| matches!(m, MI::Comp(..))) {
                Some(MI::Comp(_, Comp::Op2(_, _, _, Reg::V(n)))) => *n,
                m => panic!("{m:?}"),
            };
            assert!(no_hoist.contains(&cur), "%v{cur} would be hoisted again");
            spill(&mut mf, (cur, Some(&imm)), (&mut no_hoist, &mut origin)).unwrap();
            assert_eq!(hoisted_before_loop(&mf), 0, "{:?}", mf.insts);
        }
    }

    /// A random function over V0-V5: labels, conditional jumps, constants and copies.
    fn random_func(next: &mut impl FnMut(u32) -> u32) -> MFunc {
        use crate::mir::{Cc, Imm};
        let mut insts = Vec::new();
        for _ in 0..(4 + next(24)) {
            insts.push(match next(6) {
                0 => MI::Label(next(4)),
                1 => MI::Jump(Some(Cc::Eq), next(4), false),
                2 => MI::Li(Reg::V(next(6)), Imm::Num(1)),
                _ => MI::Mov(None, Reg::V(next(6)), Reg::V(next(6))),
            });
        }
        insts.extend((0..4).map(MI::Label));
        insts.push(MI::Ret);
        MFunc {
            name: "f".into(),
            insts,
            vclass: vec![Class::R; 6],
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// [`live_into_entry`] (the liveness of only the asked registers) agrees with the full
    /// liveness of [`segments`] (a segment starting at position 0) on random functions with
    /// branches, loops and redefinitions.
    #[test]
    fn live_into_entry_matches_segments() {
        let mut x = 0x2545_F491u32;
        let mut next = |m: u32| {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            x % m
        };
        for _ in 0..500 {
            check_entry_liveness(&random_func(&mut next));
        }
    }

    /// For every subset of V0-V5: [`live_into_entry`] against a [`segments`] segment
    /// starting at position 0.
    fn check_entry_liveness(mf: &MFunc) {
        let g = cfg(mf);
        let seg = segments(mf, &g);
        for mask in 1..64u32 {
            let regs: BTreeSet<Reg> = (0..6)
                .filter(|k| mask & (1 << k) != 0)
                .map(Reg::V)
                .collect();
            let want = regs
                .iter()
                .any(|r| seg.get(r).is_some_and(|s| s.iter().any(|x| x.0 == 0)));
            assert_eq!(live_into_entry(mf, &g, &regs), want, "{:?}", mf.insts);
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// [`calls_across`] finds exactly the calls [`live_across`] holds for, in order, on
    /// segment lists of every shape around calls at every odd position.
    #[test]
    fn calls_across_matches_live_across() {
        let mut x = 0x9E37_79B9u32;
        let mut next = |m: usize| {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            x as usize % m
        };
        for _ in 0..2000 {
            let calls: Vec<(usize, usize)> = (0..60)
                .filter(|_| next(3) == 0)
                .map(|i| (2 * i + 1, i))
                .collect();
            let raw: Vec<(usize, usize)> = (0..next(5))
                .map(|_| {
                    let a = next(120);
                    (a, a + next(30))
                })
                .collect();
            let s = merged(&raw);
            let want: Vec<usize> = calls
                .iter()
                .filter(|(c, _)| live_across(&s, *c))
                .map(|(_, i)| *i)
                .collect();
            assert_eq!(calls_across(&calls, &s), want, "{:?} {:?}", s, calls);
        }
    }

    // TRLC-LINKS: REQ-TC-650
    /// Plain instructions scheduled between `M4 = R` and `DM(M4, base)` (SHARC+ DAG-stall
    /// hiding) keep the tap flexible and retarget to `M12` in DAG2; a label or call breaks it.
    #[test]
    fn scheduled_tap_stays_flexible_and_retargets_to_m12() {
        use crate::mir::{Comp, Op2};
        let (m4, r0, r1, r2) = (Reg::M(4), Reg::R(0), Reg::R(1), Reg::R(2));
        let compute = MI::Comp(None, Comp::Op2(Op2::FAdd, r2, r2, r2));
        let mut mf = MFunc {
            name: "f".into(),
            insts: vec![
                MI::Mov(None, m4, r0),
                compute.clone(),
                MI::Ld(r1, false, Addr::PreM(Reg::V(0), m4)),
            ],
            vclass: vec![Class::I1],
            ..Default::default()
        };
        assert!(flexible_pointers(&mf).contains(&0));
        let mut done = MFunc {
            insts: vec![
                MI::Mov(None, m4, r0),
                compute.clone(),
                MI::Ld(r1, false, Addr::PreM(Reg::I(8), m4)),
            ],
            ..Default::default()
        };
        flip_spaces(&mut done);
        assert_eq!(
            done.insts,
            vec![
                MI::Mov(None, Reg::M(12), r0),
                compute,
                MI::Ld(r1, true, Addr::PreM(Reg::I(8), Reg::M(12))),
            ]
        );
        // A label between the write and use disqualifies the tap.
        mf.insts.insert(1, MI::Label(1));
        assert!(private_taps(&mf).is_empty());
        assert!(flexible_pointers(&mf).is_empty());
    }

    // TRLC-LINKS: REQ-TC-651
    fn make_cpool_rescue_func() -> MFunc {
        use crate::mir::{Cc, Comp, Imm, Op2};
        let mut mf = MFunc {
            name: "f".into(),
            ..Default::default()
        };
        let ptrs: Vec<Reg> = (0..6).map(|_| mf.vreg(Class::I1)).collect();
        for &p in &ptrs {
            mf.insts.push(MI::Mov(None, p, Reg::I(6)));
        }
        let acc = mf.vreg(Class::R);
        mf.insts.push(MI::Li(acc, Imm::Num(0)));
        mf.insts.push(MI::Label(1));
        for &p in &ptrs {
            let t = mf.vreg(Class::R);
            mf.insts.push(MI::Ld(t, false, Addr::Post(p, Reg::M(0))));
            mf.insts
                .push(MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, t)));
        }
        for k in 0..36u32 {
            let c = mf.vreg(Class::R);
            mf.insts
                .push(MI::Li(c, Imm::Num(0x3F80_0000 + (k % 16) * 0x100)));
            mf.insts
                .push(MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, c)));
        }
        mf.insts.push(MI::Jump(Some(Cc::Ne), 1, false));
        mf.insts.push(MI::Mov(None, Reg::R(0), acc));
        mf.insts.push(MI::Ret);
        mf
    }

    // TRLC-LINKS: REQ-TC-651
    /// On SHARC+, when a loop with many immediates consumes every DAG1 `cpool` base, the
    /// allocator rescues `I5` for the constant pool without spilling circular buffers.
    #[test]
    fn cpool_base_rescue_frees_i5_on_sharc_plus() {
        use sharc_isa::target::Cpu;
        let mut plus = make_cpool_rescue_func();
        let used = crate::target::with(Cpu::Adsp2156x, || allocate(&mut plus)).unwrap();
        assert!(
            !used.contains(&Reg::I(5)),
            "expected I5 rescued for cpool on SHARC+, used={used:?}"
        );
    }

    // TRLC-LINKS: REQ-TC-652
    fn make_extended_reuse_func() -> MFunc {
        use crate::mir::{Comp, Imm, Op2};
        let mut mf = MFunc {
            name: "f".into(),
            ..Default::default()
        };
        let (v0, v1, sink) = (mf.vreg(Class::R), mf.vreg(Class::R), mf.vreg(Class::R));
        mf.insts.extend([
            MI::Mov(None, v0, Reg::R(0)),
            MI::Mov(None, v1, Reg::R(1)),
            MI::Li(sink, Imm::Num(0)),
        ]);
        // 12 fillers + sink = 13 live R regs (headroom for 1 extended reuse, NOT 2).
        let fillers: Vec<Reg> = (0..12u32)
            .map(|k| {
                let f = mf.vreg(Class::R);
                mf.insts.push(MI::Li(f, Imm::Num(k)));
                f
            })
            .collect();
        let add = |r| MI::Comp(None, Comp::Op2(Op2::Add, sink, sink, r));
        mf.insts.push(MI::Label(1));
        mf.insts.extend([add(v0), add(v1)]);
        mf.insts.extend(std::iter::repeat_n(MI::Nop, 16));
        mf.insts.extend([add(v0), add(v1)]);
        mf.insts.extend(fillers.into_iter().map(add));
        mf.insts.push(MI::Ret);
        mf
    }

    // TRLC-LINKS: REQ-TC-652
    /// Extended reload reuse (> 12 and <= 32 instructions) reuses a spilled register when
    /// headroom (`PRESSURE + 2 < 16`) is available and claims `PRESSURE` so a second spilled
    /// value cannot over-subscribe the same free register slot.
    #[test]
    fn extended_reuse_claims_pressure_and_respects_headroom() {
        use super::spill::{note_pressure, spill};
        use std::collections::BTreeSet;
        let mut mf = make_extended_reuse_func();
        let g = cfg(&mf);
        let vseg = segments(&mf, &g)
            .into_iter()
            .map(|(r, s)| (r, merged(&s)))
            .collect();
        let mut origin: Vec<Option<usize>> = (0..mf.insts.len()).map(Some).collect();
        let mut no_hoist = BTreeSet::new();
        note_pressure(&mf, &vseg, (&origin, &[0, 1]));
        crate::spillidx::begin(&mf, [0u32, 1u32].iter());
        let count = |f: &MFunc, s: u32| {
            f.insts
                .iter()
                .filter(|m| matches!(m, MI::Ld(_, false, Addr::Slot(x, 0)) if *x == s))
                .count()
        };
        spill(&mut mf, (0, None), (&mut no_hoist, &mut origin)).unwrap();
        assert_eq!(count(&mf, 0), 1, "v0 should reuse across the 16-inst gap");
        spill(&mut mf, (1, None), (&mut no_hoist, &mut origin)).unwrap();
        assert_eq!(
            count(&mf, 1),
            2,
            "v1 should not over-subscribe the headroom claimed by v0"
        );
    }
}
