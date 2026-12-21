// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Flexible DM pointers (allowed in DAG2/PM), private delay-line taps, pointer steering,
//! modify-register rotation, post-allocation space flipping, and accumulator copy expansion
//! (docs/architecture.md, docs/abi.md).

use super::cfg::frequencies;
use crate::mir::{Addr, Class, Comp, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-096, REQ-TC-364
/// DM pointers (class I1) that may live in DAG2 registers: every reference is a DM access
/// through it with an immediate or constant-M modify, a same-register MODIFY, a register move,
/// or a store/load of it through the stack or an absolute address. Such accesses become PM
/// accesses through DAG2 after allocation ([`flip_spaces`]): internal memory is one address
/// space for both buses.
pub(super) fn flexible_pointers(mf: &MFunc) -> BTreeSet<u32> {
    let mut ok: BTreeMap<u32, bool> = BTreeMap::new();
    let taps = private_taps(mf);
    for (mi, at) in flatten_insts(mf) {
        record_flex_refs(mf, (&taps, mi, at), &mut ok);
    }
    if std::env::var_os("SHARC_CC_NOFLEX").is_some() {
        return BTreeSet::new();
    }
    ok.into_iter().filter(|(_, f)| *f).map(|(n, _)| n).collect()
}

// TRLC-LINKS: REQ-TC-096
/// `(instruction, index of the top-level instruction; None inside a bundle)`.
fn flatten_insts(mf: &MFunc) -> Vec<(&MI, Option<usize>)> {
    let mut flat = Vec::new();
    for (k, mi) in mf.insts.iter().enumerate() {
        match mi {
            MI::Multi(v) => flat.extend(v.iter().map(|m| (m, None))),
            m => flat.push((m, Some(k))),
        }
    }
    flat
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-364
fn record_flex_refs(
    mf: &MFunc,
    (taps, mi, at): (&BTreeSet<usize>, &MI, Option<usize>),
    ok: &mut BTreeMap<u32, bool>,
) {
    let is_tap = at.is_some_and(|k| taps.contains(&k));
    for n in i1_vregs(mf, mi) {
        let fine = inst_allows_flex(mf, mi, (Reg::V(n), is_tap));
        if !fine && std::env::var_os("SHARC_CC_FLEX_TRACE").is_some() {
            eprintln!("not flexible %v{}: {}", n, mi.asm(&mf.name));
        }
        *ok.entry(n).or_insert(true) &= fine;
    }
}

// TRLC-LINKS: REQ-TC-096
fn i1_vregs(mf: &MFunc, mi: &MI) -> Vec<u32> {
    let (d, u) = mi.defs_uses();
    d.iter()
        .chain(&u)
        .filter_map(|r| match r {
            Reg::V(n) if mf.vclass[*n as usize] == Class::I1 => Some(*n),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-364
fn inst_allows_flex(mf: &MFunc, mi: &MI, (v, is_tap): (Reg, bool)) -> bool {
    match mi {
        MI::Ld(x, _, a) | MI::St(x, _, a) => mem_allows_flex((*x, a), (v, is_tap)),
        MI::Modify(d, s, _) => modify_allows_flex(mf, (*d, *s, v)),
        // A delay-line anchor `M4 = Rn; Ia = MODIFY(Ib, M4)`: in DAG2 its M4 becomes
        // M12 ([`retarget_dag2_taps`]).
        MI::ModifyM(d, _, _) => *d != v || is_tap,
        MI::Mov(None, ..) | MI::Li(..) | MI::Use(_) | MI::Def(_) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-096
/// Across DAGs `MODIFY` becomes a register move plus `MODIFY` ([`flip_spaces`]); an address
/// made from frame registers (`I6`/`I7`) or a circular buffer's index stays in DAG1.
fn modify_allows_flex(mf: &MFunc, (d, s, v): (Reg, Reg, Reg)) -> bool {
    let from_frame = d == v && matches!(s, Reg::I(6 | 7));
    !mf.is_circ(s) && !from_frame
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-364
fn mem_allows_flex((x, a): (Reg, &Addr), (v, is_tap): (Reg, bool)) -> bool {
    // As data: only through the stack or an absolute address (type 3 forbids
    // the address and the datum in one DAG).
    let stack_or_abs =
        matches!(a, Addr::Abs(..) | Addr::Slot(..)) || matches!(a, Addr::Off(Reg::I(6 | 7), _));
    let data_ok = x != v || stack_or_abs;
    addr_allows_flex(a, (x, v, is_tap)) && data_ok
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-364
fn addr_allows_flex(a: &Addr, (x, v, is_tap): (Reg, Reg, bool)) -> bool {
    match a {
        Addr::Off(b, _) | Addr::PostImm(b, _) => *b == v || x == v,
        Addr::Post(b, m) => post_allows_flex((*b, *m), (x, v)),
        // A delay-line tap `M4 = Rn; DM(M4, b)`: in DAG2 it becomes
        // `M12 = Rn; PM(M12, b)` ([`flip_spaces`]).
        Addr::PreM(b, _) if *b == v => is_tap,
        Addr::PreM(..) => x == v,
        Addr::Abs(..) | Addr::Slot(..) => true,
    }
}

// TRLC-LINKS: REQ-TC-096
/// M4 here only from the SIMD vectoriser, which sets M12 alike.
fn post_allows_flex((b, m): (Reg, Reg), (x, v): (Reg, Reg)) -> bool {
    let as_base = b == v && matches!(m, Reg::M(4..=7));
    let as_data = b != v && x == v;
    as_base || as_data
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-650
/// Whether `mi` stops a private delay-line tap pair (`M4 = x; ...; DM(M4, Ib)`): control
/// flow, a call, or inline assembly. Plain instructions scheduled between the write and its
/// single use (SHARC+ DAG-stall hiding) do not break the pair because `scan_taps` verifies
/// that no intervening instruction touches M4 or M12.
fn is_tap_barrier(mi: &MI) -> bool {
    match mi {
        MI::Multi(v) => v.iter().any(is_tap_barrier),
        MI::Label(_)
        | MI::Jump(..)
        | MI::JumpInd(..)
        | MI::Do(..)
        | MI::LoopEnd(_)
        | MI::Call(_)
        | MI::CallInd(_)
        | MI::Ret
        | MI::Rti
        | MI::RestoreRet(_)
        | MI::Asm(_)
        | MI::Raw(_) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-096
/// The top-level `Ld`/`St` through `(M4, base)` (the hard-wired index register of
/// isel::with_fixed_m) whose M4 is written by the instruction just before (line markers
/// apart) and read by nothing else: [`flip_spaces`] can rename that pair to M12 when the base
/// lands in DAG2. Only when every M4 and M12 reference of the function is such a pair (no
/// SIMD step in M4/M12 live over a loop, crate::slp; not a fast interrupt handler, whose M4
/// becomes M3, frame::fast_interrupt_registers), so a renamed pair never overlaps another
/// M12 value.
pub(super) fn private_taps(mf: &MFunc) -> BTreeSet<usize> {
    taps_possible(mf)
        .then(|| scan_taps(mf))
        .flatten()
        .unwrap_or_default()
}

// TRLC-LINKS: REQ-TC-096
/// The taps of [`private_taps`], or `None` when some M4/M12 reference is not part of such a
/// pair (or a write is never read).
fn scan_taps(mf: &MFunc) -> Option<BTreeSet<usize>> {
    let mut taps = BTreeSet::new();
    // The instruction that last wrote M4/M12 and whose value is not read yet.
    let mut open: Option<(usize, Reg)> = None;
    let m_refs = mf
        .insts
        .iter()
        .enumerate()
        .filter(|(_, mi)| refs_fixed_m(mi));
    for (k, mi) in m_refs {
        open = tap_step(mf, k, open)?;
        if open.is_none() && is_m4_access(mi) {
            taps.insert(k);
        }
    }
    open.is_none().then_some(taps)
}

// TRLC-LINKS: REQ-TC-096
/// Whether [`private_taps`] may find taps in `mf`: not a fast interrupt handler (its M4
/// becomes M3) and no virtual M registers (they may be allocated to M12 around a pair).
fn taps_possible(mf: &MFunc) -> bool {
    let virtual_m = mf.vclass.iter().any(|c| matches!(c, Class::M1 | Class::M2));
    !mf.fast_interrupt && !virtual_m
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-364
/// Whether `mi` is a load or store addressed `(M4, Ib)`, or a delay-line anchor
/// `Ia = MODIFY(Ib, M4)`.
fn is_m4_access(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Ld(_, _, Addr::PreM(_, Reg::M(4)))
            | MI::St(_, _, Addr::PreM(_, Reg::M(4)))
            | MI::ModifyM(_, _, Reg::M(4))
    )
}

// TRLC-LINKS: REQ-TC-096
/// Whether `r` is one of the hard-wired modify registers M4/M12.
fn fixed_m(r: &Reg) -> bool {
    matches!(r, Reg::M(4 | 12))
}

// TRLC-LINKS: REQ-TC-096
/// Whether `mi` reads or writes M4 or M12.
fn refs_fixed_m(mi: &MI) -> bool {
    let (d, u) = mi.defs_uses();
    d.iter().chain(&u).any(fixed_m)
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-364, REQ-TC-650
/// One M4/M12 reference of [`private_taps`] at `k`, with `open` the unread write so far: the
/// new unread write (`Some(None)` after its one access), or `None` when the reference
/// breaks the pattern.
fn tap_step(mf: &MFunc, k: usize, open: Option<(usize, Reg)>) -> Option<Option<(usize, Reg)>> {
    match (&mf.insts[k], open) {
        (MI::Mov(None, m, s), None) if fixed_m(m) && !fixed_m(s) => Some(Some((k, *m))),
        (MI::Li(m, _), None) if fixed_m(m) => Some(Some((k, *m))),
        (MI::Ld(x, _, Addr::PreM(b, m)) | MI::St(x, _, Addr::PreM(b, m)), Some((j, w)))
        | (MI::ModifyM(x, b, m), Some((j, w)))
            if *m == w && !fixed_m(x) && !fixed_m(b) =>
        {
            (!mf.insts[j + 1..k].iter().any(is_tap_barrier)).then_some(None)
        }
        _ => None,
    }
}

thread_local! {
    pub(crate) static STEER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static ROTATE_M: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// Free data registers in least-recently-freed order ([`with_lru_data`]).
    pub(crate) static LRU_DATA: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-950
/// The rotation windows crate::lib tries ([`with_m_rotation`]), widest first: crate::dagdist's
/// search window, and 8. How far back a modify register's last value must have died for the
/// register to be given again: a wider window spreads the taps over more registers (one more
/// callee-saved one costs a save and a restore per call), a narrower one reuses a register
/// sooner (its write may then wait on the access before). Neither is better for every
/// function; crate::lib keeps the one estimated cheaper.
pub const ROTATE_WINDOWS: [usize; 2] = [crate::dagdist::WINDOW, 8];

// TRLC-LINKS: REQ-TC-096, REQ-TC-950
/// Runs `f` with modify registers rotated (`Some(window)`; default `None`): a virtual M
/// register gets a free one whose last value did not die within the last `window`
/// instructions, when there is one ([`ROTATE_WINDOWS`]). Two delay-line taps
/// `M = R; DM(M, Ib)` then use two M registers, so the second tap's `M = R` need not wait for
/// the first tap's access and crate::dagdist can move it away from its use (PGR 6-21: a DAG
/// register written by the instruction before stalls two cycles); the callee-saved one costs
/// a save. crate::lib allocates a function without and with each window and keeps the
/// cheapest ([`crate::weighted_size`]).
pub fn with_m_rotation<T>(window: Option<usize>, f: impl FnOnce() -> T) -> T {
    let old = ROTATE_M.with(|c| c.replace(window));
    let r = f();
    ROTATE_M.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-470
/// Whether modify-register rotation ([`with_m_rotation`]) is enabled.
pub(crate) fn m_rotation_enabled() -> bool {
    ROTATE_M.with(std::cell::Cell::get).is_some()
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-950
/// The rotation window in effect ([`with_m_rotation`]; crate::dagdist's window when off).
pub(super) fn rotate_window() -> usize {
    ROTATE_M
        .with(std::cell::Cell::get)
        .unwrap_or(crate::dagdist::WINDOW)
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-470
/// The allocator settings in effect: [`with_steering`], [`with_m_rotation`],
/// [`with_lru_data`] (an allocation depends on these and on the function; crate::slptrial
/// reuses trial allocations by them).
pub(crate) fn settings() -> (bool, Option<usize>, bool) {
    (
        STEER.with(std::cell::Cell::get),
        ROTATE_M.with(std::cell::Cell::get),
        LRU_DATA.with(std::cell::Cell::get),
    )
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-220
/// Runs `f` with a value without a register preference given the free data register whose
/// last value died longest ago (`true`; default `false`: the first free one in allocation
/// order). A register freed by one instruction and written again by the next keeps the
/// packers (peep::pack, crate::slotfill) from moving a load or store across them; the
/// callee-saved registers still come last. crate::lib allocates a function both ways and
/// keeps the cheaper ([`crate::weighted_size`]).
pub fn with_lru_data<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = LRU_DATA.with(|c| c.replace(on));
    let r = f();
    LRU_DATA.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-052
/// Whether [`with_lru_data`] is on for registers of `class`.
pub(super) fn lru_data(class: Class) -> bool {
    class == Class::R && LRU_DATA.with(std::cell::Cell::get)
}

// TRLC-LINKS: REQ-TC-096
/// Whether [`with_m_rotation`] is on for registers of `class`.
pub(super) fn rotate_m(class: Class) -> bool {
    matches!(class, Class::M1 | Class::M2) && m_rotation_enabled()
}

// TRLC-LINKS: REQ-TC-096
/// Runs `f` with DM pointers steered by their estimated accesses (`true`; default `false`):
/// pointers with under 1/16 of the busiest pointer's accesses go to DAG2 first, so that
/// pointer keeps a DAG1 register (one of five callee-saved ones in a loop that calls) instead
/// of using the PM bus for every access. crate::lib allocates a function both ways when
/// [`steer_differs`] and keeps the cheaper one (its `weighted_size` prices PM-bus accesses).
pub fn with_steering<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = STEER.with(|c| c.replace(on));
    let r = f();
    STEER.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-096
/// Whether [`with_steering`] can change the allocation of `mf`: a DM pointer that may live
/// in a DAG2 register has 64 access sites or more.
pub fn steer_differs(mf: &MFunc) -> bool {
    STEER.with(|c| c.replace(true));
    let r = steering(mf, &flexible_pointers(mf)).1.is_some();
    STEER.with(|c| c.set(false));
    r
}

// TRLC-LINKS: REQ-TC-096
/// Estimated executions (regalloc frequencies) and sites of the data accesses through each
/// pointer (immediate offset or post-modify forms).
fn pointer_accesses(mf: &MFunc, freq: &[u64]) -> BTreeMap<u32, (u64, usize)> {
    let mut acc: BTreeMap<u32, (u64, usize)> = BTreeMap::new();
    let mut count = |m: &MI, w: u64| {
        if let MI::Ld(_, _, Addr::Off(Reg::V(b), _) | Addr::PostImm(Reg::V(b), _))
        | MI::St(_, _, Addr::Off(Reg::V(b), _) | Addr::PostImm(Reg::V(b), _)) = m
        {
            let e = acc.entry(*b).or_default();
            e.0 += w;
            e.1 += 1;
        }
    };
    for (mi, w) in mf.insts.iter().zip(freq) {
        match mi {
            MI::Multi(v) => v.iter().for_each(|m| count(m, *w)),
            m => count(m, *w),
        }
    }
    acc
}

// TRLC-LINKS: REQ-TC-096
/// The steering of [`with_steering`] for the flexible pointers `flex`: the pointers that try
/// DAG2 first, and the busiest pointer, which stays in DAG1 although loads through it would
/// fold in DAG2. Nothing unless steering is on and the busiest pointer is a large
/// structure's (64 access sites or more): elsewhere DAG2 pointers pair with DAG1 ones in
/// dual accesses, and the stalls of a moved pointer's updates are not worth it. A DSP
/// struct's pointer then does not lose DAG1 to pointers used a few times per iteration
/// (input and output pointers, delay-line bases: under 1/16 of its accesses), which put
/// every state access on the PM bus: across calls (DAG1 has five callee-saved registers),
/// or when a Faust loop's delay-line bases fill DAG1 (shimmer).
pub(super) fn steering(mf: &MFunc, flex: &BTreeSet<u32>) -> (BTreeSet<u32>, Option<u32>) {
    let none = (BTreeSet::new(), None);
    if !STEER.with(std::cell::Cell::get) {
        return none;
    }
    let freq = frequencies(mf);
    let acc = pointer_accesses(mf, &freq);
    let of = |v: &u32| acc.get(v).copied().unwrap_or((0, 0));
    let Some(hot) = flex.iter().copied().max_by_key(|v| (of(v).0, *v)) else {
        return none;
    };
    let (hot_acc, hot_sites) = of(&hot);
    if hot_sites < 64 {
        return none;
    }
    let cold = flex
        .iter()
        .copied()
        .filter(|v| of(v).0 * 16 < hot_acc)
        .collect();
    (cold, Some(hot))
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-364
/// After allocation: a tap `M4 = x; DM(M4, Ib)` ([`private_taps`]) whose base is a DAG2
/// register, or an anchor `M4 = x; Ia = MODIFY(Ib, M4)` whose result is one, uses M12,
/// written by the same instruction renamed (`M12 = x`; DAG2 addresses with DAG2 modify
/// registers, PGR 6-2). Should spill code ever separate the pair so that
/// the write is not found, the value is copied (`M12 = M4`) instead.
fn retarget_dag2_taps(mf: &mut MFunc) {
    let mut k = 0;
    while k < mf.insts.len() {
        if retarget_tap_at(mf, k) {
            k += 1;
        }
        k += 1;
    }
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-364
/// Retargets a DAG2 tap at `k` from M4 to M12; returns `true` if a `M12 = M4` copy was
/// inserted before `k`.
fn retarget_tap_at(mf: &mut MFunc, k: usize) -> bool {
    let (MI::Ld(_, _, Addr::PreM(Reg::I(8..), m))
    | MI::St(_, _, Addr::PreM(Reg::I(8..), m))
    | MI::ModifyM(Reg::I(8..), _, m)) = &mut mf.insts[k]
    else {
        return false;
    };
    if *m != Reg::M(4) {
        return false;
    }
    *m = Reg::M(12);
    let def = (0..k).rev().find(|&j| is_tap_def_stop(&mf.insts[j]));
    match def.map(|j| &mut mf.insts[j]) {
        Some(MI::Mov(None, d @ Reg::M(4), _) | MI::Li(d @ Reg::M(4), _)) => {
            *d = Reg::M(12);
            false
        }
        _ => {
            mf.insts.insert(k, MI::Mov(None, Reg::M(12), Reg::M(4)));
            true
        }
    }
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-650
fn is_tap_def_stop(mi: &MI) -> bool {
    refs_fixed_m(mi) || is_tap_barrier(mi)
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-621
/// After allocation: DM accesses through a DAG2 register become PM accesses (and the
/// constant M registers switch DAG: M5-M7 <-> M13-M15, docs/abi.md). Drops immediate loads
/// into caller-saved modify registers (`M4`/`M12`) that have no remaining uses.
pub fn flip_spaces(mf: &mut MFunc) {
    retarget_dag2_taps(mf);
    mf.insts.iter_mut().for_each(flip_mi);
    split_cross_dag_modifies(mf);
    drop_dead_scratch_m(mf);
}

// TRLC-LINKS: REQ-TC-096
/// Rotates private single-use `M12` DAG2 delay-line tap pairs (produced by
/// [`retarget_dag2_taps`]) across unused allocatable DAG2 modify registers
/// (`[M12, M8, M9, M11]`) so nearby taps do not serialize on `M12` and `dagdist` can hoist
/// writes away from their addressing uses, within the rotation window in effect
/// ([`with_m_rotation`]). Records any newly used register in `used`.
pub fn rotate_fixed_m(mf: &mut MFunc, used: &mut BTreeSet<Reg>) -> bool {
    let blocked = mf.fast_interrupt
        || mf
            .insts
            .iter()
            .any(|m| matches!(m, MI::Asm(..) | MI::Raw(..)));
    if blocked {
        return false;
    }
    rotate_dag_m(
        mf,
        used,
        (Reg::M(12), &[Reg::M(12), Reg::M(8), Reg::M(9), Reg::M(11)]),
    )
}

// TRLC-LINKS: REQ-TC-096
fn rotate_dag_m(mf: &mut MFunc, used: &mut BTreeSet<Reg>, (base, all): (Reg, &[Reg])) -> bool {
    let Some(pairs) = private_m_pairs(mf, base) else {
        return false;
    };
    if pairs.len() < 2 {
        return false;
    }
    let pool: Vec<Reg> = all
        .iter()
        .copied()
        .filter(|&r| r == base || !refs_reg(mf, r))
        .collect();
    if pool.len() < 2 {
        return false;
    }
    let mut last_use: Vec<Option<usize>> = vec![None; pool.len()];
    let mut changed = false;
    for (def_k, use_k) in pairs {
        let slot = pick_rotated_slot(&last_use, def_k);
        let reg = pool[slot];
        last_use[slot] = Some(use_k);
        if reg != base {
            rewrite_m_pair(mf, (def_k, use_k), reg);
            used.insert(reg);
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-096
fn pick_rotated_slot(last_use: &[Option<usize>], def_k: usize) -> usize {
    let window = rotate_window();
    let cool = |lu: Option<usize>| lu.is_some_and(|u| u + window < def_k);
    if let Some(i) = last_use.iter().position(|&lu| cool(lu)) {
        return i;
    }
    if let Some(i) = last_use.iter().position(Option::is_none) {
        return i;
    }
    last_use
        .iter()
        .enumerate()
        .min_by_key(|(_, lu)| lu.unwrap_or(0))
        .map_or(0, |(i, _)| i)
}

// TRLC-LINKS: REQ-TC-096
fn refs_reg(mf: &MFunc, r: Reg) -> bool {
    mf.insts.iter().any(|mi| mi_refs_reg(mi, r))
}

// TRLC-LINKS: REQ-TC-096
fn mi_refs_reg(mi: &MI, r: Reg) -> bool {
    let (d, u) = mi.defs_uses();
    d.contains(&r) || u.contains(&r)
}

// TRLC-LINKS: REQ-TC-096
fn private_m_pairs(mf: &MFunc, base: Reg) -> Option<Vec<(usize, usize)>> {
    let mut pairs = Vec::new();
    let mut open: Option<usize> = None;
    for (k, mi) in mf.insts.iter().enumerate() {
        if !mi_refs_reg(mi, base) {
            continue;
        }
        open = m_pair_step(mf, (k, base, open), &mut pairs)?;
    }
    open.is_none().then_some(pairs)
}

// TRLC-LINKS: REQ-TC-096
fn m_pair_step(
    mf: &MFunc,
    (k, base, open): (usize, Reg, Option<usize>),
    pairs: &mut Vec<(usize, usize)>,
) -> Option<Option<usize>> {
    match (&mf.insts[k], open) {
        (MI::Mov(None, m, s), None) if *m == base && *s != base => Some(Some(k)),
        (MI::Li(m, _), None) if *m == base => Some(Some(k)),
        (mi, Some(j)) if is_m_pair_use(mi, base) && !has_m_barrier(&mf.insts[j + 1..k]) => {
            pairs.push((j, k));
            Some(None)
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-096
fn is_m_pair_use(mi: &MI, base: Reg) -> bool {
    match mi {
        MI::Ld(x, _, Addr::PreM(b, m)) | MI::St(x, _, Addr::PreM(b, m)) | MI::ModifyM(x, b, m) => {
            *m == base && *x != base && *b != base
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-096
fn has_m_barrier(slice: &[MI]) -> bool {
    slice
        .iter()
        .any(|m| is_tap_barrier(m) || matches!(m, MI::SimdOn(..) | MI::SimdOff(..)))
}

// TRLC-LINKS: REQ-TC-096
fn rewrite_m_pair(mf: &mut MFunc, (def_k, use_k): (usize, usize), reg: Reg) {
    match &mut mf.insts[def_k] {
        MI::Mov(None, m, _) | MI::Li(m, _) => *m = reg,
        _ => unreachable!(),
    }
    match &mut mf.insts[use_k] {
        MI::Ld(_, _, Addr::PreM(_, m)) | MI::St(_, _, Addr::PreM(_, m)) | MI::ModifyM(_, _, m) => {
            *m = reg
        }
        _ => unreachable!(),
    }
}

// TRLC-LINKS: REQ-TC-621
/// Removes `M4 = imm` or `M12 = imm` when no instruction in the function reads that register
/// (e.g. a SIMD setup that ended up using only one DAG bus).
fn drop_dead_scratch_m(mf: &mut MFunc) {
    if mf.interrupt
        || mf.fast_interrupt
        || mf
            .insts
            .iter()
            .any(|m| matches!(m, MI::Asm(..) | MI::Raw(..)))
    {
        return;
    }
    let m4_used = mf
        .insts
        .iter()
        .any(|m| m.defs_uses().1.contains(&Reg::M(4)));
    let m12_used = mf
        .insts
        .iter()
        .any(|m| m.defs_uses().1.contains(&Reg::M(12)));
    mf.insts.retain(|m| match m {
        MI::Li(Reg::M(4), _) => m4_used,
        MI::Li(Reg::M(12), _) => m12_used,
        _ => true,
    });
}

// TRLC-LINKS: REQ-TC-096
fn flip_mi(mi: &mut MI) {
    match mi {
        MI::Ld(_, pm, a) | MI::St(_, pm, a) => flip_mem_addr(pm, a),
        MI::Multi(v) => v.iter_mut().for_each(flip_mi),
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-096
fn flip_mem_addr(pm: &mut bool, a: &mut Addr) {
    let Some(i) = addr_index_reg(a) else {
        return;
    };
    let dag2 = i >= 8;
    if *pm == dag2 {
        return;
    }
    *pm = dag2;
    if let Addr::Post(_, Reg::M(m)) = a {
        *m = if dag2 { *m + 8 } else { *m - 8 };
    }
}

// TRLC-LINKS: REQ-TC-096
fn addr_index_reg(a: &Addr) -> Option<u8> {
    match a {
        Addr::Off(Reg::I(i), _)
        | Addr::PostImm(Reg::I(i), _)
        | Addr::Post(Reg::I(i), _)
        | Addr::PreM(Reg::I(i), _) => Some(*i),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-096
/// MODIFY between index registers of different DAGs: move, then modify in place.
fn split_cross_dag_modifies(mf: &mut MFunc) {
    let dag = |r: &Reg| matches!(r, Reg::I(n) if *n >= 8);
    let old = std::mem::take(&mut mf.insts);
    for mi in old {
        match mi {
            MI::Modify(d, s, c) if dag(&d) != dag(&s) => {
                push_cross_dag_modify(&mut mf.insts, d, (s, c))
            }
            MI::ModifyM(d, s, m) if dag(&d) != dag(&s) => {
                mf.insts.push(MI::Mov(None, d, s));
                mf.insts.push(MI::ModifyM(d, d, m));
            }
            m => mf.insts.push(m),
        }
    }
}

// TRLC-LINKS: REQ-TC-096
fn push_cross_dag_modify(out: &mut Vec<MI>, d: Reg, (s, c): (Reg, i32)) {
    out.push(MI::Mov(None, d, s));
    if c != 0 {
        out.push(MI::Modify(d, d, c));
    }
}

// TRLC-LINKS: REQ-TC-052
/// Expands the accumulator copies left by allocation (PGR 3-15: MR parts move through a
/// data register); a copy between one register is dropped.
pub fn expand_mr_copies(mf: &mut MFunc) {
    let old = std::mem::take(&mut mf.insts);
    for mi in old {
        match mi {
            MI::MrCopy(d, s, _) if d == s => {}
            MI::MrCopy(d, s, t) => push_mr_copy(&mut mf.insts, (d, s, t)),
            m => mf.insts.push(m),
        }
    }
}

// TRLC-LINKS: REQ-TC-052
fn push_mr_copy(out: &mut Vec<MI>, (d, s, t): (Reg, Reg, Reg)) {
    out.push(MI::Comp(None, Comp::MrClear(d)));
    for k in 0..3u8 {
        out.push(MI::Comp(None, Comp::MrRead(t, s, k)));
        out.push(MI::Comp(None, Comp::MrWrite(d, k, t)));
    }
}
