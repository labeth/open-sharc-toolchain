// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! S-register homes: a lane 1 value of a SIMD region stays in the PEy half of its lane 0
//! partner's register until it is needed, instead of a read-back right after `SimdOff`.
//!
//! A read-back `x1 = S(x0)` ([`MI::FromS`]) is moved down to just before the first
//! instruction that reads or writes `x1`. On the way it stops at control flow and calls
//! (S0-S15 are scratch in the ABI, docs/abi.md), at a write of `x0`, and at a `SimdOn` that
//! copies into `x0` (`Sx0 = R..`); it is never put inside a SIMD region. `x0` is then live
//! up to the read-back, so it keeps one physical register, whose PEy half nothing else
//! writes: no other value shares that register, SISD code writes only PEx halves, and the
//! SIMD regions in between write only their own values' registers. One register then holds
//! both lanes instead of one register per lane.
//!
//! The PEy half survives only while `x0` stays in its register: when the allocator spills or
//! splits `x0`, it reports the read-backs ([`hits`]) and the allocation starts again with
//! those read-backs left in place ([`sink`] with `keep`).

use super::simd::is_region_barrier;
use crate::mir::{MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// The fewest instructions a read-back moves down: over a short distance the register it
/// frees is not worth the reordering (rotary: +2 c/s at 2146x for one 8-instruction move).
const MIN_DISTANCE: usize = 16;

/// Read-backs moved by [`sink`]: index in the new code -> index in the code before.
pub(super) type Sunk = BTreeMap<usize, usize>;

/// The marker of an allocation stopped because a value holding a moved read-back's PEy half
/// was spilled or split ([`hits`]).
pub(super) const SHOME_SPILLED: &str = "S-register home spilled";

thread_local! {
    pub(crate) static ON: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Inside [`tracking_homes`]: whether an allocation so far was given code that homes
    /// would change.
    static TRACK: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-470
/// `f`, and whether some allocation it made was given code that S-register homes would
/// change ([`note_homes`]). When none was, `f` computes the same with homes on or off: an
/// allocation whose code gets no home is the allocation without homes (crate::slptrial reuses
/// it across the two).
pub(crate) fn tracking_homes<T>(f: impl FnOnce() -> T) -> (T, bool) {
    let old = TRACK.with(|c| c.replace(Some(false)));
    let r = f();
    let got = TRACK.with(|c| c.replace(old)).unwrap_or(false);
    if let Some(o) = old {
        TRACK.with(|c| c.set(Some(o || got)));
    }
    (r, got)
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-470
/// Inside [`tracking_homes`], notes whether [`homes`] with homes on would change `mf` (code
/// about to be allocated).
pub(super) fn note_homes(mf: &MFunc) {
    if TRACK.with(std::cell::Cell::get) != Some(false) || !may_home(mf) {
        return;
    }
    let made = with_shome(true, || {
        let mut code = mf.clone();
        let h = homes(&mut code, &Keep::default());
        !h.moved.is_empty() || !h.starts.is_empty()
    });
    if made {
        TRACK.with(|c| c.set(Some(true)));
    }
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
/// Runs `f` with S-register homes on (`true`) or off (the default). crate::lib allocates a
/// function with read-backs both ways and keeps the cheaper one: a home keeps `x0` in its
/// register, which may cost more than the register `x1` it saves.
pub fn with_shome<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = ON.with(|c| c.replace(on));
    let r = f();
    ON.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
/// Whether S-register homes are on ([`with_shome`]).
pub fn shome_on() -> bool {
    ON.with(std::cell::Cell::get)
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
/// Whether `mf` reads PEy halves back ([`MI::FromS`]): only then can homes change anything.
pub fn has_read_backs(mf: &MFunc) -> bool {
    mf.insts.iter().any(|m| matches!(m, MI::FromS(..)))
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
/// Whether homes can change `mf`: it reads PEy halves back or starts SIMD regions.
pub fn may_home(mf: &MFunc) -> bool {
    mf.insts
        .iter()
        .any(|m| matches!(m, MI::FromS(..) | MI::SimdOn(..)))
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
fn enabled() -> bool {
    shome_on()
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-470
/// `mf` with its read-backs moved as an allocation with homes on starts ([`sink`]): the
/// liveness a bound on that allocation must use (crate::slptrial).
pub fn sunk_code(mf: &mut MFunc) {
    homes(mf, &Keep::default());
}

/// The homes an allocation leaves out (indices and registers of the code before [`homes`]).
#[derive(Default, Debug)]
pub(super) struct Keep {
    /// Read-backs left in place.
    pub(super) from_s: BTreeSet<usize>,
    /// Registers whose loop copies stay in the loop (super::shloop).
    pub(super) copies: BTreeSet<Reg>,
}

impl Keep {
    // TRLC-LINKS: REQ-TC-697, REQ-TC-175
    pub(super) fn is_empty(&self) -> bool {
        self.from_s.is_empty() && self.copies.is_empty()
    }

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175
    pub(super) fn extend(&mut self, o: Keep) {
        self.from_s.extend(o.from_s);
        self.copies.extend(o.copies);
    }
}

/// The homes [`homes`] made: moved read-backs (new index -> index before) and the SIMD
/// starts of moved loop copies (new indices).
#[derive(Default)]
pub(super) struct Homes {
    moved: Sunk,
    starts: BTreeSet<usize>,
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
/// Gives `mf` its S-register homes (except those in `keep`) when homes are on: read-backs
/// moved to their first use ([`sink`]), loop-invariant SIMD-start copies moved before their
/// loop (super::shloop; `SHARC_CC_SHOME_LOOP=0` leaves them).
pub(super) fn homes(mf: &mut MFunc, keep: &Keep) -> Homes {
    if !enabled() {
        return Homes::default();
    }
    let moved = sink(mf, &keep.from_s);
    if std::env::var("SHARC_CC_SHOME_LOOP").is_ok_and(|v| v == "0") {
        return Homes {
            moved,
            starts: BTreeSet::new(),
        };
    }
    let (starts, points) = super::shloop::hoist(mf, &keep.copies);
    let shift = |k: usize| k + 2 * points.iter().filter(|&&p| p <= k).count();
    Homes {
        moved: moved.into_iter().map(|(k, v)| (shift(k), v)).collect(),
        starts,
    }
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
/// Moves every SISD read-back `x1 = S(x0)` of `mf` (except those at the indices in `keep`)
/// down to just before the first use of `x1` (see the module documentation). Returns the
/// moved read-backs.
pub(super) fn sink(mf: &mut MFunc, keep: &BTreeSet<usize>) -> Sunk {
    if !enabled() || !has_read_backs(mf) {
        return Sunk::new();
    }
    let (at, _) = crate::simd::simd_states(mf);
    let fixed = from_s_dests(mf);
    let moves: BTreeMap<usize, usize> = (0..mf.insts.len())
        .filter(|i| !keep.contains(i))
        .filter_map(|i| Some((i, target(mf, (&at, &fixed), i)?)))
        .collect();
    if moves.is_empty() {
        return Sunk::new();
    }
    if std::env::var_os("SHARC_CC_SHOME_TRACE").is_some() {
        let d: Vec<usize> = moves.iter().map(|(i, t)| t - i).collect();
        eprintln!("shome {}: keep {} moved {:?}", mf.name, keep.len(), d);
    }
    reorder(mf, &moves)
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// The registers some read-back writes: a read-back reading one of them is left in place.
fn from_s_dests(mf: &MFunc) -> BTreeSet<Reg> {
    mf.insts
        .iter()
        .filter_map(|m| match m {
            MI::FromS(d, _) => Some(*d),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// Where the read-back at `i` goes: the index of the instruction it is put before, if the
/// move pays ([`MIN_DISTANCE`], [`read_later`]).
fn target(mf: &MFunc, (at, fixed): (&[Option<bool>], &BTreeSet<Reg>), i: usize) -> Option<usize> {
    let (x1, x0) = movable(mf, (at, fixed), i)?;
    let t = furthest(mf, at, (i, x1, x0));
    let pays = t >= i + MIN_DISTANCE && (extend_ok() || read_later(mf, x0, t));
    pays.then_some(t)
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// The operands `(x1, x0)` of the read-back at `i` if it may move: a SISD `FromS` between
/// two different values whose source no read-back writes.
fn movable(
    mf: &MFunc,
    (at, fixed): (&[Option<bool>], &BTreeSet<Reg>),
    i: usize,
) -> Option<(Reg, Reg)> {
    let MI::FromS(x1, x0) = mf.insts[i] else {
        return None;
    };
    let virt = matches!((x1, x0), (Reg::V(_), Reg::V(_))) && x1 != x0;
    let free = !fixed.contains(&x0);
    (virt && free && at[i] == Some(false)).then_some((x1, x0))
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// The furthest SISD position the read-back `x1 = S(x0)` at `i` reaches before it
/// [`stops`].
fn furthest(mf: &MFunc, at: &[Option<bool>], (i, x1, x0): (usize, Reg, Reg)) -> usize {
    let mut last_ok = i + 1;
    for (k, mi) in mf.insts.iter().enumerate().skip(i + 1) {
        if at[k] == Some(false) {
            last_ok = k;
        }
        if at[k].is_none() || stops(mi, (x1, x0)) {
            break;
        }
    }
    last_ok
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
fn extend_ok() -> bool {
    std::env::var_os("SHARC_CC_SHOME_EXTEND").is_some()
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// Whether `x0` is read at or after `t` before it is written again: the home then does not
/// lengthen `x0`'s life, it only shortens `x1`'s.
fn read_later(mf: &MFunc, x0: Reg, t: usize) -> bool {
    for mi in &mf.insts[t..] {
        let (d, u) = mi.defs_uses();
        if u.contains(&x0) {
            return true;
        }
        if d.contains(&x0) {
            return false;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// Whether a read-back `x1 = S(x0)` may not move past `mi`.
fn stops(mi: &MI, (x1, x0): (Reg, Reg)) -> bool {
    if is_region_barrier(mi) {
        return true;
    }
    if let MI::SimdOn(copies, _) = mi {
        if copies.iter().any(|&(d, _)| d == x0) {
            return true;
        }
    }
    let (d, u) = mi.defs_uses();
    d.contains(&x1) || u.contains(&x1) || d.contains(&x0)
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175
/// `mf` with the read-backs `moves` (index -> index of the instruction to put it before)
/// moved, in their order where two go before the same instruction.
fn reorder(mf: &mut MFunc, moves: &BTreeMap<usize, usize>) -> Sunk {
    let mut before: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (&i, &t) in moves {
        before.entry(t).or_default().push(i);
    }
    let old = std::mem::take(&mut mf.insts);
    let mut sunk = Sunk::new();
    for (k, mi) in old.iter().enumerate() {
        for &i in before.get(&k).into_iter().flatten() {
            sunk.insert(mf.insts.len(), i);
            mf.insts.push(old[i].clone());
        }
        if !moves.contains_key(&k) {
            mf.insts.push(mi.clone());
        }
    }
    sunk
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
/// The homes to leave out because the allocator spills or splits `lost` this round: moved
/// read-backs whose PEy source is lost (indices before [`homes`]) and lost registers of
/// moved loop copies (their names in `original`). `origin` maps the current instructions to
/// those of `original`, the code [`homes`] produced.
pub(super) fn hits(
    mf: &MFunc,
    (homes, origin, original): (&Homes, &[Option<usize>], &[MI]),
    lost: &BTreeSet<u32>,
) -> Keep {
    let mut out = Keep::default();
    for (mi, o) in mf.insts.iter().zip(origin) {
        let Some(k) = *o else { continue };
        match mi {
            MI::FromS(_, Reg::V(x0)) if lost.contains(x0) => {
                out.from_s.extend(homes.moved.get(&k).copied());
            }
            MI::SimdOn(c, _) if homes.starts.contains(&k) => {
                out.copies.extend(lost_copies(c, &original[k], lost));
            }
            _ => {}
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-670
/// The values holding homes now (moved read-backs' sources, moved loop copies'
/// destinations): the allocator spills them last, since a spill undoes the home.
pub(super) fn homed(mf: &MFunc, (homes, origin): (&Homes, &[Option<usize>])) -> BTreeSet<u32> {
    mf.insts
        .iter()
        .zip(origin)
        .filter_map(|(mi, o)| Some((mi, (*o)?)))
        .flat_map(|(mi, k)| homed_regs(mi, homes, k))
        .collect()
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-670
/// The values holding the homes of `mi` (instruction `k` of the code [`homes`] made).
fn homed_regs(mi: &MI, homes: &Homes, k: usize) -> Vec<u32> {
    let regs: Vec<Reg> = match mi {
        MI::FromS(_, x0) if homes.moved.contains_key(&k) => vec![*x0],
        MI::SimdOn(c, _) if homes.starts.contains(&k) => c.iter().map(|p| p.0).collect(),
        _ => Vec::new(),
    };
    regs.into_iter()
        .filter_map(|r| match r {
            Reg::V(n) => Some(n),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
/// The original names of the copy destinations of `c` (a moved loop copy's SIMD start, now)
/// that are in `lost`; `orig` is that SIMD start as [`homes`] made it.
fn lost_copies(c: &[(Reg, Reg)], orig: &MI, lost: &BTreeSet<u32>) -> Vec<Reg> {
    let MI::SimdOn(oc, _) = orig else {
        return Vec::new();
    };
    c.iter()
        .zip(oc)
        .filter(|((d, _), _)| matches!(d, Reg::V(n) if lost.contains(n)))
        .map(|(_, (od, _))| *od)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{sink, with_shome, MIN_DISTANCE};
    use crate::mir::{Addr, Class, Comp, MFunc, Op2, Reg, MI};
    use std::collections::BTreeSet;

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175
    /// A region computing `x0` (lane 0) and its partner, `x1 = S(x0)` right after `SimdOff`,
    /// then `fill` instructions that read `x0` and `x1` used last (after `x0`'s last read
    /// when `late_x0` is false). Returns the function and its pointer, `x0`, `x1` and sum.
    fn region_func(fill: usize, late_x0: bool) -> (MFunc, [Reg; 4]) {
        let mut mf = MFunc {
            name: "shome".into(),
            ..Default::default()
        };
        let p = mf.vreg(Class::I1);
        mf.insts.push(MI::Mov(None, p, Reg::I(4)));
        let (a, x0, x1, acc) = (
            mf.vreg(Class::R),
            mf.vreg(Class::R),
            mf.vreg(Class::R),
            mf.vreg(Class::R),
        );
        mf.insts.push(MI::Ld(a, false, Addr::Off(p, 0)));
        mf.insts.push(MI::SimdOn(vec![(a, a)], 0));
        mf.insts
            .push(MI::Comp(None, Comp::Op2(Op2::FAdd, x0, a, a)));
        mf.insts.push(MI::SimdOff(0));
        mf.insts.push(MI::FromS(x1, x0));
        mf.insts.push(MI::Ld(acc, false, Addr::Off(p, 1)));
        for _ in 0..fill {
            mf.insts
                .push(MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, x0)));
        }
        mf.insts
            .push(MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, x1)));
        if late_x0 {
            mf.insts
                .push(MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, x0)));
        }
        mf.insts.push(MI::Mov(None, Reg::R(0), acc));
        mf.insts.push(MI::Ret);
        (mf, [p, x0, x1, acc])
    }

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175
    fn from_s_at(mf: &MFunc) -> usize {
        mf.insts
            .iter()
            .position(|m| matches!(m, MI::FromS(..)))
            .unwrap()
    }

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175
    /// With homes on, the read-back goes right before the first use of `x1` when `x0` is
    /// still read there; it stays when homes are off, when `x0` would live longer, or when
    /// the move is short.
    #[test]
    fn read_back_moves_to_first_use_only_when_it_pays() {
        let fill = MIN_DISTANCE + 4;
        let (mut mf, [_, _, x1, _]) = region_func(fill, true);
        let at = from_s_at(&mf);
        assert!(
            sink(&mut mf, &BTreeSet::new()).is_empty(),
            "homes are off by default"
        );
        let sunk = with_shome(true, || sink(&mut mf, &BTreeSet::new()));
        let to = from_s_at(&mf);
        assert_eq!(sunk.get(&to), Some(&at));
        assert!(matches!(&mf.insts[to + 1], MI::Comp(None, Comp::Op2(_, _, _, b)) if *b == x1));
        let (mut ended, _) = region_func(fill, false);
        assert!(with_shome(true, || sink(&mut ended, &BTreeSet::new())).is_empty());
        let (mut short, _) = region_func(2, true);
        assert!(with_shome(true, || sink(&mut short, &BTreeSet::new())).is_empty());
        let (mut kept, _) = region_func(fill, true);
        let k = from_s_at(&kept);
        assert!(with_shome(true, || sink(&mut kept, &BTreeSet::from([k]))).is_empty());
    }

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175
    /// The read-back stops before a call (S0-S15 are scratch) and before a later region that
    /// copies into `x0`'s PEy half.
    #[test]
    fn read_back_stops_at_calls_and_pey_writes() {
        let fill = MIN_DISTANCE + 4;
        for stop in 0..2 {
            let (mut mf, [_, x0, _, _]) = region_func(fill, true);
            let at = from_s_at(&mf) + 2 + MIN_DISTANCE;
            let barrier = if stop == 0 {
                vec![MI::Call("_f".into())]
            } else {
                vec![MI::SimdOn(vec![(x0, x0)], 0), MI::SimdOff(0)]
            };
            mf.insts.splice(at..at, barrier);
            with_shome(true, || sink(&mut mf, &BTreeSet::new()));
            assert_eq!(from_s_at(&mf), at - 1, "stop {stop}:\n{}", mf.listing());
        }
    }

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-219
    /// Under register pressure an allocation with homes passes the allocation check and keeps
    /// the SIMD region free of stack accesses on both CPUs.
    #[test]
    fn homes_allocate_and_check_under_pressure() {
        use sharc_isa::target::Cpu;
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let (mut mf, [p, _, _, acc]) = region_func(MIN_DISTANCE + 4, true);
            let at = from_s_at(&mf) + 1;
            let hot: Vec<Reg> = (0..18).map(|_| mf.vreg(Class::R)).collect();
            let loads = hot
                .iter()
                .enumerate()
                .map(|(k, &h)| MI::Ld(h, false, Addr::Off(p, 10 + k as i32)));
            mf.insts.splice(at..at, loads.collect::<Vec<_>>());
            let end = mf.insts.len() - 2;
            let sums = hot
                .iter()
                .map(|&h| MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, h)));
            mf.insts.splice(end..end, sums.collect::<Vec<_>>());
            crate::hooks::inject::set("check_ra", true);
            let res =
                crate::target::with(cpu, || with_shome(true, || super::super::allocate(&mut mf)));
            crate::hooks::inject::set("check_ra", false);
            assert!(res.is_ok(), "{cpu:?}: {res:?}");
            assert!(mf.ra_check_failed.is_none(), "{:?}", mf.ra_check_failed);
            assert!(crate::simd::regions_clean(&mf), "\n{}", mf.listing());
            assert_eq!(crate::simd::check_stack_free(&mf), Ok(()));
        }
    }
}
