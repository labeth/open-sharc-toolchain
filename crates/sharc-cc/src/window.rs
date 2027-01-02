// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Index windows (research DESIGN (a) SF-1, the window part): a memory access packs beside a
//! computation only with an immediate offset of -32..31 (instruction type 4, PGR 9-17). A
//! loop whose accesses through a base register (the frame pointer, a DSP state pointer)
//! reach further gets a spare index register `Iw = MODIFY(B, c)` before its DO, and every
//! access `DM(o, B)` of the loop with `o - c` in that range becomes `DM(o - c, Iw)`: the
//! same word, now packable. Several windows per loop, as long as spare registers last.
//!
//! Conditions: the loop is a DO loop without assembly; `B` is not written anywhere in the
//! loop (its blocks after the DO range included) and is not circular (no B or L register
//! is written in the function, so `L` is 0 as at every function boundary, docs/abi.md);
//! `Iw` is of `B`'s DAG, unused anywhere else in the function, and callee-saved when the
//! loop calls. The registers are chosen on a trial of the finished frame ([`wanted`]) and
//! then added to the registers the frame saves, so the windows are applied to the final
//! layout ([`apply`]).
//!
//! The windows are recorded in [`MFunc::windows`]: crate::slotfill compares their accesses
//! with the base's (one word, one address), and keeps the frame private when only windows
//! hold frame addresses.

use crate::mir::{Addr, MFunc, Reg, Sys, MI};
use std::collections::{BTreeMap, BTreeSet};

/// Fewest far accesses a window must cover to pay for its register.
const MIN_COVER: usize = 3;

/// One window: register, base, offset (`Iw = B + c`).
pub type Window = (Reg, Reg, i32);

// TRLC-LINKS: REQ-TC-334
/// Give dense argument fields a signed six-bit window before allocation. An
/// argument used only for field reads can then reuse its own index register.
pub(crate) fn argument_windows(mf: &mut MFunc) {
    if !crate::target::five_stage() || !enabled() {
        return;
    }
    let args = argument_pointers(mf);
    if args.is_empty() || !circular_regs(mf).is_empty() {
        return;
    }
    for (k, base) in args.into_iter().rev() {
        if dense_reads(&mf.insts, k, base) {
            move_reads(mf, k, base);
        }
    }
}

// TRLC-LINKS: REQ-TC-334
/// Lets the short reads through `base` after `k` go through a window 32 words on.
fn move_reads(mf: &mut MFunc, k: usize, base: Reg) {
    let w = mf.vreg_like(base);
    for mi in &mut mf.insts[k + 1..] {
        match mi {
            MI::Ld(_, _, Addr::Off(b, o @ 0..=63)) if *b == base => {
                *b = w;
                *o -= 32;
            }
            _ => {}
        }
    }
    mf.insts.insert(k + 1, MI::Modify(w, base, 32));
}

// TRLC-LINKS: REQ-TC-334
/// The pointer arguments of `mf`: where each gets its virtual register, and that register. An
/// interrupt handler has none.
fn argument_pointers(mf: &MFunc) -> Vec<(usize, Reg)> {
    use crate::mir::Class;
    if mf.interrupt || mf.fast_interrupt {
        return Vec::new();
    }
    mf.insts
        .iter()
        .enumerate()
        .skip(1)
        .map_while(|(k, mi)| match mi {
            MI::Mov(None, r @ Reg::V(_), Reg::R(_)) => Some((k, *r)),
            _ => None,
        })
        .filter(|(_, r)| matches!(mf.class_of(*r), Some(Class::I1 | Class::I2)))
        .collect()
}

// TRLC-LINKS: REQ-TC-334
/// Whether the argument `base`, set at `k`, is only read through, and at many far fields.
/// Keep sparse fields on the original base: extending a second
/// pointer's lifetime can cost more spills than the loads save.
fn dense_reads(insts: &[MI], k: usize, base: Reg) -> bool {
    let far = insts
        .iter()
        .filter(|mi| matches!(mi, MI::Ld(_, _, Addr::Off(b, 32..=63)) if *b == base))
        .count();
    let changes = |mi: &MI| {
        matches!(mi, MI::St(_, _, Addr::Off(b, _)) if *b == base)
            || mi.defs_uses().0.contains(&base)
    };
    far > 16 && !insts[k + 1..].iter().any(changes)
}

thread_local! {
    pub(crate) static FORCE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-334, REQ-TC-335
/// Runs `f` with index windows forced on or off.
pub fn with_windows<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = FORCE.with(|c| c.replace(Some(on)));
    let r = f();
    FORCE.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-334
/// Whether index windows are on (default); `SHARC_CC_WINDOWS=0` turns them off;
/// [`with_windows`] overrides it.
pub fn enabled() -> bool {
    if let Some(on) = FORCE.with(std::cell::Cell::get) {
        return on;
    }
    std::env::var_os("SHARC_CC_WINDOWS").is_none_or(|v| v != "0")
}

/// A DO loop: the DO's index and its blocks' instruction indices.
struct Loop {
    at: usize,
    insts: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-334
/// The spare registers the windows of `mf` (with its frame finished) would use, of those
/// not in `used`.
pub fn wanted(mf: &MFunc, used: &BTreeSet<Reg>) -> Vec<Reg> {
    if !enabled() || !eligible(mf) {
        return Vec::new();
    }
    let loops = do_loops(mf);
    let mut regs: Vec<Reg> = choose(mf, &loops, &spare_regs(mf, used))
        .into_iter()
        .map(|(_, w)| w.0)
        .collect();
    regs.sort();
    regs.dedup();
    regs
}

// TRLC-LINKS: REQ-TC-334
/// Applies the windows of `mf` (frame finished) using the spare registers `regs`.
pub fn apply(mf: &mut MFunc, regs: &[Reg]) {
    if regs.is_empty() || !eligible(mf) {
        return;
    }
    let loops = do_loops(mf);
    let mut inserts: Vec<(usize, MI)> = Vec::new();
    for (li, w) in choose(mf, &loops, regs) {
        rewrite(mf, &loops[li], w);
        inserts.push((loops[li].at, MI::Modify(w.0, w.1, w.2)));
        mf.windows.push(w);
    }
    inserts.sort_by_key(|(k, _)| std::cmp::Reverse(*k));
    for (k, mi) in inserts {
        mf.insts.insert(k, mi);
    }
}

/// A far access: instruction, offset, estimated executions.
type Far = (usize, i32, u64);

// TRLC-LINKS: REQ-TC-334
/// The windows of all loops of `mf` (loop index, window), each time the one whose far
/// accesses weigh most (estimated executions, regalloc::frequencies) over all loops and
/// bases, while it covers [`MIN_COVER`] accesses and a register of `regs` of the base's DAG
/// is free in that loop (not used by a window of an overlapping loop; callee-saved if the
/// loop calls). Accesses a window covers count for no other window.
fn choose(mf: &MFunc, loops: &[Loop], regs: &[Reg]) -> Vec<(usize, Window)> {
    let freq = crate::regalloc::frequencies(mf);
    let mut far: Vec<BTreeMap<Reg, Vec<Far>>> =
        loops.iter().map(|lp| far_accesses(mf, lp, &freq)).collect();
    let cx = Choice { mf, loops, regs };
    let mut out: Vec<(usize, Window)> = Vec::new();
    while let Some((li, base, c)) = best_window(&far) {
        let Some(r) = cx.free_reg((li, base), &out) else {
            far[li].remove(&base);
            continue;
        };
        out.push((li, (r, base, c)));
        let covered: BTreeSet<usize> = far[li][&base]
            .iter()
            .filter(|f| near(f.1 - c))
            .map(|f| f.0)
            .collect();
        uncover(&mut far, base, &covered);
    }
    out
}

// TRLC-LINKS: REQ-TC-334
/// Drops the far accesses through `base` of the instructions `covered` from every loop.
fn uncover(far: &mut [BTreeMap<Reg, Vec<Far>>], base: Reg, covered: &BTreeSet<usize>) {
    for v in far.iter_mut().filter_map(|m| m.get_mut(&base)) {
        v.retain(|f| !covered.contains(&f.0));
    }
}

// TRLC-LINKS: REQ-TC-334
/// The heaviest window over all loops and bases: (loop, base, centre).
fn best_window(far: &[BTreeMap<Reg, Vec<Far>>]) -> Option<(usize, Reg, i32)> {
    far.iter()
        .enumerate()
        .flat_map(|(li, m)| {
            m.iter().filter_map(move |(b, v)| {
                let offs: Vec<(i32, u64)> = v.iter().map(|f| (f.1, f.2)).collect();
                best_center(&offs).map(|(c, w, n)| (li, *b, c, w, n))
            })
        })
        .filter(|x| x.4 >= MIN_COVER)
        .max_by_key(|x| (x.3, std::cmp::Reverse((x.0, x.1))))
        .map(|x| (x.0, x.1, x.2))
}

/// What the window choice of a function works with: its loops and the registers allowed.
struct Choice<'a> {
    mf: &'a MFunc,
    loops: &'a [Loop],
    regs: &'a [Reg],
}

impl Choice<'_> {
    // TRLC-LINKS: REQ-TC-334
    /// A register for a window of loop `li` on `base`: of the base's DAG, not taken by a
    /// window of a loop sharing instructions with `li` (`taken`), callee-saved if `li` calls.
    fn free_reg(&self, (li, base): (usize, Reg), taken: &[(usize, Window)]) -> Option<Reg> {
        let lp = &self.loops[li];
        let calls = lp
            .insts
            .iter()
            .any(|k| crate::peep::is_call(&self.mf.insts[*k]));
        let dag2 = matches!(base, Reg::I(b) if b >= 8);
        let kind_ok = |r: &Reg| {
            let same_dag = matches!(r, Reg::I(n) if (*n >= 8) == dag2);
            same_dag && (!calls || !crate::regalloc::caller_saved(*r))
        };
        let overlaps = |o: usize| {
            let other = &self.loops[o].insts;
            other.iter().any(|k| lp.insts.binary_search(k).is_ok())
        };
        let busy = |r: &Reg| taken.iter().any(|(o, w)| w.0 == *r && overlaps(*o));
        let held = if loop_local() {
            held_in_loop(self.mf, lp)
        } else {
            BTreeSet::new()
        };
        self.regs
            .iter()
            .copied()
            .find(|r| kind_ok(r) && !busy(r) && !held.contains(r))
    }
}

// TRLC-LINKS: REQ-TC-1371
/// Whether a window may take an index register that other code of the function names, when
/// the loop leaves it free (`SHARC_CC_WINDOW_LOOP=1`): named by no instruction of the loop and
/// dead after its DO, so no value lives across the loop in it (crate::sstream's rule for its
/// registers). Without it a window takes only registers the whole function leaves unnamed: a
/// steady loop entered from a general copy that the allocator gave those registers got fewer
/// windows than the same loop alone.
pub(crate) fn loop_local() -> bool {
    sir::clock::settings::switch_on("SHARC_CC_WINDOW_LOOP")
}

// TRLC-LINKS: REQ-TC-1371
/// The registers loop `lp` holds: those its instructions name and those live after its DO.
fn held_in_loop(mf: &MFunc, lp: &Loop) -> BTreeSet<Reg> {
    let mut held = crate::slp_tv::live_after(mf, lp.at);
    for k in std::iter::once(lp.at).chain(lp.insts.iter().copied()) {
        let (d, u) = mf.insts[k].defs_uses();
        held.extend(d);
        held.extend(u);
    }
    held
}

// TRLC-LINKS: REQ-TC-334
/// No assembly and no handler (their register saving is special).
pub(crate) fn eligible(mf: &MFunc) -> bool {
    !mf.interrupt
        && !mf.fast_interrupt
        && !mf
            .insts
            .iter()
            .any(|m| matches!(m, MI::Raw(_) | MI::Asm(_)))
}

// TRLC-LINKS: REQ-TC-334
/// The parts of an instruction.
fn parts(mi: &MI) -> &[MI] {
    match mi {
        MI::Multi(v) => v,
        m => std::slice::from_ref(m),
    }
}

// TRLC-LINKS: REQ-TC-334, REQ-TC-1371
/// Allocatable index registers that no instruction of `mf` names and that are not in
/// `used` (I1/I9 excluded where SIMD broadcast loads use them implicitly); with
/// [`loop_local`] every allocatable one but the allocator's reserved one, each loop then
/// leaving out those it holds ([`held_in_loop`]).
fn spare_regs(mf: &MFunc, used: &BTreeSet<Reg>) -> Vec<Reg> {
    let mut named: BTreeSet<Reg> = BTreeSet::new();
    if !loop_local() {
        named.extend(used.iter().copied());
        for mi in &mf.insts {
            let (d, u) = mi.defs_uses();
            named.extend(d);
            named.extend(u);
        }
    }
    named.extend(crate::regalloc::reserved());
    let broadcast = mf
        .insts
        .iter()
        .any(|mi| matches!(mi, MI::SimdOn(_, extra) if *extra != 0));
    if broadcast {
        named.extend([Reg::I(1), Reg::I(9)]);
    }
    let dag1 = crate::regalloc::order(crate::mir::Class::I1);
    let dag2 = crate::regalloc::order(crate::mir::Class::I2);
    dag1.into_iter()
        .chain(dag2)
        .filter(|r| !named.contains(r))
        .collect()
}

// TRLC-LINKS: REQ-TC-334
/// The DO loops of `mf` with the instructions of their natural loop's blocks.
fn do_loops(mf: &MFunc) -> Vec<Loop> {
    let g = crate::regalloc::cfg(mf);
    let loops = crate::regalloc::natural_loops(&g);
    let mut out = Vec::new();
    for (at, mi) in mf.insts.iter().enumerate() {
        if !matches!(mi, MI::Do(..)) {
            continue;
        }
        let Some(head) = g.blocks.iter().position(|(s, _)| *s == at + 1) else {
            continue;
        };
        let Some((_, blocks)) = loops.iter().find(|(h, _)| *h == head) else {
            continue;
        };
        let mut insts: Vec<usize> = blocks
            .iter()
            .flat_map(|b| g.blocks[*b].0..g.blocks[*b].1)
            .collect();
        insts.sort_unstable();
        out.push(Loop { at, insts });
    }
    out
}

// TRLC-LINKS: REQ-TC-334
/// An offset an access can pack with.
pub(crate) fn near(o: i32) -> bool {
    (-32..=31).contains(&o)
}

// TRLC-LINKS: REQ-TC-334
/// The window centre covering the most weight of `offs` (offset, weight), with that weight
/// and the number of accesses it covers.
fn best_center(offs: &[(i32, u64)]) -> Option<(i32, u64, usize)> {
    offs.iter()
        .map(|(o, _)| {
            let c = o + 32;
            let cov = offs.iter().filter(|(x, _)| near(*x - c));
            let (w, n) = cov.fold((0, 0), |(w, n), (_, f)| (w + f, n + 1));
            (c, w, n)
        })
        .max_by_key(|(c, w, _)| (*w, std::cmp::Reverse(*c)))
}

// TRLC-LINKS: REQ-TC-334
/// The far accesses of the loop through each base `B` that the loop does not write and
/// that is not circular, with their estimated executions (`freq`).
fn far_accesses(mf: &MFunc, lp: &Loop, freq: &[u64]) -> BTreeMap<Reg, Vec<Far>> {
    let written: BTreeSet<Reg> = lp
        .insts
        .iter()
        .flat_map(|k| mf.insts[*k].defs_uses().0)
        .collect();
    let circular = circular_regs(mf);
    let fixed = |b: &Reg| !written.contains(b) && !circular.contains(b);
    let mut far: BTreeMap<Reg, Vec<Far>> = BTreeMap::new();
    let accesses = lp
        .insts
        .iter()
        .flat_map(|k| parts(&mf.insts[*k]).iter().map(move |p| (*k, p)))
        .filter_map(|(k, p)| match p {
            MI::Ld(_, _, Addr::Off(b, o)) | MI::St(_, _, Addr::Off(b, o)) => Some((k, *b, *o)),
            _ => None,
        });
    for (k, b, o) in accesses.filter(|(_, b, o)| !near(*o) && fixed(b)) {
        far.entry(b).or_default().push((k, o, freq[k]));
    }
    far
}

// TRLC-LINKS: REQ-TC-334
/// Index registers whose B or L register the function writes (circular buffers).
pub(crate) fn circular_regs(mf: &MFunc) -> BTreeSet<Reg> {
    mf.insts
        .iter()
        .flat_map(|m| m.defs_uses().0)
        .filter_map(|r| match r {
            Reg::Sys(Sys::B(n) | Sys::L(n)) => Some(Reg::I(n)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-334
/// Rewrites the loop's `DM(o, B)` accesses that window `w` covers to `DM(o - c, Iw)`.
fn rewrite(mf: &mut MFunc, lp: &Loop, (w, base, c): Window) {
    let fix = |a: &mut Addr| match a {
        Addr::Off(b, o) if *b == base && !near(*o) && near(*o - c) => *a = Addr::Off(w, *o - c),
        _ => {}
    };
    for k in &lp.insts {
        let ps: Vec<&mut MI> = match &mut mf.insts[*k] {
            MI::Multi(v) => v.iter_mut().collect(),
            m => vec![m],
        };
        let addrs = ps.into_iter().filter_map(|p| match p {
            MI::Ld(_, _, a) | MI::St(_, _, a) => Some(a),
            _ => None,
        });
        addrs.for_each(fix);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-334
    #[test]
    fn argument_window_preserves_word_addresses_and_rejects_moving_bases() {
        use sharc_isa::target::Cpu;
        crate::target::with(Cpu::Adsp21489, || {
            let mut mf = MFunc::default();
            let base = mf.vreg(crate::mir::Class::I1);
            mf.insts = vec![MI::Def(vec![Reg::R(4)]), MI::Mov(None, base, Reg::R(4))];
            mf.insts
                .extend((0..=64).map(|o| MI::Ld(Reg::R(1), false, Addr::Off(base, o))));
            let mut moving = mf.clone();
            moving.insts.push(MI::Modify(base, base, 1));
            let before = moving.insts.clone();
            argument_windows(&mut moving);
            assert_eq!(moving.insts, before);
            argument_windows(&mut mf);
            let MI::Modify(w, b, 32) = mf.insts[2] else {
                panic!("missing window")
            };
            assert_eq!(b, base);
            for (o, mi) in mf.insts[3..].iter().enumerate() {
                let addr = if o == 64 {
                    Addr::Off(base, 64)
                } else {
                    Addr::Off(w, o as i32 - 32)
                };
                assert_eq!(*mi, MI::Ld(Reg::R(1), false, addr));
            }
        });
    }

    // TRLC-LINKS: REQ-TC-334
    /// The centre covers the densest 64-word range; near offsets need no window.
    #[test]
    fn centre_covers_the_most() {
        let offs = [(-40, 1), (-45, 1), (-50, 1), (-200, 1), (-201, 1), (60, 1)];
        let (c, w, n) = best_center(&offs).unwrap();
        assert_eq!((w, n), (3, 3));
        assert!(offs[..3].iter().all(|(o, _)| near(o - c)));
        // Weight beats count.
        let hot = [(-40, 1), (-45, 1), (-50, 1), (-200, 10)];
        assert_eq!(best_center(&hot).unwrap().1, 10);
        assert!(near(31) && near(-32) && !near(32) && !near(-33));
    }

    // TRLC-LINKS: REQ-TC-334
    /// A DO loop with three far accesses through I4 gets a window register (the first free
    /// allocatable DAG1 one) set before the DO, and the accesses go through it; a loop that
    /// writes its base gets none.
    #[test]
    fn far_loop_accesses_get_a_window() {
        let at = |o: i32| Addr::Off(Reg::I(4), o);
        let body = vec![
            MI::Ld(Reg::R(2), false, at(100)),
            MI::St(Reg::R(2), false, at(101)),
            MI::Ld(Reg::R(3), false, at(102)),
        ];
        let func = |body: Vec<MI>| MFunc {
            insts: [
                vec![MI::Do(Reg::R(0), 1)],
                body,
                vec![MI::LoopEnd(1), MI::Ret],
            ]
            .concat(),
            ..Default::default()
        };
        let mut mf = func(body.clone());
        let regs = wanted(&mf, &BTreeSet::new());
        assert_eq!(regs, vec![Reg::I(0)]);
        apply(&mut mf, &regs);
        assert_eq!(mf.insts[0], MI::Modify(Reg::I(0), Reg::I(4), 132));
        assert_eq!(
            mf.insts[2],
            MI::Ld(Reg::R(2), false, Addr::Off(Reg::I(0), -32))
        );
        assert_eq!(mf.windows, vec![(Reg::I(0), Reg::I(4), 132)]);
        let mut stepped = body;
        stepped.push(MI::Modify(Reg::I(4), Reg::I(4), 1));
        assert!(wanted(&func(stepped), &BTreeSet::new()).is_empty());
    }

    // TRLC-LINKS: REQ-TC-1371
    /// With `SHARC_CC_WINDOW_LOOP=1` a window takes a register that code before the loop uses
    /// and leaves dead at the DO; without it, only one the function never names. A register
    /// whose value lives across the loop is never taken.
    #[test]
    fn a_window_takes_a_register_its_loop_leaves_free() {
        let at = |o: i32| Addr::Off(Reg::I(4), o);
        let body = vec![
            MI::Ld(Reg::R(2), false, at(100)),
            MI::St(Reg::R(2), false, at(101)),
            MI::Ld(Reg::R(3), false, at(102)),
        ];
        let named: Vec<Reg> = [0, 1, 2, 3, 5].map(Reg::I).to_vec();
        let func = |after: Vec<MI>| MFunc {
            insts: [
                named
                    .iter()
                    .map(|r| MI::Ld(Reg::R(4), false, Addr::Off(*r, 0)))
                    .collect(),
                vec![MI::Do(Reg::R(0), 1)],
                body.clone(),
                vec![MI::LoopEnd(1)],
                after,
                vec![MI::Ret],
            ]
            .concat(),
            ..Default::default()
        };
        let local = |mf: &MFunc| {
            sir::clock::settings::with("SHARC_CC_WINDOW_LOOP", "1", || wanted(mf, &BTreeSet::new()))
        };
        let dead = func(Vec::new());
        assert!(wanted(&dead, &BTreeSet::new()).is_empty());
        assert_eq!(local(&dead), vec![Reg::I(0)]);
        // I0 read after the loop: its value lives across it, so the window takes I1.
        let live = func(vec![MI::Ld(Reg::R(5), false, Addr::Off(Reg::I(0), 1))]);
        assert_eq!(local(&live), vec![Reg::I(1)]);
    }
}
