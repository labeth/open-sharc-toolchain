// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Filled SIMD toggles: the effect-latency slot after `BIT SET/CLR MODE1 PEYEN` holds an
//! instruction instead of a NOP (`SHARC_CC_MODE_FILL`, on by default; `0` turns it off).
//! Design: docs/perf.md, "Filled SIMD toggles".
//!
//! The instruction right after a MODE1 write still runs with the old mode (one instruction of
//! effect latency, PGR A-31..A-34), so a SIMD region starts `BIT SET MODE1 PEYEN; NOP` and
//! ends `BIT CLR MODE1 PEYEN; NOP` ([`MI::SimdOn`], [`MI::SimdOff`]). An instruction whose
//! behaviour does not depend on the bits the toggle changes may take the NOP's place: it does
//! the same in either mode, so also when an interrupt between the toggle and it lets it run
//! (again) with the new mode (the simulator counts effect latency in cycles; an interrupt
//! entry ends it). Such an instruction is a DAG `MODIFY` of an index register other than the
//! frame and stack pointers: DAG operations happen once in SIMD mode (PGR 6-26), and the
//! hazard rules of sharc-as (H4-H6, docs/assembler.md) list no dependence of it on PEYEN,
//! BDCST1 or BDCST9 ([`mode_free`]). Toggles that change other bits are left alone.
//!
//! The nearest such instruction of the straight-line run before the toggle (or after it)
//! moves into the slot, never the last instruction of a hardware loop (it would leave the
//! loop) and never into the slot of a toggle that ends a loop ([`ends_loop`]), when no
//! instruction it passes depends on it ([`crate::dagdist`]'s dependences), the DAG and result
//! stalls of the code around do not grow and no more PM-bus conflicts miss the instruction
//! cache (the NOP's word goes, so the code after the toggle moves up; crate::lib `pm_cached`,
//! weighted by executions): the toggle then takes one cycle less. The toggle is marked
//! [`FILLED`]; it is emitted without its NOP, and the final check (crate::loopcheck) requires
//! the instruction after it to be mode free and the toggle not to end a loop. Not in code that
//! runs from external memory (two instructions of effect latency there, PGR table A-11).

use crate::mir::{MFunc, Reg, BDCST1, BDCST9, MI, PEYEN};

/// Marks a [`MI::SimdOn`] or [`MI::SimdOff`] whose effect-latency slot holds the next
/// instruction (no NOP). Not a MODE1 bit (PGR A-5 leaves bits 25-31 unused); never written to
/// MODE1.
pub const FILLED: u32 = 1 << 31;

/// How many instructions before or after a toggle are searched for one to fill its slot.
const REACH: usize = 6;

/// Instructions of context on each side for the stall estimate.
const CONTEXT: usize = 8;

// TRLC-LINKS: REQ-TC-1280, REQ-TC-1335
/// Whether toggles are filled (`SHARC_CC_MODE_FILL`; on by default, REQ-TC-1335).
pub fn enabled() -> bool {
    sir::clock::settings::switch_on("SHARC_CC_MODE_FILL")
}

// TRLC-LINKS: REQ-TC-1280
/// Whether `mi` behaves the same whether or not the MODE1 bits `bits` are set: a DAG
/// `MODIFY` of an index register other than I6/I7, when `bits` are only PEYEN, BDCST1 and
/// BDCST9 (module doc).
pub fn mode_free(mi: &MI, bits: u32) -> bool {
    if bits & !(PEYEN | BDCST1 | BDCST9) != 0 {
        return false;
    }
    let dag = |r: &Reg| matches!(r, Reg::I(n) if *n != 6 && *n != 7);
    match mi {
        MI::Modify(d, s, _) => dag(d) && dag(s),
        MI::ModifyM(d, s, m) => dag(d) && dag(s) && matches!(m, Reg::M(_)),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-1280
/// The MODE1 bits toggle `mi` changes, if it is an unfilled SIMD toggle.
fn unfilled_toggle(mi: &MI) -> Option<u32> {
    match mi {
        MI::SimdOn(_, e) | MI::SimdOff(e) if e & FILLED == 0 => Some(PEYEN | e),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1280
/// Fills the slots of the SIMD toggles of `mf` (module doc).
pub fn run(mf: &mut MFunc) {
    if !enabled() || mf.external_code {
        return;
    }
    let mut k = 0;
    while k < mf.insts.len() {
        if let Some(bits) = unfilled_toggle(&mf.insts[k]) {
            k = fill(mf, (k, bits));
        }
        k += 1;
    }
}

// TRLC-LINKS: REQ-TC-1280
/// Fills the slot of the toggle at `k` (changing `bits`) if a candidate pays; returns the
/// toggle's index afterwards.
fn fill(mf: &mut MFunc, (k, bits): (usize, u32)) -> usize {
    if ends_loop(mf, k) {
        // The slot would be the loop's first instruction on the way back.
        return k;
    }
    let cands: Vec<usize> = before(mf, (k, bits))
        .into_iter()
        .chain(after(mf, (k, bits)))
        .collect();
    let misses = std::cell::OnceCell::new();
    let best = cands
        .into_iter()
        .filter_map(|j| {
            let (moved, at, end) = moved(mf, (j, k));
            // The same instructions on both sides: the move and the reordered run stay
            // inside the range.
            let range = (j.min(k).saturating_sub(CONTEXT), end.max(j + 1) + CONTEXT);
            let (after, before) = (stalls_in(&moved, range), stalls_in(mf, range));
            let pays =
                after <= before && pm_misses(&moved) <= *misses.get_or_init(|| pm_misses(mf));
            pays.then_some((after as i64 - before as i64, j, moved, at))
        })
        .min_by_key(|c| (c.0, c.1));
    let Some((_, _, moved, at)) = best else {
        return k;
    };
    *mf = moved;
    at
}

// TRLC-LINKS: REQ-TC-1280
/// `mf` with the instruction at `j` moved into the slot of the toggle at `k` and the run of
/// simple instructions after it reordered where that saves DAG stalls (crate::dagdist: the
/// filler's register writes are nearer its readers now); the toggle's new index and the end
/// of that run.
fn moved(mf: &MFunc, (j, k): (usize, usize)) -> (MFunc, usize, usize) {
    let mut out = mf.clone();
    let x = out.insts.remove(j);
    let at = if j < k { k - 1 } else { k };
    match &mut out.insts[at] {
        MI::SimdOn(_, e) | MI::SimdOff(e) => *e |= FILLED,
        _ => unreachable!("a toggle"),
    }
    out.insts.insert(at + 1, x);
    let n = crate::dagdist::reorder_at(&mut out, at + 2);
    (out, at, at + 2 + n)
}

// TRLC-LINKS: REQ-TC-1280
/// Whether the scan for a candidate stops at index `p`: neither a simple instruction
/// (crate::dagdist::simple: labels, branches, toggles, raw code stop it) nor a transfer
/// between the processing elements' registers (`Sd = Rs`, `Rd = Sn`, which the copies of a
/// region's entry and its results are), or in the delay slots of a branch.
fn stops(mf: &MFunc, p: usize) -> bool {
    let branch_before = (1..=2).any(|d| p >= d && mf.insts[p - d].is_branch());
    let m = &mf.insts[p];
    let passable = crate::dagdist::simple(m) || matches!(m, MI::ToS(_) | MI::FromS(..));
    !passable || branch_before
}

// TRLC-LINKS: REQ-TC-1280
/// Candidates before the toggle at `k`: mode-free instructions of the run before it that no
/// instruction between them and the toggle depends on.
fn before(mf: &MFunc, (k, bits): (usize, u32)) -> Vec<usize> {
    let mut out = Vec::new();
    let mut j = k;
    while j > 0 && k - j < REACH {
        j -= 1;
        if stops(mf, j) || ends_loop(mf, j) {
            break;
        }
        let free = (j + 1..k).all(|p| !crate::dagdist::dependent(&mf.insts[j], &mf.insts[p]));
        if mode_free(&mf.insts[j], bits) && free {
            out.push(j);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-1280, REQ-TC-1331
/// Whether the instruction at `k` is the last one of a finished hardware loop: the end label
/// of a DO (crate::peep::finish_loops) stands right before it. Moved past a toggle after it,
/// it would leave the loop.
pub(crate) fn ends_loop(mf: &MFunc, k: usize) -> bool {
    let labels = mf.insts[..k]
        .iter()
        .rev()
        .take_while(|m| crate::is_marker(m))
        .filter_map(|m| match m {
            MI::Label(l) => Some(*l),
            _ => None,
        });
    let is_end = |l: u32| {
        mf.insts
            .iter()
            .any(|m| matches!(m, MI::Do(_, x) if *x == l))
    };
    labels.into_iter().any(is_end)
}

// TRLC-LINKS: REQ-TC-1280
/// Candidates after the toggle at `k`: mode-free instructions of the run after it that do
/// not depend on an instruction between the toggle and them.
fn after(mf: &MFunc, (k, bits): (usize, u32)) -> Vec<usize> {
    let mut out = Vec::new();
    for j in k + 1..(k + 1 + REACH).min(mf.insts.len()) {
        if stops(mf, j) {
            break;
        }
        let free = (k + 1..j).all(|p| !crate::dagdist::dependent(&mf.insts[p], &mf.insts[j]));
        if mode_free(&mf.insts[j], bits) && free {
            out.push(j);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-1280
/// The instruction words of `mf.insts[lo..hi]`, in order: an instruction, or `None` for a
/// word of a toggle (its `S` copies, the MODE1 write, the NOP unless filled) or for a further
/// copy of `Sd = Rs` copies.
fn words(mf: &MFunc, (lo, hi): (usize, usize)) -> Vec<Option<&MI>> {
    let mut out = Vec::new();
    for mi in &mf.insts[lo..hi.min(mf.insts.len())] {
        match mi {
            MI::SimdOn(rs, e) => {
                let n = rs.len() + 1 + usize::from(e & FILLED == 0);
                out.extend(std::iter::repeat_n(None, n));
            }
            MI::SimdOff(e) => {
                out.extend(std::iter::repeat_n(None, 1 + usize::from(e & FILLED == 0)));
            }
            MI::ToS(rs) => {
                out.push(Some(mi));
                out.extend(std::iter::repeat_n(None, rs.len().saturating_sub(1)));
            }
            MI::Label(_) | MI::Loc(..) | MI::Use(_) | MI::Def(_) => {}
            m => out.push(Some(m)),
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-1280
/// The parts of an instruction (a bundle's, or itself).
fn parts(mi: &MI) -> &[MI] {
    match mi {
        MI::Multi(v) => v,
        m => std::slice::from_ref(m),
    }
}

// TRLC-LINKS: REQ-TC-1280
/// The PM-bus accesses of `mf` whose conflict the instruction cache does not hold
/// (crate::pm_cached), weighted by their estimated executions.
fn pm_misses(mf: &MFunc) -> u64 {
    let cached = crate::pm_cached(mf);
    let freq = crate::regalloc::frequencies(mf);
    (0..mf.insts.len())
        .filter(|k| !cached[*k] && crate::is_pm_access(&mf.insts[*k]))
        .map(|k| freq[k])
        .sum()
}

// TRLC-LINKS: REQ-TC-1280
/// Estimated stall cycles of the words of `mf.insts[lo..hi]`: DAG register writes used too
/// early (crate::dag_stall_at) and, on SHARC+, computation results read too early (the worst
/// producer of each reader, crate::sched::result_stall).
fn stalls_in(mf: &MFunc, range: (usize, usize)) -> u64 {
    let w = words(mf, range);
    let mut total = 0u64;
    for (j, y) in w.iter().enumerate() {
        let Some(y) = y else { continue };
        total += (1..=crate::dag_window().min(j))
            .filter_map(|d| Some(crate::dag_stall_at(w[j - d]?, y, d)))
            .sum::<u64>();
        if crate::postsched::enabled() {
            total += worst_result_stall(mf, (&w, j), y);
        }
    }
    total
}

// TRLC-LINKS: REQ-TC-1280
/// The longest result stall of word `y` at `j` of `w` on any earlier word (SHARC+).
fn worst_result_stall(mf: &MFunc, (w, j): (&[Option<&MI>], usize), y: &MI) -> u64 {
    let worst = (1..=crate::result_window().min(j))
        .filter_map(|d| Some((d, w[j - d]?)))
        .flat_map(|(d, x)| {
            parts(x).iter().flat_map(move |a| {
                parts(y)
                    .iter()
                    .map(move |b| crate::sched::result_stall(mf, (a, b), d as i32))
            })
        })
        .max()
        .unwrap_or(0);
    worst.max(0) as u64
}
