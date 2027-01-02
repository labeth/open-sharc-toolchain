// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Loop vectorisation for the two processing elements (SIMD, PGR 3-40..3-42, 6-26): an
//! innermost hardware loop whose iterations are independent runs two iterations per pass,
//! iteration 2k in PEx (R registers) and 2k + 1 in PEy (S registers).
//!
//! Eligible bodies are straight-line code of unconditional ALU/multiplier/shifter
//! computations and register moves on data registers, and loads/stores of data registers
//! through pointers that the body uses exactly once each, post-modified by +1 (or all by
//! -1). Every value computed in the body is used only later in the same iteration, so each
//! lane computes exactly what one iteration computed before (bit for bit), except
//! reductions: an accumulator updated once per iteration by `acc = acc + t`, `t + acc` or
//! `acc - t` keeps one partial sum per processing element (PEy's starts at 0) and the two are
//! added after the loop. Integer reductions are exact in any order (addition modulo 2^32;
//! ALUSAT is clear, docs/abi.md); float ones only with reassociable additions
//! (`-ffast-math`, [`MFunc::reassoc`]), since the split changes the rounding. In SIMD mode a
//! normal-word access also moves the implicit word at address + 1 (PGR table 6-4), so a
//! pointer post-modified by 2 walks two iterations per pass.
//!
//! ```text
//!     if some store's pointer - an earlier access's pointer == step: goto fallback
//!     pairs = n >> 1;  if pairs == 0 goto tail
//!     M4 = M12 = 2 * step;  Sx = Rx for loop invariants;  BIT SET MODE1 PEYEN;  NOP
//!     LCNTR = pairs, DO body (pointers post-modified by M4 / M12)
//!     BIT CLR MODE1 PEYEN;  NOP
//!     acc = acc + S(acc) for each reduction
//! tail:
//!     if n & 1: the body once (SISD)
//!     goto exit
//! fallback:
//!     the original loop
//! ```
//!
//! The pointer check keeps memory order: running iterations i and i + 1 together moves the
//! accesses of i + 1 before the later accesses of i; with all pointers stepping by `s`,
//! access a (earlier in the body) of i + 1 and access b of i touch the same word iff
//! `pb - pa == s` at loop entry.

mod analyse;
mod deinterleave;
mod emit;
mod forward;
mod mixed;
mod paired_reduce;
mod peak;
mod short_map;
mod verify;

use crate::mir::{Class, MFunc, Reg};
use std::collections::BTreeSet;

pub(crate) use emit::has_lanes_fixup;
pub(crate) use paired_reduce::{paired_ordered_squares, SquareSums};
pub(crate) use verify::simd_states;
pub(crate) use verify::stack_access_of;
pub use verify::{check_stack_free, regions_clean};

// TRLC-LINKS: REQ-TC-054
fn is_r(mf: &MFunc, r: Reg) -> bool {
    mf.class_of(r) == Some(Class::R)
}

// TRLC-LINKS: REQ-TC-054
fn slp_enabled() -> bool {
    std::env::var_os("SHARC_CC_NOSLP").is_none()
}

thread_local! {
    /// Paired loops (end labels) whose division fix-up tests stay in place ([`set_unhoisted`]).
    static UNHOISTED: std::cell::RefCell<BTreeSet<u32>> = const { std::cell::RefCell::new(BTreeSet::new()) };
}

// TRLC-LINKS: REQ-TC-054
/// Build mode of the paired loop ending at `end`: its division fix-up tests computed where
/// the division put them (`on`), not moved up to share instructions (emit::hoist_max), which
/// keeps two more values live through the division. The allocation driver sets it for a
/// loop whose allocation does not fit (crate::slptrial).
pub(crate) fn set_unhoisted(end: u32, on: bool) {
    UNHOISTED.with(|u| {
        let mut u = u.borrow_mut();
        if on {
            u.insert(end);
        } else {
            u.remove(&end);
        }
    });
}

// TRLC-LINKS: REQ-TC-054
/// The loops in the mode of [`set_unhoisted`], in order.
pub(crate) fn unhoisted_loops() -> Vec<u32> {
    UNHOISTED.with(|u| u.borrow().iter().copied().collect())
}

// TRLC-LINKS: REQ-TC-054
/// Every loop back to hoisted tests.
pub(crate) fn clear_unhoisted() {
    UNHOISTED.with(|u| u.borrow_mut().clear());
}

// TRLC-LINKS: REQ-TC-054
fn unhoisted(end: u32) -> bool {
    UNHOISTED.with(|u| u.borrow().contains(&end))
}

// TRLC-LINKS: REQ-TC-054
/// Lane pairing first: where a body computes two independent results (two outer
/// iterations jammed, two channels), running them in PEx and PEy keeps each pointer
/// stepping as before, needs no odd-count tail or fallback loop and stays bit-exact.
/// Pairing iterations of such a body as well (with -ffast-math, reassociated
/// reductions) doubles the accumulators and splits each stream into offset accesses
/// plus a pointer update (the user FIR kernel, sharc-bench fir_cab.c, ran 72 % slower
/// with -ffast-math than without that way).
fn try_vectorize_loop(mf: &mut MFunc, site: emit::LoopSite) -> Option<Option<u32>> {
    let span = crate::slp::LoopSpan {
        d: site.d,
        e: site.e,
        end: site.end,
    };
    if slp_enabled() && crate::slp::transform_loop(mf, span).is_some() {
        return Some(None);
    }
    emit::transform(mf, site).map(Some)
}

// TRLC-LINKS: REQ-TC-1601
/// The trip count of the loop whose `DO` is at `d` when its count is last set by an immediate
/// load (a performance hint, emit::const_trip).
pub(crate) fn passes(mf: &MFunc, d: usize) -> Option<u32> {
    match mf.insts[d] {
        crate::mir::MI::Do(cnt, _) => emit::const_trip(mf, d, cnt),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1601
/// The kernel planned for two iterations of the loop `span` of 40-bit values with its
/// iterations paired (`mixed`), when a form of that is planned to pay; `mf` is not changed.
pub(crate) fn planned_pairs(mf: &MFunc, span: crate::slp::LoopSpan) -> Option<i32> {
    let crate::mir::MI::Do(cnt, _) = mf.insts[span.d] else {
        return None;
    };
    let site = emit::LoopSite {
        d: span.d,
        e: span.e,
        cnt,
        end: span.end,
    };
    let mut m = mf.clone();
    emit::transform(&mut m, site)?;
    let paired = m.pair40.contains_key(&span.end);
    paired
        .then(|| crate::sched::planned_len(&m, span.end))
        .flatten()
}

// TRLC-LINKS: REQ-TC-054
/// Rewrites one loop by the first form that fits it. The inner value is the end label of a
/// further loop that must stay as it is.
fn vectorize_loop(mf: &mut MFunc, site: emit::LoopSite) -> Option<Option<u32>> {
    let emit::LoopSite { d, e, end, .. } = site;
    if slp_enabled() && crate::target::five_stage() {
        if let Some(trial) = crate::slp::pair_columns(mf, crate::slp::LoopSpan { d, e, end }) {
            *mf = trial;
            return Some(None);
        }
    }
    if let Some(second) = forward::fuse(mf, site) {
        return Some(Some(second));
    }
    if crate::extmem::leaves(mf, &mf.insts[d..=e]) {
        return None;
    }
    deinterleave::deinterleave(mf, site)
        .or_else(|| short_map::unroll(mf, site))
        .map(|()| None)
        .or_else(|| try_vectorize_loop(mf, site))
}

// TRLC-LINKS: REQ-TC-054
/// Vectorises the eligible loops for which `want(end label)` holds; returns their end labels.
/// The scheduler may then pipeline the SIMD loop (it keeps its tests outside the region).
pub fn vectorize(mf: &mut MFunc, want: &dyn Fn(u32) -> bool) -> Vec<u32> {
    let mut done: BTreeSet<u32> = mf.no_pipeline.clone();
    let mut changed = Vec::new();
    mf.far = crate::extmem::far_pointers(mf);
    while let Some((d, e, cnt, end)) = crate::sched::next_loop_pub(mf, &done) {
        done.insert(end);
        // Lanes and pairs would step a circular index by other amounts than its ring.
        let body = &mf.insts[d..=e];
        if !want(end) || mf.names_circ(body) {
            continue;
        }
        if let Some(kept) = vectorize_loop(mf, emit::LoopSite { d, e, cnt, end }) {
            changed.push(end);
            done.extend(kept);
        }
    }
    // Then lanes in straight-line code outside the SIMD loops (crate::slpblock).
    crate::slpblock::pair_runs(mf, want, &mut changed);
    changed
}
