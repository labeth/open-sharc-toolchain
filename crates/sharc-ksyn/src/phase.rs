// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Design: docs/design/ksyn.md 5.11 (the per-phase summary, REQ-TC-1270).
//!
//! Where a search's time and effort go, per II and per phase: with `KSYN_PHASES=1` each sweep
//! prints, to standard error, one line per II it read (and one for the spare runs above the
//! winner) with the calls, the wall time and the effort ([`crate::effort`]) of each phase,
//! then a total. Off by default; on or off, no result changes: the counters are per thread,
//! only read for the summary, and the summary is written to standard error alone. The calls
//! and the effort are the same on every machine; the times are the machine's.
//!
//! The phases nest (a colouring inside a placement's candidate, say), so each phase's time is
//! inclusive of the phases it calls, and the phases do not add up to the run.

use crate::wall::Instant;
use std::cell::RefCell;
use std::sync::OnceLock;

/// The phases counted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Phase {
    /// One repair round of an II (the whole round).
    Round,
    /// The swing placement of a round (its portfolio of candidates).
    Place,
    /// The placement's patch of the times carried from the round before.
    Carry,
    /// The placement's cone-wave candidates (their waves).
    Wave,
    /// The placement's pair-unit candidates (their pair placements).
    PairPlace,
    /// The placement's eviction fallbacks.
    Evict,
    /// The placement's repair of its best candidates before the colouring.
    PlaceRepair,
    /// The pair matching inside the placement.
    PairMatch,
    /// The swing evaluator (pre-colour register and addressing estimates).
    Eval,
    /// The addressing repair before the colouring.
    AddrFix,
    /// The register colouring (greedy and exact).
    Color,
    /// The SAT solves of the colouring (their conflicts are counted apart).
    Sat,
    /// The judges of a schedule: emission, the evaluator's timing, validation.
    Judge,
    /// The repair that chooses the next round's rewrites after a miss.
    Repair,
}

/// The phases in the order they are printed, with their names in the summary.
const ALL: [(Phase, &str); 14] = [
    (Phase::Round, "round"),
    (Phase::Place, "place"),
    (Phase::Carry, "carry"),
    (Phase::Wave, "wave"),
    (Phase::PairPlace, "pair_place"),
    (Phase::Evict, "evict"),
    (Phase::PlaceRepair, "place_repair"),
    (Phase::PairMatch, "pair_match"),
    (Phase::Eval, "eval"),
    (Phase::AddrFix, "addr_fix"),
    (Phase::Color, "color"),
    (Phase::Sat, "sat"),
    (Phase::Judge, "judge"),
    (Phase::Repair, "repair"),
];

/// What one phase did: calls, wall time in nanoseconds, effort.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Tally {
    calls: u64,
    nanos: u64,
    effort: u64,
}

/// The tallies of every phase, and the SAT conflicts of the colourings.
#[derive(Clone, Debug, Default)]
pub(crate) struct Phases {
    tally: [Tally; ALL.len()],
    conflicts: u64,
}

impl Phases {
    // TRLC-LINKS: REQ-TC-1270
    /// Adds `other`'s counts to these.
    pub(crate) fn add(&mut self, other: &Phases) {
        for (a, b) in self.tally.iter_mut().zip(&other.tally) {
            a.calls += b.calls;
            a.nanos += b.nanos;
            a.effort += b.effort;
        }
        self.conflicts += other.conflicts;
    }

    // TRLC-LINKS: REQ-TC-1270
    /// One line: each phase that ran, as `name calls/seconds/effort`, then the conflicts.
    pub(crate) fn text(&self) -> String {
        let mut out: Vec<String> = ALL
            .iter()
            .zip(&self.tally)
            .filter(|(_, t)| t.calls > 0)
            .map(|((_, name), t)| {
                format!(
                    "{name} {}/{:.1}s/{:.2e}",
                    t.calls,
                    t.nanos as f64 / 1e9,
                    t.effort as f64
                )
            })
            .collect();
        if self.conflicts > 0 {
            out.push(format!("conflicts {}", self.conflicts));
        }
        out.join(" ")
    }
}

thread_local! {
    /// This thread's counts since it last took them.
    static HERE: RefCell<Phases> = RefCell::new(Phases::default());
}

// TRLC-LINKS: REQ-TC-1270
/// Whether the summary is on (`KSYN_PHASES` set to anything but `0`; read once).
pub(crate) fn on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("KSYN_PHASES").is_ok_and(|v| v != "0"))
}

// TRLC-LINKS: REQ-TC-1270
/// `f`, counted as a call of phase `p` on this thread when the summary is on.
#[inline]
pub(crate) fn time<R>(p: Phase, f: impl FnOnce() -> R) -> R {
    if !on() {
        return f();
    }
    let (t0, e0) = (Instant::now(), crate::effort::now());
    let r = f();
    let nanos = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
    let effort = crate::effort::now().wrapping_sub(e0);
    HERE.with(|h| {
        let t = &mut h.borrow_mut().tally[p as usize];
        t.calls += 1;
        t.nanos += nanos;
        t.effort += effort;
    });
    r
}

// TRLC-LINKS: REQ-TC-1270
/// Counts `n` SAT conflicts of a colouring on this thread when the summary is on.
pub(crate) fn conflicts(n: u64) {
    if on() {
        HERE.with(|h| h.borrow_mut().conflicts += n);
    }
}

// TRLC-LINKS: REQ-TC-1270
/// This thread's counts since it last took them, cleared (empty when the summary is off).
pub(crate) fn take() -> Phases {
    if !on() {
        return Phases::default();
    }
    HERE.with(|h| std::mem::take(&mut *h.borrow_mut()))
}

// TRLC-LINKS: REQ-TC-1270
/// Adds `p` to this thread's counts (the work another thread did for this one).
pub(crate) fn merge(p: &Phases) {
    if on() {
        HERE.with(|h| h.borrow_mut().add(p));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-1270
    /// The text names each phase that ran with its calls and effort, and adding counts adds
    /// them.
    #[test]
    fn phases_add_and_print() {
        let mut a = Phases::default();
        a.tally[Phase::Color as usize] = Tally {
            calls: 2,
            nanos: 1_500_000_000,
            effort: 300,
        };
        a.conflicts = 7;
        let mut b = Phases::default();
        b.add(&a);
        b.add(&a);
        assert_eq!(b.text(), "color 4/3.0s/6.00e2 conflicts 14");
        assert_eq!(Phases::default().text(), "");
        // the tallies are indexed by the phase: the printed order is the declared one
        assert!(ALL.iter().enumerate().all(|(i, (p, _))| *p as usize == i));
    }
}
