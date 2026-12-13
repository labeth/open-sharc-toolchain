// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Final-allocation probes of the SIMD trials (super::with_final_probe) stopped once over
//! their spill budget, with the same trials kept and the same state left as finishing them.
//!
//! A trial whose probe adds more spills than the function without SIMD forms is not kept,
//! however the allocation ends; probes that never converge ran all their spill rounds
//! (modal_bar, modularInterpInstrMIDI: most of the compile time at SHARC+). Finishing a probe
//! matters only through what it leaves behind:
//! - With multiplier/ALU pairs on, a finished allocation bans the pairs it split for the
//!   allocations after it (crate::mfpair::feedback): such probes are not stopped.
//! - The scope's memo (super::allocation) keeps a finished probe's result under a key that
//!   does not hold the pair settings ([`Setting`]), and a later probe with the same key reads
//!   it; a failed one is not kept, and the later probe allocates again. A stopped probe is
//!   kept as [`Probe::Stopped`]: a later probe with the same settings and at most that budget
//!   is not kept either way (a kept result is over the budget, and an allocation again would
//!   fail again); any other one first finishes the stopped probe under its settings (which
//!   leaves nothing behind with pairs off) and then reads it as the memo would have, or
//!   allocates again as the memo would have when it fails.

use crate::{bundle, mfpair, regalloc};

/// The settings of a probe allocation outside its memo key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Setting {
    pairing: bool,
    pair_prefs: bool,
}

// TRLC-LINKS: REQ-TC-557
/// The current [`Setting`].
pub(super) fn setting() -> Setting {
    Setting {
        pairing: mfpair::pairing_on(),
        pair_prefs: bundle::pair_prefs_on(),
    }
}

// TRLC-LINKS: REQ-TC-557
/// Runs `f` under the settings `s` (the pair bans stay as they are).
fn under<T>(s: Setting, f: impl FnOnce() -> T) -> T {
    mfpair::with_on(s.pairing, || bundle::with_pair_prefs(s.pair_prefs, f))
}

/// A probe's outcome: the spill slots it adds (`usize::MAX`: it failed) and whether its SIMD
/// regions are clean, or stopped over the budget under a setting.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Probe {
    Done((usize, bool)),
    Stopped(usize, Setting),
}

impl Probe {
    // TRLC-LINKS: REQ-TC-557
    /// What the trials read: a stopped probe as a failed one (neither fits the budget).
    pub(super) fn result(self) -> (usize, bool) {
        match self {
            Probe::Done(r) => r,
            Probe::Stopped(..) => (usize::MAX, false),
        }
    }
}

// TRLC-LINKS: REQ-TC-385, REQ-TC-557
/// The final-allocation probe of `mf` (crate::pipe_alloc), stopped over the current spill
/// budget while pairs are off.
pub(super) fn final_alloc(mf: &crate::mir::MFunc) -> Probe {
    let s = setting();
    let budget = regalloc::spill_budget().filter(|_| !s.pairing);
    let got = regalloc::with_spill_budget(budget, || crate::pipe_alloc(mf, &|_| false));
    match (got, budget) {
        (Ok((p, _, spills, _)), _) => Probe::Done((spills, crate::simd::regions_clean(&p))),
        (Err(e), Some(b)) if e.0 == regalloc::OVER_BUDGET => Probe::Stopped(b, s),
        (Err(_), _) => Probe::Done((usize::MAX, false)),
    }
}

// TRLC-LINKS: REQ-TC-557
/// The probe of `mf` whose memo entry is the stopped probe `(b, s)` (module comment):
/// `None` when the memo would have held nothing (allocate again).
pub(super) fn resume(mf: &crate::mir::MFunc, (b, s): (usize, Setting)) -> Option<Probe> {
    let same = s == setting() && regalloc::spill_budget().is_some_and(|q| q <= b);
    if same {
        return Some(Probe::Stopped(b, s));
    }
    let done = under(s, || regalloc::with_spill_budget(None, || final_alloc(mf)));
    match done {
        Probe::Done(r) if r.0 != usize::MAX => Some(done),
        _ => None,
    }
}
