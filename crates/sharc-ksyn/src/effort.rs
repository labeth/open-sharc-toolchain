// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The search's effort (docs/design/ksyn.md 5.8, REQ-TC-1062): a count of the engine's
//! innermost steps (placements, evictions priced, pair relaxations, consistency checks), kept
//! per thread. It depends on the description, the CPU and the settings alone, never on the
//! machine's speed or load or on how many threads search, so a budget counted in it gives the
//! same kernel on every machine.

use std::cell::Cell;

thread_local! {
    /// The effort this thread has spent.
    static SPENT: Cell<u64> = const { Cell::new(0) };
}

// TRLC-LINKS: REQ-TC-1062
/// Count `n` steps on this thread.
#[inline]
pub(crate) fn tick(n: u64) {
    SPENT.with(|s| s.set(s.get().wrapping_add(n)));
}

// TRLC-LINKS: REQ-TC-1062
/// The effort this thread has spent so far (differences of two readings measure a run).
pub fn now() -> u64 {
    SPENT.with(Cell::get)
}

// TRLC-LINKS: REQ-TC-1062, REQ-TC-1300
/// Run `f` without counting its effort (a cross-check of a kept answer against the check
/// itself, in test builds: the run's count stays what it is without the cross-check).
#[cfg(any(test, debug_assertions))]
pub(crate) fn untracked<T>(f: impl FnOnce() -> T) -> T {
    let before = now();
    let out = f();
    SPENT.with(|s| s.set(before));
    out
}
