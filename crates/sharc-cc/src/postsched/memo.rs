// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! The straight-line runs scheduled before, by everything their schedule depends on.
//!
//! A function is finished many times over while the trials of crate::slptrial and the
//! estimates of crate::weighted_size compare forms of it, and two forms differ in a few
//! places: most runs come back unchanged. The scheduler sees the function only through
//! [`surroundings`], which hold no instructions, so an equal [`Asked`] has an equal answer.

use super::rename::Live;
use crate::kept::Kept;
use crate::mir::{MFunc, Reg, MI};
use crate::peep::Objs;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

/// The instructions the kept runs may hold in all.
const MOST: usize = 400_000;

/// What the schedule of a run depends on.
#[derive(PartialEq, Eq, Hash)]
pub(super) struct Asked {
    /// The number of the function's [`surroundings`] ([`number_of`]).
    pub around: usize,
    pub run: Vec<MI>,
    /// Pointer objects and exclusive home words, all of them: an index window stands for a
    /// base that the run does not name.
    pub objs: Objs,
    pub excl: BTreeMap<(Reg, i32), bool>,
    pub private: bool,
    pub simd: bool,
    pub short: bool,
    pub reps: usize,
    pub live_out: Live,
    pub allowed_r: u16,
}

/// The runs scheduled in one compile of a function.
#[derive(Default)]
struct Runs {
    around: Vec<String>,
    kept: Kept<Asked, Vec<MI>>,
    size: usize,
}

thread_local! {
    static RUNS: RefCell<Option<Runs>> = const { RefCell::new(None) };
    /// Runs scheduled afresh ([`super::runs_scheduled`]).
    pub(crate) static FRESH: Cell<u64> = const { Cell::new(0) };
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-1630
/// Runs `f`, one compile of a function, with its scheduled runs remembered.
pub(crate) fn scope<T>(f: impl FnOnce() -> T) -> T {
    struct Close(bool);
    impl Drop for Close {
        // TRLC-LINKS: REQ-TC-500, REQ-TC-1630
        fn drop(&mut self) {
            if self.0 {
                RUNS.with(|r| *r.borrow_mut() = None);
            }
        }
    }
    let opens = RUNS.with(|r| r.borrow().is_none());
    let _close = Close(opens);
    if opens {
        RUNS.with(|r| *r.borrow_mut() = Some(Runs::default()));
    }
    f()
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-1630
/// `mf` as the run scheduler sees it: without its instructions.
pub(super) fn surroundings(mf: &mut MFunc) -> MFunc {
    let insts = std::mem::take(&mut mf.insts);
    let mut around = mf.clone();
    around.next_label = 0;
    mf.insts = insts;
    around
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-1630
/// The number of `around` among the surroundings seen, with the settings of the thread
/// that crate::bundle and crate::sched read.
pub(super) fn number_of(around: &MFunc) -> usize {
    let prefs = crate::bundle::PAIR_PREFS.with(|c| c.get());
    let px = crate::sched::PX_IN_ORDER.with(|c| c.get());
    let text = format!("{around:?}{prefs}{px}");
    RUNS.with(|r| {
        let mut r = r.borrow_mut();
        let Some(runs) = r.as_mut() else { return 0 };
        let known = runs.around.iter().position(|a| *a == text);
        known.unwrap_or_else(|| {
            runs.around.push(text);
            runs.around.len() - 1
        })
    })
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-1630
/// The answer to `asked`, from an earlier equal one or from `schedule`.
pub(super) fn remembered(asked: Asked, schedule: impl FnOnce(&Asked) -> Vec<MI>) -> Vec<MI> {
    let open = RUNS.with(|r| r.borrow().is_some()) && !crate::seed::active();
    let known = || RUNS.with(|r| r.borrow().as_ref()?.kept.get(&asked).cloned());
    if let Some(run) = open.then(known).flatten() {
        return run;
    }
    FRESH.with(|n| n.set(n.get() + 1));
    let new = schedule(&asked);
    RUNS.with(|r| {
        if let Some(runs) = r.borrow_mut().as_mut().filter(|r| open && r.size < MOST) {
            runs.size += asked.run.len() + new.len();
            runs.kept.insert(asked, new.clone());
        }
    });
    new
}
