// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The core's sweep over IIs (docs/design/ksyn.md 5.8): the IIs from the bound up, on up to
//! [`crate::search::Budget::jobs`] threads (REQ-TC-1061), read in order within the effort
//! budget (REQ-TC-1062).
//!
//! Why the kernel is the same at any thread count: the run of one II depends on the
//! description, the settings and the II alone (no state crosses IIs, and the effort is counted
//! per thread), and the result is read as the one-at-a-time search reads it: in II order from
//! the bound, the first II whose run settles the search wins. Threads take IIs in increasing
//! order and skip only IIs above one that settled, so every II below the winner is run to its
//! end. The budget is read the same way: an II's round counts only when the effort of the IIs
//! below it and of the II's own rounds before it leave room for it, which is what a
//! one-at-a-time search that stops when the budget is spent would have done.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicI32, Ordering};
use std::sync::Mutex;

use crate::core::{Capped, Hit, Ran, Watch};

/// Threads of a sweep at most, whatever the setting asks for.
const MAX_JOBS: u32 = 64;
/// The stack of each sweep thread (the main thread's default is 8 MiB; the engine's
/// recursions are sized for that).
const STACK: usize = 64 << 20;

/// The result of a sweep.
pub(crate) struct Swept {
    /// The schedule of the lowest II that has one, or the safety cap's stop.
    pub hit: Result<Option<Hit>, Capped>,
    /// The IIs read, in order: the II, its effort, the rounds it started.
    pub iis: Vec<(i32, u64, usize)>,
    /// The effort of the IIs read.
    pub spent: u64,
    /// The II at which the budget ran out, if it did.
    pub spent_at: Option<i32>,
    /// The effort of runs not read (IIs above the result, run on other threads).
    pub spare: u64,
}

impl Swept {
    // TRLC-LINKS: REQ-TC-1061, REQ-TC-1062, REQ-TC-1065
    /// One line for the engine's log: the effort per II read, the budget's stop, the spare.
    pub(crate) fn text(&self) -> String {
        let iis: Vec<String> = self
            .iis
            .iter()
            .map(|(ii, e, n)| format!("{ii}:{e}/{n}"))
            .collect();
        let out = self
            .spent_at
            .map_or(String::new(), |ii| format!("; budget spent at II {ii}"));
        format!(
            "effort {} [{}]{out}; spare {}",
            self.spent,
            iis.join(" "),
            self.spare
        )
    }
}

// TRLC-LINKS: REQ-TC-1061, REQ-TC-1062
/// Whether the run of an II settles every II above it: a schedule, the safety cap's stop, or
/// a stop by its watch (its budget ran out, so the budget runs out at it or below).
fn settles(r: &Ran) -> bool {
    r.cut || !matches!(r.hit, Ok(None))
}

/// The run of one II under its watch.
pub(crate) type RunAt<'r> = dyn Fn(i32, &Watch) -> Ran + Sync + 'r;

// TRLC-LINKS: REQ-TC-1061, REQ-TC-1062, REQ-TC-1066
/// Sweep the IIs `lb..=hi` with `run` on up to `jobs` threads within `budget` (none:
/// unlimited) and read the result in II order.
pub(crate) fn sweep(
    (lb, hi): (i32, i32),
    (jobs, budget): (u32, Option<u64>),
    run: &RunAt,
) -> Swept {
    let cap = budget.unwrap_or(u64::MAX);
    let next = AtomicI32::new(lb);
    let low = AtomicI32::new(i32::MAX);
    let runs: Mutex<BTreeMap<i32, Ran>> = Mutex::new(BTreeMap::new());
    let work = || loop {
        let ii = next.fetch_add(1, Ordering::SeqCst);
        if ii > hi || ii > low.load(Ordering::SeqCst) {
            break;
        }
        let settled = || low.load(Ordering::SeqCst) < ii;
        let r = run(
            ii,
            &Watch {
                cap,
                settled: &settled,
            },
        );
        if settles(&r) {
            low.fetch_min(ii, Ordering::SeqCst);
        }
        runs.lock().unwrap_or_else(|e| e.into_inner()).insert(ii, r);
    };
    let span = u32::try_from(hi - lb + 1).unwrap_or(1).max(1);
    let threads = jobs.clamp(1, MAX_JOBS).min(span);
    if threads == 1 {
        work();
    } else {
        std::thread::scope(|sc| {
            for _ in 0..threads {
                let spawned = std::thread::Builder::new()
                    .stack_size(STACK)
                    .spawn_scoped(sc, work);
                // no thread: this one does the work (the result is the same)
                if spawned.is_err() {
                    work();
                }
            }
        });
    }
    read(
        runs.into_inner().unwrap_or_else(|e| e.into_inner()),
        (lb, hi),
        budget,
    )
}

// TRLC-LINKS: REQ-TC-1061, REQ-TC-1062
/// The result of the runs `runs` read as a one-at-a-time search reads them: in II order from
/// `lb`, a round of an II counting only while the budget leaves room for it.
fn read(mut runs: BTreeMap<i32, Ran>, (lb, hi): (i32, i32), budget: Option<u64>) -> Swept {
    let mut out = Swept {
        hit: Ok(None),
        iis: Vec::new(),
        spent: 0,
        spent_at: None,
        spare: 0,
    };
    for ii in lb..=hi {
        let Some(r) = runs.remove(&ii) else {
            break;
        };
        let room = budget.map_or(u64::MAX, |b| b.saturating_sub(out.spent));
        let counted = r.starts.iter().take_while(|&&s| s < room).count();
        out.iis.push((ii, r.spent, r.starts.len()));
        if counted < r.starts.len() || r.cut {
            out.spent_at = Some(ii);
            out.spent += r.starts.get(counted).copied().unwrap_or(r.spent);
            break;
        }
        out.spent += r.spent;
        if !matches!(r.hit, Ok(None)) {
            out.hit = r.hit;
            break;
        }
    }
    out.spare = runs.values().map(|r| r.spent).sum();
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sched::Schedule;

    // TRLC-LINKS: REQ-TC-1061, REQ-TC-1062
    /// A run that spends `steps[k]` in round `k` and ends after them: with a hit, a stop, or
    /// cut by its watch (`cap`) or a lower II (`settled`).
    fn fake(ii: i32, steps: &[u64], hit: bool, w: &Watch) -> Ran {
        let mut ran = Ran {
            hit: Ok(None),
            starts: Vec::new(),
            spent: 0,
            cut: false,
            judged: 0,
        };
        for &n in steps {
            if ran.spent >= w.cap || (w.settled)() {
                ran.cut = true;
                return ran;
            }
            ran.starts.push(ran.spent);
            ran.spent += n;
        }
        if hit {
            let sched = Schedule {
                ii,
                rotation: 0,
                parts: Vec::new(),
                vis: Vec::new(),
                region_bus: Vec::new(),
                robust: false,
                wide: false,
                chains: false,
                hot: Vec::new(),
                levels: false,
                swing: false,
            };
            ran.hit = Ok(Some(Hit {
                sched,
                params: Default::default(),
                spills: Vec::new(),
            }));
        }
        ran
    }

    // TRLC-LINKS: REQ-TC-1062
    /// What a one-at-a-time search that checks the budget before each round finds: the II of
    /// its hit, or none (budget spent or no hit), with the effort it counted.
    fn sequential(table: &[(Vec<u64>, bool)], budget: Option<u64>) -> (Option<i32>, u64) {
        let mut spent = 0u64;
        for (i, (steps, hit)) in table.iter().enumerate() {
            for &n in steps {
                if budget.is_some_and(|b| spent >= b) {
                    return (None, spent);
                }
                spent += n;
            }
            if *hit {
                return (Some(i as i32 + 10), spent);
            }
        }
        (None, spent)
    }

    // TRLC-LINKS: REQ-TC-1061, REQ-TC-1062
    /// At any thread count and any budget, the sweep reads what the one-at-a-time search
    /// finds.
    #[test]
    fn sweep_reads_what_one_at_a_time_finds() {
        let table: Vec<(Vec<u64>, bool)> = vec![
            (vec![5, 7], false),
            (vec![30], false),
            (vec![1, 1, 1, 1], false),
            (vec![9, 2], true),
            (vec![3], true),
            (vec![100], false),
        ];
        let hi = 10 + table.len() as i32 - 1;
        let run = |ii: i32, w: &Watch| {
            let (steps, hit) = &table[(ii - 10) as usize];
            fake(ii, steps, *hit, w)
        };
        for budget in (0..60).map(Some).chain([None]) {
            let want = sequential(&table, budget);
            for jobs in [1, 2, 3, 8] {
                let got = sweep((10, hi), (jobs, budget), &run);
                let ii = got
                    .hit
                    .as_ref()
                    .ok()
                    .and_then(|h| h.as_ref().map(|h| h.sched.ii));
                assert_eq!(ii, want.0, "budget {budget:?} jobs {jobs}");
                if want.0.is_some() {
                    assert_eq!(got.spent, want.1, "budget {budget:?} jobs {jobs}");
                }
            }
        }
    }
}
