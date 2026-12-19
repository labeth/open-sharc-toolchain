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
    /// Where the time and effort of each II read went, and of the runs not read
    /// (`KSYN_PHASES`, [`crate::phase`]; empty when off).
    pub phases: Vec<(i32, crate::phase::Phases)>,
    pub spare_phases: crate::phase::Phases,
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

    // TRLC-LINKS: REQ-TC-1270
    /// With `KSYN_PHASES`, the per-phase summary of the sweep `what` of search `who` on
    /// standard error: a line per II read, one for the spare runs, and the total.
    pub(crate) fn print_phases(&self, (who, what): (&str, &str)) {
        if !crate::phase::on() {
            return;
        }
        let mut all = crate::phase::Phases::default();
        for ((ii, e, n), (_, p)) in self.iis.iter().zip(&self.phases) {
            eprintln!(
                "phases {who} {what} ii {ii}: effort {:.3e} rounds {n} | {}",
                *e as f64,
                p.text()
            );
            all.add(p);
        }
        eprintln!(
            "phases {who} {what} spare: effort {:.3e} | {}",
            self.spare as f64,
            self.spare_phases.text()
        );
        all.add(&self.spare_phases);
        eprintln!(
            "phases {who} {what} total: effort {:.3e} | {}",
            (self.spent + self.spare) as f64,
            all.text()
        );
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
    let shared = Shared {
        hi,
        cap: budget.unwrap_or(u64::MAX),
        next: AtomicI32::new(lb),
        low: AtomicI32::new(i32::MAX),
        runs: Mutex::new(BTreeMap::new()),
    };
    let work = || shared.work(run);
    let span = u32::try_from(hi - lb + 1).unwrap_or(1).max(1);
    let threads = jobs.clamp(1, MAX_JOBS).min(span);
    if threads == 1 {
        work();
    } else {
        std::thread::scope(|sc| {
            let failed = (0..threads)
                .filter(|_| {
                    std::thread::Builder::new()
                        .stack_size(STACK)
                        .spawn_scoped(sc, work)
                        .is_err()
                })
                .count();
            // no thread: this one does the work (the result is the same)
            (0..failed).for_each(|_| work());
        });
    }
    let runs = shared.runs.into_inner().unwrap_or_else(|e| e.into_inner());
    read(runs, (lb, hi), budget)
}

/// What a sweep's threads share.
struct Shared {
    /// The last II.
    hi: i32,
    /// The effort a run may spend.
    cap: u64,
    /// The next II to run.
    next: AtomicI32,
    /// The lowest II whose run settled.
    low: AtomicI32,
    /// The runs by II.
    runs: Mutex<BTreeMap<i32, Ran>>,
}

impl Shared {
    // TRLC-LINKS: REQ-TC-1061
    /// The next II to run: none past the last or above an II that settled.
    fn claim(&self) -> Option<i32> {
        let ii = self.next.fetch_add(1, Ordering::SeqCst);
        (ii <= self.hi && ii <= self.low.load(Ordering::SeqCst)).then_some(ii)
    }

    // TRLC-LINKS: REQ-TC-1061, REQ-TC-1062
    /// Run IIs in increasing order until none is left; a run stops before a round once an II
    /// below it settled.
    fn work(&self, run: &RunAt) {
        while let Some(ii) = self.claim() {
            let settled = || self.low.load(Ordering::SeqCst) < ii;
            let watch = Watch {
                cap: self.cap,
                settled: &settled,
            };
            let r = run(ii, &watch);
            if settles(&r) {
                self.low.fetch_min(ii, Ordering::SeqCst);
            }
            self.runs
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert(ii, r);
        }
    }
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
        phases: Vec::new(),
        spare_phases: Default::default(),
    };
    for ii in lb..=hi {
        let Some(r) = runs.remove(&ii) else {
            break;
        };
        let room = budget.map_or(u64::MAX, |b| b.saturating_sub(out.spent));
        let counted = r.starts.iter().take_while(|&&s| s < room).count();
        out.iis.push((ii, r.spent, r.starts.len()));
        out.phases.push((ii, r.phases.clone()));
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
    runs.values().for_each(|r| out.spare_phases.add(&r.phases));
    out
}

// TRLC-LINKS: REQ-TC-1062, REQ-TC-1112
/// `f` of each of `items`, in order, on up to `width` threads (this one among them). The
/// effort the other threads spend is counted on this one, so the caller's effort, and so where
/// its budget stops it, is that of taking the items one at a time here.
pub(crate) fn spread<T: Send, R: Send>(
    items: Vec<T>,
    width: usize,
    f: &(dyn Fn(T) -> R + Sync),
) -> Vec<R> {
    let n = items.len();
    let width = width.clamp(1, MAX_JOBS as usize).min(n);
    if width <= 1 {
        return items.into_iter().map(f).collect();
    }
    let queue: Mutex<std::vec::IntoIter<(usize, T)>> = Mutex::new(
        items
            .into_iter()
            .enumerate()
            .collect::<Vec<_>>()
            .into_iter(),
    );
    let done: Mutex<Vec<Option<R>>> = Mutex::new((0..n).map(|_| None).collect());
    let away = std::sync::atomic::AtomicU64::new(0);
    let phases = Mutex::new(crate::phase::Phases::default());
    let work = || loop {
        let next = queue.lock().unwrap_or_else(|e| e.into_inner()).next();
        let Some((i, t)) = next else {
            break;
        };
        let r = f(t);
        done.lock().unwrap_or_else(|e| e.into_inner())[i] = Some(r);
    };
    let elsewhere = || {
        let begin = crate::effort::now();
        work();
        away.fetch_add(crate::effort::now().wrapping_sub(begin), Ordering::SeqCst);
        let mine = crate::phase::take();
        phases.lock().unwrap_or_else(|e| e.into_inner()).add(&mine);
    };
    std::thread::scope(|sc| {
        for _ in 1..width {
            // a thread that does not start leaves its items to the others
            let _ = std::thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(sc, elsewhere);
        }
        work();
    });
    crate::effort::tick(away.into_inner());
    crate::phase::merge(&phases.into_inner().unwrap_or_else(|e| e.into_inner()));
    let done = done.into_inner().unwrap_or_else(|e| e.into_inner());
    done.into_iter().flatten().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sched::Schedule;

    // TRLC-LINKS: REQ-TC-1061, REQ-TC-1062
    /// A run that spends `steps[k]` in round `k` and ends after them: with a hit, a stop, or
    /// cut by its watch (`cap`) or a lower II (`settled`).
    fn fake(ii: i32, (steps, hit): (&[u64], bool), w: &Watch) -> Ran {
        let mut ran = Ran {
            hit: Ok(None),
            starts: Vec::new(),
            spent: 0,
            cut: false,
            judged: 0,
            phases: Default::default(),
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
            let Some(after) = rounds_within(steps, spent, budget) else {
                return (None, spent);
            };
            spent = after;
            if *hit {
                return (Some(i as i32 + 10), spent);
            }
        }
        (None, spent)
    }

    // TRLC-LINKS: REQ-TC-1062
    /// The effort after the rounds `steps` from `spent`, none when the budget is spent before
    /// one of them starts.
    fn rounds_within(steps: &[u64], spent: u64, budget: Option<u64>) -> Option<u64> {
        steps
            .iter()
            .try_fold(spent, |s, &n| budget.is_none_or(|b| s < b).then_some(s + n))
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
            fake(ii, (steps, *hit), w)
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
                let same = want.0.is_none() || got.spent == want.1;
                assert!(same, "budget {budget:?} jobs {jobs}: {}", got.spent);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-1062, REQ-TC-1112
    /// The spread results are in the items' order at any width, and the effort spent on the
    /// other threads is counted on the caller's.
    #[test]
    fn spread_keeps_order_and_effort() {
        let f = |n: u64| {
            crate::effort::tick(n);
            n * 2
        };
        let items: Vec<u64> = (1..=40).collect();
        for width in [1, 2, 4, 64] {
            let begin = crate::effort::now();
            let out = spread(items.clone(), width, &f);
            assert_eq!(out, items.iter().map(|n| n * 2).collect::<Vec<_>>());
            assert_eq!(crate::effort::now() - begin, items.iter().sum::<u64>());
        }
        assert!(spread(Vec::<u64>::new(), 4, &f).is_empty());
    }
}
