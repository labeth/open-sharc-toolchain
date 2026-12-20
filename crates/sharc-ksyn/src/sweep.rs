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
    let lane = Lane {
        iis: (lb, hi),
        budget,
        entry: Entry::Run(run),
        reach: None,
        above: None,
    };
    match race(vec![lane], jobs).pop() {
        Some(Raced::Read(s)) => s,
        // one lane is never beaten (nothing caps it) nor known
        _ => read(BTreeMap::new(), (lb, hi), budget),
    }
}

/// What a lane of a race runs: its IIs, or nothing when its search's result is known.
pub(crate) enum Entry<'r> {
    /// The run of one II.
    Run(&'r RunAt<'r>),
    /// The II of the search's result, known before the race (a record of the cache).
    Known(i32),
}

/// One search's sweep in a race (REQ-TC-1271): its IIs, its effort budget, its runs, how far
/// below its sweep's II the search's result may go, and below which II its sweep is known to
/// settle nothing.
pub(crate) struct Lane<'r> {
    pub iis: (i32, i32),
    pub budget: Option<u64>,
    pub entry: Entry<'r>,
    /// How far below the II its sweep settles at the search's result may go (the steps after
    /// the sweep); `None`: any distance (the lane is never capped).
    pub reach: Option<i32>,
    /// The sweep is known to settle nothing below this II (a record of an earlier race).
    pub above: Option<i32>,
}

/// What a race gives for a lane.
pub(crate) enum Raced {
    /// The lane's sweep, read as [`sweep`] reads it: the same as a sweep of the lane alone.
    Read(Swept),
    /// The lane's search cannot give a result that beats the race's best: its sweep settled
    /// nothing below the cap the others' results put on it (the IIs it read are those below
    /// it). Its sweep settles nothing below [`Raced::Beaten`]'s II.
    Beaten(Swept, i32),
    /// The lane's result was known ([`Entry::Known`]).
    Known,
}

// TRLC-LINKS: REQ-TC-1271
/// The cap a lane `i` (`reach` below its sweep's II) gets from a search `k`'s result at II
/// `w`: the IIs of its sweep that could still give a result that beats `w`, the earlier lane
/// winning a tie (the result of the lane alone is the lower II, then the earlier lane's).
pub(crate) fn cap_from((i, reach): (usize, i32), (k, w): (usize, i32)) -> i32 {
    w.saturating_add(i32::from(i < k)).saturating_add(reach)
}

// TRLC-LINKS: REQ-TC-1271
/// The sweeps of `lanes` (searches of a loop's forms, the earlier preferred on a tie) on one
/// pool of up to `jobs` threads. Threads take the IIs of all lanes in increasing order (the
/// earlier lane first on the same II); once a lane's sweep is read to a schedule at II `w`
/// (or its result is known, [`Entry::Known`]), every other lane with a reach is capped at
/// [`cap_from`]: its IIs from there are not started and its runs there stop before their next
/// round. A lane read to a result below its cap gives what its sweep alone gives; a lane that
/// settled nothing below its cap is [`Raced::Beaten`]: its search's result, whatever it is,
/// loses to the lane that capped it.
pub(crate) fn race(lanes: Vec<Lane>, jobs: u32) -> Vec<Raced> {
    let pool = pool_of(&lanes);
    for (k, l) in lanes.iter().enumerate() {
        if let Entry::Known(w) = l.entry {
            pool.publish(k, w);
        }
    }
    run_pool(&pool, threads_for(&lanes, jobs));
    let caps: Vec<i32> = pool
        .lane
        .iter()
        .map(|s| s.cap.load(Ordering::SeqCst))
        .collect();
    let book = pool.book.into_inner().unwrap_or_else(|e| e.into_inner());
    lanes
        .iter()
        .zip(book.runs)
        .zip(caps)
        .map(|((l, runs), cap)| outcome(l, runs, cap))
        .collect()
}

// TRLC-LINKS: REQ-TC-1271
/// The race's pool over `lanes`: nothing run, no cap.
fn pool_of<'p, 'r>(lanes: &'p [Lane<'r>]) -> Pool<'p, 'r> {
    Pool {
        lane: lanes
            .iter()
            .map(|_| LaneState {
                low: AtomicI32::new(i32::MAX),
                cap: AtomicI32::new(i32::MAX),
            })
            .collect(),
        book: Mutex::new(Book {
            next: lanes.iter().map(|l| l.iis.0).collect(),
            runs: lanes.iter().map(|_| BTreeMap::new()).collect(),
            read_to: lanes.iter().map(|_| false).collect(),
        }),
        lanes,
        stop: crate::idle::stop_flag(),
    }
}

// TRLC-LINKS: REQ-TC-1061, REQ-TC-1271
/// The threads a race of `lanes` takes with `jobs`: no more than it has IIs to run.
fn threads_for(lanes: &[Lane], jobs: u32) -> u32 {
    let span: i64 = lanes
        .iter()
        .filter(|l| matches!(l.entry, Entry::Run(_)))
        .map(|l| i64::from(l.iis.1) - i64::from(l.iis.0) + 1)
        .filter(|&n| n > 0)
        .sum();
    let span = u32::try_from(span).unwrap_or(u32::MAX).max(1);
    jobs.clamp(1, MAX_JOBS).min(span)
}

// TRLC-LINKS: REQ-TC-1061, REQ-TC-1271
/// `pool`'s work on `threads` threads (on this one when none can be started).
fn run_pool(pool: &Pool, threads: u32) {
    let work = || match &pool.stop {
        None => {
            pool.work();
            crate::idle::foreground_ends();
        }
        Some(stop) => pool.work_behind(threads, stop),
    };
    if pool.stop.is_none() {
        crate::idle::foreground_begins(threads);
    }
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
}

// TRLC-LINKS: REQ-TC-1271
/// Lane `l`'s outcome from its runs `runs` and its cap `cap` at the race's end.
fn outcome(l: &Lane, runs: BTreeMap<i32, Ran>, cap: i32) -> Raced {
    if matches!(l.entry, Entry::Known(_)) {
        return Raced::Known;
    }
    let (lb, hi) = l.iis;
    if cap > hi {
        return Raced::Read(read(runs, (lb, hi), l.budget));
    }
    let s = read(runs, (lb, cap.saturating_sub(1)), l.budget);
    // an earlier race's record: nothing below its II, so nothing below the cap (the runs
    // below it may have been stopped once that was known)
    if l.above.is_some_and(|a| cap <= a) {
        return Raced::Beaten(s, cap);
    }
    match matches!(s.hit, Ok(None)) && s.spent_at.is_none() {
        true => Raced::Beaten(s, cap),
        false => Raced::Read(s),
    }
}

/// What a race's threads share.
struct Pool<'l, 'r> {
    lanes: &'l [Lane<'r>],
    /// Per lane, read without the book's lock (the watches of its runs).
    lane: Vec<LaneState>,
    book: Mutex<Book>,
    /// A background pool's stop flag ([`crate::idle::in_background`]); none in the foreground.
    stop: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
}

/// What the runs of a lane read without a lock.
struct LaneState {
    /// The lowest II whose run settled.
    low: AtomicI32,
    /// No II of the lane from here is needed ([`cap_from`]).
    cap: AtomicI32,
}

/// What the race's threads change under one lock.
struct Book {
    /// The next II of each lane.
    next: Vec<i32>,
    /// The runs of each lane by II.
    runs: Vec<BTreeMap<i32, Ran>>,
    /// Whether each lane's sweep has been read to a schedule (and capped the others).
    read_to: Vec<bool>,
}

impl Pool<'_, '_> {
    // TRLC-LINKS: REQ-TC-1271
    /// Whether no II of lane `k` at or above `ii` is needed: its cap, or an earlier race's
    /// record that its sweep settles nothing below a cap at least as high.
    fn needless(&self, k: usize, ii: i32) -> bool {
        let cap = self.lane[k].cap.load(Ordering::SeqCst);
        ii >= cap || self.lanes[k].above.is_some_and(|a| cap <= a)
    }

    // TRLC-LINKS: REQ-TC-1061, REQ-TC-1271
    /// The next II to run and its lane: the lowest II any lane may still start (the earlier
    /// lane on a tie); none past a lane's last II, above an II of it that settled, or needless,
    /// and none once a background pool is told to stop.
    fn claim(&self) -> Option<(i32, usize)> {
        if self.stopped() {
            return None;
        }
        let mut book = self.book.lock().unwrap_or_else(|e| e.into_inner());
        let open = |k: usize| {
            let ii = book.next[k];
            let l = &self.lanes[k];
            let runs = matches!(l.entry, Entry::Run(_)) && ii <= l.iis.1;
            let wanted = ii <= self.lane[k].low.load(Ordering::SeqCst) && !self.needless(k, ii);
            (runs && wanted).then_some((ii, k))
        };
        let pick = (0..self.lanes.len()).filter_map(open).min();
        if let Some((_, k)) = pick {
            book.next[k] += 1;
        }
        pick
    }

    // TRLC-LINKS: REQ-TC-1061, REQ-TC-1062, REQ-TC-1271
    /// Run IIs in increasing order until none is left; a run stops before a round once an II
    /// of its lane below it settled or its II is needless.
    fn work(&self) {
        while let Some((ii, k)) = self.claim() {
            self.run_claimed((ii, k));
        }
    }

    // TRLC-LINKS: REQ-TC-1380
    /// [`Pool::work`] of a background pool of `jobs` threads: an II only while a thread of
    /// search is free ([`crate::idle::background_enters`]); nothing once `stop` is set.
    fn work_behind(&self, jobs: u32, stop: &std::sync::atomic::AtomicBool) {
        while crate::idle::background_enters(jobs, stop) {
            let claimed = self.claim();
            if let Some(c) = claimed {
                self.run_claimed(c);
            }
            crate::idle::background_leaves();
            if claimed.is_none() {
                break;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-1061, REQ-TC-1062, REQ-TC-1271
    /// The run of claimed II `ii` of lane `k`, kept in the book and read.
    fn run_claimed(&self, (ii, k): (i32, usize)) {
        let Entry::Run(run) = self.lanes[k].entry else {
            return;
        };
        let settled = || {
            self.lane[k].low.load(Ordering::SeqCst) < ii || self.needless(k, ii) || self.stopped()
        };
        let watch = Watch {
            cap: self.lanes[k].budget.unwrap_or(u64::MAX),
            settled: &settled,
        };
        let r = run(ii, &watch);
        if settles(&r) {
            self.lane[k].low.fetch_min(ii, Ordering::SeqCst);
        }
        let mut book = self.book.lock().unwrap_or_else(|e| e.into_inner());
        book.runs[k].insert(ii, r);
        if book.read_to[k] {
            return;
        }
        let cap = self.lane[k].cap.load(Ordering::SeqCst);
        if let Some(w) = read_to(&book.runs[k], &self.lanes[k], cap) {
            book.read_to[k] = true;
            drop(book);
            self.publish(k, w);
        }
    }

    // TRLC-LINKS: REQ-TC-1380
    /// Whether this is a background pool that was told to stop.
    fn stopped(&self) -> bool {
        self.stop.as_ref().is_some_and(|s| s.load(Ordering::SeqCst))
    }

    // TRLC-LINKS: REQ-TC-1271
    /// Caps every other lane with a reach by lane `k`'s result at II `w`.
    fn publish(&self, k: usize, w: i32) {
        for (i, l) in self.lanes.iter().enumerate().filter(|&(i, _)| i != k) {
            if let Some(reach) = l.reach {
                let cap = cap_from((i, reach), (k, w));
                self.lane[i].cap.fetch_min(cap, Ordering::SeqCst);
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-1062, REQ-TC-1271
/// The II of the schedule lane `l`'s runs `runs` are read to below its cap `cap`, as [`read`]
/// reads them; none while a run below is missing, or when the budget or the safety cap stop
/// the reading first.
fn read_to(runs: &BTreeMap<i32, Ran>, l: &Lane, cap: i32) -> Option<i32> {
    let mut spent = 0u64;
    for ii in l.iis.0..=l.iis.1.min(cap.saturating_sub(1)) {
        let r = runs.get(&ii)?;
        let room = l.budget.map_or(u64::MAX, |b| b.saturating_sub(spent));
        let counted = r.starts.iter().take_while(|&&s| s < room).count();
        if counted < r.starts.len() || r.cut {
            return None;
        }
        spent += r.spent;
        match &r.hit {
            Ok(None) => {}
            Ok(Some(_)) => return Some(ii),
            Err(_) => return None,
        }
    }
    None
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

// TRLC-LINKS: REQ-TC-1271
/// `f` of each of `items`, in order, each on a thread of its own (this one among them). Each
/// call's effort is its own thread's: nothing is counted on this one.
pub(crate) fn apart<T: Send, R: Send>(items: Vec<T>, f: &(dyn Fn(T) -> R + Sync)) -> Vec<R> {
    each(items, |n| n, f)
}

// TRLC-LINKS: REQ-TC-1062, REQ-TC-1112, REQ-TC-1271
/// `f` of each of `items`, in order, on up to `width(items.len())` threads (this one among
/// them); a thread that does not start leaves its items to the others. The effort of each
/// thread stays its own.
fn each<T: Send, R: Send>(
    items: Vec<T>,
    width: fn(usize) -> usize,
    f: &(dyn Fn(T) -> R + Sync),
) -> Vec<R> {
    let n = items.len();
    let width = width(n).clamp(1, MAX_JOBS as usize).min(n);
    if width <= 1 {
        return items.into_iter().map(f).collect();
    }
    let queue = Mutex::new(items.into_iter().enumerate());
    let done: Mutex<Vec<Option<R>>> = Mutex::new((0..n).map(|_| None).collect());
    let work = || loop {
        let next = queue.lock().unwrap_or_else(|e| e.into_inner()).next();
        let Some((i, t)) = next else {
            break;
        };
        let r = f(t);
        done.lock().unwrap_or_else(|e| e.into_inner())[i] = Some(r);
    };
    std::thread::scope(|sc| {
        for _ in 1..width {
            // a thread that does not start leaves its items to the others
            let _ = std::thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(sc, work);
        }
        work();
    });
    let done = done.into_inner().unwrap_or_else(|e| e.into_inner());
    done.into_iter().flatten().collect()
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

    /// The result of a lane alone in [`races_keep_what_each_search_alone_finds`]: the II of its
    /// sweep's schedule, else its "serial schedule" one past its last II.
    fn alone(table: &[(Vec<u64>, bool)], budget: Option<u64>) -> i32 {
        sequential(table, budget)
            .0
            .unwrap_or(10 + table.len() as i32)
    }

    // TRLC-LINKS: REQ-TC-1271
    /// At any thread count, budget and reach, a race of two lanes reads each lane that could
    /// win as the lane alone, and a lane it reports beaten loses to the best lane read: the
    /// pair's result (the lower II, the earlier lane on a tie) is the one of the searches one
    /// at a time. A known result caps the other lane the same way.
    #[test]
    fn races_keep_what_each_search_alone_finds() {
        let a: Vec<(Vec<u64>, bool)> = vec![
            (vec![5, 7], false),
            (vec![30], false),
            (vec![1, 1, 1, 1], false),
            (vec![9, 2], true),
            (vec![3], true),
            (vec![100], false),
        ];
        let b: Vec<(Vec<u64>, bool)> = vec![
            (vec![4], false),
            (vec![2, 2], true),
            (vec![50], false),
            (vec![8], true),
            (vec![1], true),
            (vec![1], false),
        ];
        let c: Vec<(Vec<u64>, bool)> = vec![(vec![3], false); 6];
        let tables = [&a, &b, &c];
        for (x, y) in [(0, 1), (1, 0), (0, 2), (2, 0), (2, 1)] {
            let leak = |t: &Vec<(Vec<u64>, bool)>| -> &'static [(Vec<u64>, bool)] {
                Box::leak(t.clone().into_boxed_slice())
            };
            let pair = (leak(tables[x]), leak(tables[y]));
            let settings = [1, 2, 3, 8]
                .into_iter()
                .flat_map(|j| [(j, 0), (j, 1)])
                .flat_map(|(j, r)| [(j, r, false), (j, r, true)]);
            for budget in (0..60).step_by(3).map(Some).chain([None]) {
                settings
                    .clone()
                    .for_each(|s| race_like_alone((pair, budget), s, &format!("{x}/{y}")));
            }
        }
    }

    /// A lane of the fake searches: table `t` from II 10.
    type Table = &'static [(Vec<u64>, bool)];

    // TRLC-LINKS: REQ-TC-1271
    /// [`races_keep_what_each_search_alone_finds`] for the lanes `pair` within `budget`, on
    /// `jobs` threads with `reach`, the best lane's result `known` or not.
    fn race_like_alone(
        (pair, budget): ((Table, Table), Option<u64>),
        (jobs, reach, known): (u32, i32, bool),
        name: &str,
    ) {
        let hi = 10 + pair.0.len() as i32 - 1;
        let run = |t: Table| {
            move |ii: i32, w: &Watch| {
                let (steps, hit) = &t[(ii - 10) as usize];
                fake(ii, (steps, *hit), w)
            }
        };
        let (rx, ry) = (run(pair.0), run(pair.1));
        let want = [alone(pair.0, budget), alone(pair.1, budget)];
        let best = usize::from(want[1] < want[0]);
        let lane = |k: usize| Lane {
            iis: (10, hi),
            budget,
            entry: match (known && k == best, k) {
                (true, _) => Entry::Known(want[k]),
                (false, 0) => Entry::Run(&rx),
                (false, _) => Entry::Run(&ry),
            },
            reach: Some(reach),
            above: None,
        };
        let out = race(vec![lane(0), lane(1)], jobs);
        for (k, o) in out.iter().enumerate() {
            let at = format!(
                "{name} budget {budget:?} jobs {jobs} reach {reach} known {known} lane {k}"
            );
            let table = if k == 0 { pair.0 } else { pair.1 };
            let wins = (k == best).then_some(known);
            let lane = ((want[k] - reach, k), (want[best], best, wins));
            check_lane((o, (table, budget)), lane, &at);
        }
    }

    // TRLC-LINKS: REQ-TC-1271
    /// Lane `k`'s outcome `o` (its table and budget `alone`): read, the lane alone's result;
    /// beaten, a result (`w`, less its reach) that cannot beat the best lane's; known, only
    /// the best lane's, when it was known (`wins`: `Some(known)` for the best lane).
    fn check_lane(
        (o, alone): (&Raced, (Table, Option<u64>)),
        ((w, k), (top, best, wins)): ((i32, usize), (i32, usize, Option<bool>)),
        at: &str,
    ) {
        match o {
            Raced::Read(s) => {
                let got = s
                    .hit
                    .as_ref()
                    .ok()
                    .and_then(|h| h.as_ref().map(|h| h.sched.ii));
                assert_eq!(got, sequential(alone.0, alone.1).0, "{at}");
            }
            Raced::Beaten(_, _) => {
                assert_ne!(k, best, "{at}");
                assert!((w, k) > (top, best), "{at}");
            }
            Raced::Known => assert_eq!(wins, Some(true), "{at}"),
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
