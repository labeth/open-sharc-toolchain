// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The quiet kernel's search ahead of time (docs/design/ksyn.md 5.13, REQ-TC-1382): a
//! loop with two kernels (clocking.md 4.33) asks for its quiet kernel only after its first
//! kernel is bound, but the quiet kernel's description is known before. `sir::clock` hands it
//! over ([`sir::clock::set_kernel_prefetch`]) before the first kernel's search; its search is
//! made ready here and starts in the background when the first search's pool has a thread
//! with no II left ([`sharc_ksyn::idle`]). When the request comes, a search whose
//! descriptions, budget and cache keys are the request's gives its result as if it had run
//! then: the search is a function of those alone (ksyn.md 5.8), so the kernel is the same.
//! A request that differs, or one that comes before the search started, searches as before;
//! a search no request took is stopped when the loop is bound.

use sharc_isa::target::Cpu;
use sharc_ksyn::{ksd, model::Model, prep::Ctx, search};
use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex};

/// How the request's search runs: a search of one description, or a race of its forms,
/// each whole or not (`crate::clockk::schedule_raced`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    Single,
    Raced(bool),
}

/// What a search ahead gave.
pub(crate) enum Out {
    Single(Box<Result<search::Found, search::Decline>>),
    Raced(Vec<search::Raced>),
}

/// Where a search ahead is.
enum State {
    /// Waiting for a thread of search to be free.
    Pending,
    Running,
    Done(Out),
    /// Taken back before it started, or stopped: no result.
    Dropped,
}

type Shared = Arc<(Mutex<State>, Condvar)>;

/// A search ahead and what identifies its request.
struct Spec {
    texts: Vec<String>,
    keys: Vec<u64>,
    mode: Mode,
    priors: Vec<search::Prior>,
    stop: Arc<AtomicBool>,
    state: Shared,
    /// Started early ([`early`]): kept past the end of a loop's binding ([`end`]) until the
    /// compile that asked for it ends ([`end_early`]).
    early: bool,
}

thread_local! {
    /// The searches ahead of the loop this thread binds.
    static SPECS: RefCell<Vec<Spec>> = const { RefCell::new(Vec::new()) };
}

/// What a search ahead needs, owned: its descriptions, target, budget and transcendental
/// setting, how it runs and what its forms' searches already know.
pub(crate) struct Plan {
    pub texts: Vec<String>,
    pub cpu: Cpu,
    pub tf: bool,
    pub b: search::Budget,
    pub mode: Mode,
    pub keys: Vec<u64>,
    pub priors: Vec<search::Prior>,
}

// TRLC-LINKS: REQ-TC-1382
/// Makes the search of `plan` ready to start when a thread of search is free, for a later
/// request with the same descriptions, mode, keys and priors to take ([`take`]).
pub(crate) fn ahead(plan: Plan) {
    if listed_already(&plan) {
        return;
    }
    let job = listed(plan, false);
    sharc_ksyn::idle::when_idle(job);
}

// TRLC-LINKS: REQ-TC-1382, REQ-TC-1391
/// Whether this thread already lists the search of `plan` (an early search, [`early`]).
fn listed_already(plan: &Plan) -> bool {
    SPECS.with(|s| {
        s.borrow().iter().any(|p| {
            p.mode == plan.mode
                && p.keys == plan.keys
                && p.priors == plan.priors
                && p.texts == plan.texts
        })
    })
}

// TRLC-LINKS: REQ-TC-1391
/// Starts the search of `plan` now, in the background (it takes an II only while a thread of
/// search is free: sharc_ksyn::idle), for a later request with the same descriptions, mode,
/// keys and priors to take ([`take`]): a kernel the gain decision's first compile asked for
/// (crate::clockk::deferring) is searched while the compiles before the search run. Kept
/// until [`end_early`]; nothing when the same search is already listed.
pub(crate) fn early(plan: Plan) {
    if listed_already(&plan) {
        return;
    }
    let job = listed(plan, true);
    let _ = std::thread::Builder::new().stack_size(64 << 20).spawn(job);
}

// TRLC-LINKS: REQ-TC-1382, REQ-TC-1391
/// Lists the search of `plan` for its request ([`take`]); the job that runs it.
fn listed(plan: Plan, early: bool) -> Box<dyn FnOnce() + Send> {
    let stop = Arc::new(AtomicBool::new(false));
    let state: Shared = Arc::new((Mutex::new(State::Pending), Condvar::new()));
    let spec = Spec {
        texts: plan.texts.clone(),
        keys: plan.keys.clone(),
        mode: plan.mode,
        priors: plan.priors.clone(),
        stop: stop.clone(),
        state: state.clone(),
        early,
    };
    SPECS.with(|s| s.borrow_mut().push(spec));
    Box::new(move || run(plan, (&stop, &state)))
}

// TRLC-LINKS: REQ-TC-1382
/// The search of `plan` in the background, unless it was taken back before it started.
fn run(plan: Plan, (stop, state): (&Arc<AtomicBool>, &Shared)) {
    {
        let mut st = state.0.lock().unwrap_or_else(|e| e.into_inner());
        if !matches!(*st, State::Pending) {
            return;
        }
        *st = State::Running;
    }
    let out = sharc_ksyn::idle::in_background(stop.clone(), || searched(&plan));
    let mut st = state.0.lock().unwrap_or_else(|e| e.into_inner());
    *st = match (out, stop.load(Ordering::SeqCst)) {
        (Some(out), false) => State::Done(out),
        _ => State::Dropped,
    };
    state.1.notify_all();
}

// TRLC-LINKS: REQ-TC-1382
/// The search `plan` describes, as the request would run it.
fn searched(plan: &Plan) -> Option<Out> {
    let model = Model::new(plan.cpu).with_tf(plan.tf);
    let descs: Vec<sharc_ksyn::desc::Desc> = plan
        .texts
        .iter()
        .map(|t| ksd::parse(t).ok())
        .collect::<Option<_>>()?;
    let cxs: Vec<Ctx> = descs.iter().map(|d| Ctx::new(d, model)).collect();
    Some(match plan.mode {
        Mode::Single => Out::Single(Box::new(search::search_why(cxs.first()?, plan.b.clone()))),
        Mode::Raced(_) => {
            let forms: Vec<search::Form> = cxs
                .iter()
                .zip(&plan.priors)
                .map(|(cx, &prior)| search::Form {
                    cx,
                    b: plan.b.clone(),
                    prior,
                })
                .collect();
            Out::Raced(search::race_why(&forms, plan.b.jobs))
        }
    })
}

// TRLC-LINKS: REQ-TC-1382
/// The result of the search ahead of the request whose descriptions are `cxs`, run as
/// `mode` with cache keys `keys` and priors `priors`: waited for when it runs; none when there
/// is no such search or it had not started (it then never does).
pub(crate) fn take(
    cxs: &[&Ctx],
    (mode, keys, priors): (Mode, &[u64], &[search::Prior]),
) -> Option<Out> {
    let texts: Vec<String> = cxs.iter().map(|cx| ksd::print(cx.d)).collect();
    let Some(spec) = matching((mode, keys, priors), &texts) else {
        if SPECS.with(|s| !s.borrow().is_empty()) {
            crate::clockk_diag::log("ahead: not this request");
        }
        return None;
    };
    let at = std::time::Instant::now();
    let out = sharc_ksyn::idle::urgent(&spec.stop, || outcome(&spec.state))?;
    let how = if out.is_some() { "taken" } else { "stopped" };
    crate::clockk_diag::log(&format!("ahead: {how} after {:.1?}", at.elapsed()));
    out
}

// TRLC-LINKS: REQ-TC-1382
/// This thread's search ahead run as `mode` with `keys` and `priors` on descriptions `texts`,
/// taken out of the list.
fn matching(
    (mode, keys, priors): (Mode, &[u64], &[search::Prior]),
    texts: &[String],
) -> Option<Spec> {
    SPECS.with(|s| {
        let mut s = s.borrow_mut();
        let same = |p: &Spec| p.mode == mode && p.keys == keys && p.priors == priors;
        let at = s
            .iter()
            .position(|p| same(p) && same_texts(&p.texts, texts))?;
        Some(s.remove(at))
    })
}

// TRLC-LINKS: REQ-TC-1382
/// What a search ahead in `state` gives: none when it had not started (it never does then);
/// else its result once it ends, none when it was stopped.
fn outcome(state: &Shared) -> Option<Option<Out>> {
    let mut st = state.0.lock().unwrap_or_else(|e| e.into_inner());
    if matches!(*st, State::Pending) {
        *st = State::Dropped;
        crate::clockk_diag::log("ahead: not started, searched now");
        return None;
    }
    while matches!(*st, State::Running) {
        st = state.1.wait(st).unwrap_or_else(|e| e.into_inner());
    }
    match std::mem::replace(&mut *st, State::Dropped) {
        State::Done(out) => Some(Some(out)),
        _ => Some(None),
    }
}

// TRLC-LINKS: REQ-TC-1382
/// Whether the descriptions `a` of a search ahead are `b`, as the engine reads them.
fn same_texts(a: &[String], b: &[String]) -> bool {
    let read = |t: &String| ksd::parse(t).ok().map(|d| ksd::print(&d));
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| read(x).as_ref() == Some(y))
}

// TRLC-LINKS: REQ-TC-1382, REQ-TC-1391
/// Stops every search ahead of this thread that no request took (the loop is bound), but
/// those started early ([`early`]: other loops may still ask for them).
pub(crate) fn end() {
    let specs = SPECS.with(|s| {
        let (early, done) = std::mem::take(&mut *s.borrow_mut())
            .into_iter()
            .partition(|p| p.early);
        *s.borrow_mut() = early;
        done
    });
    stop(specs);
}

// TRLC-LINKS: REQ-TC-1391
/// Stops every search ahead of this thread that no request took, those started early too
/// (the compile that asked for them ended).
pub(crate) fn end_early() {
    let specs = SPECS.with(|s| std::mem::take(&mut *s.borrow_mut()));
    stop(specs);
}

// TRLC-LINKS: REQ-TC-1382
/// Stops the searches of `specs`: one not started never starts.
fn stop(specs: Vec<Spec>) {
    for spec in specs {
        spec.stop.store(true, Ordering::SeqCst);
        let mut st = spec.state.0.lock().unwrap_or_else(|e| e.into_inner());
        if matches!(*st, State::Pending) {
            *st = State::Dropped;
        }
    }
}
