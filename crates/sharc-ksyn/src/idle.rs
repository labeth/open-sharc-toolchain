// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Searches in the background (docs/design/ksyn.md 5.13, REQ-TC-1380): a sweep's pool started
//! under [`in_background`] runs an II only while the pools of the foreground leave one of the
//! process's threads of search free, and work handed to [`when_idle`] starts when a foreground
//! pool's thread runs out of IIs (the tail of its sweep). Neither changes what a run computes:
//! each run depends on its description, settings and II alone (5.8), so a background search
//! gives what the same search in the foreground gives; only when it runs differs.

use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{Arc, Mutex};

/// The threads of foreground pools still taking IIs.
static FOREGROUND: AtomicU32 = AtomicU32::new(0);
/// The threads of background pools running an II.
static BACKGROUND: AtomicU32 = AtomicU32::new(0);
/// The threads doing other work of the compile that counts against the threads of search
/// (sharc-cc's functions compiled at once, [`working`]).
static WORKING: AtomicU32 = AtomicU32::new(0);
/// Work to start when a foreground thread runs out of IIs.
static WAITING: Mutex<Vec<Box<dyn FnOnce() + Send>>> = Mutex::new(Vec::new());

thread_local! {
    /// The stop flag of the background search this thread runs, if it runs one.
    static STOP: RefCell<Option<Arc<AtomicBool>>> = const { RefCell::new(None) };
}

// TRLC-LINKS: REQ-TC-1380
/// Runs `f` with the pools of the sweeps it starts in the background: they take an II only
/// while a thread of search is free, and stop (before their next round and their next II) once
/// `stop` is set. What a stopped search returns is not a search's result: the caller drops it.
pub fn in_background<T>(stop: Arc<AtomicBool>, f: impl FnOnce() -> T) -> T {
    let prev = STOP.with(|s| s.replace(Some(stop)));
    let out = f();
    STOP.with(|s| s.replace(prev));
    out
}

// TRLC-LINKS: REQ-TC-1380
/// Starts `job` on a thread of its own when a thread of a foreground pool next runs out of IIs.
pub fn when_idle(job: Box<dyn FnOnce() + Send>) {
    WAITING.lock().unwrap_or_else(|e| e.into_inner()).push(job);
}

// TRLC-LINKS: REQ-TC-1380
/// The stop flag of the background search started on this thread (none: the foreground).
pub(crate) fn stop_flag() -> Option<Arc<AtomicBool>> {
    STOP.with(|s| s.borrow().clone())
}

// TRLC-LINKS: REQ-TC-1380
/// A foreground pool starts `threads` threads.
pub(crate) fn foreground_begins(threads: u32) {
    FOREGROUND.fetch_add(threads, Ordering::SeqCst);
}

// TRLC-LINKS: REQ-TC-1380
/// A thread of a foreground pool ran out of IIs: the work waiting for that starts.
pub(crate) fn foreground_ends() {
    FOREGROUND.fetch_sub(1, Ordering::SeqCst);
    let jobs = std::mem::take(&mut *WAITING.lock().unwrap_or_else(|e| e.into_inner()));
    for job in jobs {
        // the stack of a sweep's thread: the job's search may run its pool's work itself
        let _ = std::thread::Builder::new().stack_size(64 << 20).spawn(job);
    }
}

// TRLC-LINKS: REQ-TC-1380
/// Waits until a background thread may run an II with `jobs` threads of search in all (the
/// foreground's still taking IIs and the background's running one), and takes that place;
/// `false` (no place taken) once `stop` is set.
pub(crate) fn background_enters(jobs: u32, stop: &AtomicBool) -> bool {
    loop {
        if stop.load(Ordering::SeqCst) {
            return false;
        }
        let busy = BACKGROUND.load(Ordering::SeqCst);
        let others = FOREGROUND.load(Ordering::SeqCst) + WORKING.load(Ordering::SeqCst);
        let room = others + busy < jobs.max(1);
        let taken = room
            && BACKGROUND
                .compare_exchange(busy, busy + 1, Ordering::SeqCst, Ordering::SeqCst)
                .is_ok();
        if taken {
            return true;
        }
        if !room {
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
    }
}

// TRLC-LINKS: REQ-TC-1390
/// Runs `f`, other work of the compile on this thread, counted against the threads of search
/// while it runs: a background search takes no new II while the foreground pools, this work
/// and its own running IIs fill `SIR_CLOCK_JOBS` (an II already running finishes).
pub fn working<T>(f: impl FnOnce() -> T) -> T {
    struct Done;
    impl Drop for Done {
        // TRLC-LINKS: REQ-TC-1390
        fn drop(&mut self) {
            WORKING.fetch_sub(1, Ordering::SeqCst);
        }
    }
    WORKING.fetch_add(1, Ordering::SeqCst);
    let _done = Done;
    f()
}

// TRLC-LINKS: REQ-TC-1390
/// Takes a place for other work of the compile on a thread of its own when the foreground
/// pools and the other work already running leave one of `jobs` free; whether it took one.
/// The work counts against the threads of search as [`working`]'s does until
/// [`leave_place`]. A background search's running IIs do not stop it (they yield the place at
/// their next II).
pub fn try_place(jobs: u32) -> bool {
    loop {
        let w = WORKING.load(Ordering::SeqCst);
        if FOREGROUND.load(Ordering::SeqCst) + w >= jobs.max(1) {
            return false;
        }
        if WORKING
            .compare_exchange(w, w + 1, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
        {
            return true;
        }
    }
}

// TRLC-LINKS: REQ-TC-1390
/// Gives back a place [`try_place`] took.
pub fn leave_place() {
    WORKING.fetch_sub(1, Ordering::SeqCst);
}

// TRLC-LINKS: REQ-TC-1380
/// A background thread's II ended: its place is free.
pub(crate) fn background_leaves() {
    BACKGROUND.fetch_sub(1, Ordering::SeqCst);
}
