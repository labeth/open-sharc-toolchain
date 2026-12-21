// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! A function's two register orders compiled at once (REQ-TC-1392).
//!
//! [`crate::FnCompiler::compile_both_orders`] compiles a function in allocation order and,
//! when the probe of its first allocation finds least-recently-freed order close
//! ([`crate::FnCompiler::probe_lru`]), in that order too, after the first. Here the second
//! order starts on a thread of its own when the probe has spoken, while the first goes on,
//! and gives what it gives after the first:
//!
//! - It reads what the first compile leaves for it as the first leaves it: the SIMD trials
//!   decided so far (crate::slptrial, handed over at the probe) and the stream variant hint
//!   (crate::lib `stream_hint`, waited for until the first sets it or ends).
//! - The SIMD trials the first decides after the probe are the second's speculation: the
//!   second decides those it needs itself and logs them; when the first decided one of them
//!   otherwise, the second is compiled again after the first, as before.
//! - What the second leaves behind, the first's thread takes after the first in order: its
//!   noted choices (crate::lib `record`, replayed from a log), its trials, its hint, whether
//!   a region took the pressure-aware order, its counters (crate::par `Tally`).
//!
//! It needs a free place among `SIR_CLOCK_JOBS` (sharc_ksyn::idle::try_place): it waits for
//! one while the first goes on, and when none came before the first ended, the second order
//! runs after the first, as before. Not with a search seed (the allocations draw
//! from it in order), machine-IR passes or observers (they see the compiles in order), or
//! `SHARC_CC_PAR_ORDERS=0`.

use crate::legalize::Unsupported;
use crate::slptrial::{Decided, DecidedMap};
use crate::{ipra, par, Finished, FnCompiler, LruVerdict, Noted, Replay, StreamKind};
use std::cell::RefCell;
use std::sync::{Arc, Condvar, Mutex};

/// A stream variant hint as `STREAM_HINT` holds it (None: none yet).
type Hint = Option<Option<StreamKind>>;

/// From how many `sir` instructions a function's second order may get a thread: a thread
/// for a small function costs more than it saves.
const APART_SIR_INSTS: usize = 400;

/// What the first order's thread tells the second's.
#[derive(Default)]
struct Said {
    /// The probe found the orders close: the trials decided by then.
    start: Option<DecidedMap>,
    /// The first order's compile ended.
    ended: bool,
    /// The first order's stream variant hint, once it set one or ended.
    hint: Option<Hint>,
}

/// The first order's word to the second ([`Said`]).
#[derive(Default)]
pub(crate) struct Link {
    said: Mutex<Said>,
    cv: Condvar,
}

impl Link {
    // TRLC-LINKS: REQ-TC-1392
    fn tell(&self, f: impl FnOnce(&mut Said)) {
        let mut s = self.said.lock().unwrap_or_else(|e| e.into_inner());
        f(&mut s);
        self.cv.notify_all();
    }

    // TRLC-LINKS: REQ-TC-1392
    /// Waits until `ready` holds of what was said; its value.
    fn wait<T>(&self, ready: impl Fn(&mut Said) -> Option<T>) -> T {
        let mut s = self.said.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            if let Some(v) = ready(&mut s) {
                return v;
            }
            s = self.cv.wait(s).unwrap_or_else(|e| e.into_inner());
        }
    }

    // TRLC-LINKS: REQ-TC-1392
    /// Waits for a free place among `jobs` (sharc_ksyn::idle::try_place) until the first
    /// order's compile ends; whether one was taken.
    fn place(&self, jobs: u32) -> bool {
        let mut s = self.said.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            if s.ended {
                return false;
            }
            if sharc_ksyn::idle::try_place(jobs) {
                return true;
            }
            let wait = std::time::Duration::from_millis(20);
            s = self
                .cv
                .wait_timeout(s, wait)
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
    }
}

thread_local! {
    /// On the first order's thread while it compiles: its link to the second.
    static FIRST: RefCell<Option<Arc<Link>>> = const { RefCell::new(None) };
    /// On the second order's thread until it reads the hint: the first's link.
    static SECOND: RefCell<Option<Arc<Link>>> = const { RefCell::new(None) };
    /// On the second order's thread: the choices it noted, in order (true: merged).
    static NOTED: RefCell<Option<Vec<NoteOp>>> = const { RefCell::new(None) };
}

/// A noted choice: merged or not ([`crate::record_merged`]), kind, place, value.
type NoteOp = (bool, &'static str, u64, (bool, bool));

// TRLC-LINKS: REQ-TC-1392
/// The probe found the orders close ([`LruVerdict::Close`]): when this thread's first order
/// has a second waiting, the second starts with the trials decided now once a place is free.
pub(crate) fn close_found() {
    if let Some(link) = FIRST.with(|c| c.borrow().clone()) {
        let known = crate::slptrial::decided();
        link.tell(|s| s.start = Some(known));
    }
}

// TRLC-LINKS: REQ-TC-1392
/// The first order set the stream variant hint `h`: the second may read it.
pub(crate) fn hint_set(h: Hint) {
    if let Some(link) = FIRST.with(|c| c.borrow().clone()) {
        link.tell(|s| {
            s.hint.get_or_insert(h);
        });
    }
}

// TRLC-LINKS: REQ-TC-1392
/// On the second order's thread, before it first reads the stream variant hint: waits for the
/// first's (set, or the first ended) and takes it as this thread's.
pub(crate) fn hint_wait() {
    let Some(link) = SECOND.with(|c| c.borrow_mut().take()) else {
        return;
    };
    let h = link.wait(|s| s.hint);
    crate::STREAM_HINT.with(|c| c.set(h));
}

// TRLC-LINKS: REQ-TC-1392
/// On the second order's thread: notes choice `op` for the first's thread to replay.
pub(crate) fn noted(op: NoteOp) {
    NOTED.with(|c| {
        if let Some(v) = c.borrow_mut().as_mut() {
            v.push(op);
        }
    });
}

/// The second order's compile and what it left behind.
struct Second {
    out: Result<Finished, Unsupported>,
    decided: Vec<(u64, Decided)>,
    noted: Vec<NoteOp>,
    /// The hint it read (and maybe set), if it read one.
    hint: Option<Hint>,
    press_used: bool,
    tally: par::Tally,
}

impl Second {
    // TRLC-LINKS: REQ-TC-1392
    /// Whether the second order computed what it computes after the first: every trial it
    /// decided itself is one the first did not decide otherwise.
    fn holds(&self) -> bool {
        crate::slptrial::decided_alike(&self.decided)
    }

    // TRLC-LINKS: REQ-TC-1392
    /// Leaves on this thread what the second order leaves after the first; its compile.
    fn taken(self) -> Result<Finished, Unsupported> {
        for (merged, kind, ctx, v) in self.noted {
            if merged {
                crate::record_merged(kind, ctx, v);
            } else {
                crate::record(kind, ctx, v);
            }
        }
        crate::slptrial::add_decided(self.decided);
        if let Some(h) = self.hint {
            crate::STREAM_HINT.with(|c| c.set(h));
        }
        if self.press_used {
            crate::slpblock::note_press_used();
        }
        self.tally.add();
        self.out
    }
}

/// What the second order starts from: the settings, the noted choices and the hint of the
/// first's thread when the two began, and the outer probe.
struct Entry {
    settings: par::Settings,
    replay: (Option<Replay>, Noted),
    hint: Hint,
    outer: Option<LruVerdict>,
}

// TRLC-LINKS: REQ-TC-1392
/// Whether `f`'s second order may get a thread of its own.
fn wanted(fc: &FnCompiler, f: &sir::Function) -> bool {
    let large = crate::sir_insts(f) >= APART_SIR_INSTS;
    large && fc.hk.mir_passive() && allowed()
}

// TRLC-LINKS: REQ-TC-1392
/// Whether a second order may get a thread at all: threads to spare, `SHARC_CC_PAR_ORDERS`
/// on and no search seed active.
fn allowed() -> bool {
    let on = sir::clock::settings::switch_on("SHARC_CC_PAR_ORDERS");
    on && par::jobs() > 1 && !crate::seed::active()
}

// TRLC-LINKS: REQ-TC-1392
/// The second order of `f` in module `m` on its thread: waits for the probe's word; compiles
/// it as it is compiled after the first ([`Entry`], the trials handed over).
fn second(
    m: &sir::Module,
    (f, clobbers): (&sir::Function, &ipra::Clobbers),
    (entry, link): (&Entry, &Arc<Link>),
) -> Option<Second> {
    let known = link.wait(|s| match (s.start.take(), s.ended) {
        (Some(k), _) => Some(Some(k)),
        (None, true) => Some(None),
        _ => None,
    })?;
    if !link.place(u32::try_from(par::jobs()).unwrap_or(u32::MAX)) {
        return None;
    }
    let _place = par::Place::held();
    let quiet = crate::hooks::Active::default();
    let fc = FnCompiler::new(m, &quiet);
    Some(entry.settings.run(|| {
        crate::REPLAY.with(|r| *r.borrow_mut() = entry.replay.clone());
        crate::STREAM_HINT.with(|c| c.set(entry.hint));
        crate::LRU_PROBE.with(|c| c.set(entry.outer));
        if entry.hint.is_none() {
            SECOND.with(|c| *c.borrow_mut() = Some(link.clone()));
        }
        NOTED.with(|c| *c.borrow_mut() = Some(Vec::new()));
        let (out, used) = crate::slpblock::recording_press(|| {
            crate::slptrial::logging_decided(known, || {
                crate::slptrial::scope(|| fc.in_order(f, clobbers, true))
            })
        });
        let (out, decided) = out;
        let read = SECOND.with(|c| c.borrow_mut().take()).is_none() || entry.hint.is_some();
        Second {
            out,
            decided,
            noted: NOTED.with(|c| c.borrow_mut().take()).unwrap_or_default(),
            hint: read.then(|| crate::STREAM_HINT.with(std::cell::Cell::get)),
            press_used: used,
            tally: par::Tally::take(),
        }
    }))
}

/// Tells the second order, when the first order's compile ends (or unwinds), that no probe
/// word comes any more and what the stream variant hint is.
struct Ended<'a>(&'a Link);

impl Drop for Ended<'_> {
    // TRLC-LINKS: REQ-TC-1392
    fn drop(&mut self) {
        FIRST.with(|c| *c.borrow_mut() = None);
        let hint = crate::STREAM_HINT.with(std::cell::Cell::get);
        self.0.tell(|s| {
            s.ended = true;
            s.hint.get_or_insert(hint);
        });
    }
}

impl FnCompiler<'_> {
    // TRLC-LINKS: REQ-TC-1392
    /// [`FnCompiler::compile_both_orders`] after the probe was set up (`outer`: the verdict
    /// it replaced) with the second order on a thread of its own; None when not wanted
    /// ([`wanted`]).
    pub(crate) fn orders_apart(
        &self,
        f: &sir::Function,
        clobbers: &ipra::Clobbers,
        outer: Option<LruVerdict>,
    ) -> Option<Result<Finished, Unsupported>> {
        if !wanted(self, f) {
            return None;
        }
        let entry = Entry {
            settings: par::Settings::capture(),
            replay: crate::REPLAY.with(|r| r.borrow().clone()),
            hint: crate::STREAM_HINT.with(std::cell::Cell::get),
            outer,
        };
        let link = Arc::new(Link::default());
        let m = self.m;
        Some(std::thread::scope(|s| {
            let second = std::thread::Builder::new()
                .stack_size(par::STACK)
                .spawn_scoped(s, || second(m, (f, clobbers), (&entry, &link)))
                .expect("a compile thread");
            let ended = Ended(&link);
            FIRST.with(|c| *c.borrow_mut() = Some(link.clone()));
            let plain = self.in_order(f, clobbers, false);
            drop(ended);
            let second = match second.join() {
                Ok(v) => v,
                Err(p) => std::panic::resume_unwind(p),
            };
            self.after_first(f, clobbers, (outer, plain, second))
        }))
    }

    // TRLC-LINKS: REQ-TC-1392, REQ-TC-052, REQ-TC-220
    /// The end of [`FnCompiler::compile_both_orders`] with the first order's compile `plain`
    /// done and the second's, if it ran apart: as there, with the second taken when it holds
    /// ([`Second::holds`]) and compiled here again otherwise.
    fn after_first(
        &self,
        f: &sir::Function,
        clobbers: &ipra::Clobbers,
        (outer, plain, second): (
            Option<LruVerdict>,
            Result<Finished, Unsupported>,
            Option<Second>,
        ),
    ) -> Result<Finished, Unsupported> {
        let verdict = crate::LRU_PROBE.with(|c| c.replace(outer));
        crate::record_lru(verdict);
        if verdict == Some(LruVerdict::Clear) {
            return self.in_order(f, clobbers, true);
        }
        let plain = plain?;
        if verdict != Some(LruVerdict::Close) {
            return Ok(plain);
        }
        let held = second.as_ref().map(Second::holds);
        if std::env::var_os("SHARC_CC_VARIANT_TRACE").is_some() {
            let how = match held {
                Some(true) => "taken",
                Some(false) => "compiled again",
                None => "after the first",
            };
            eprintln!("second order {}: {how}", f.name);
        }
        let alt = match second.filter(|_| held == Some(true)) {
            Some(s) => s.taken(),
            None => self.in_order(f, clobbers, true),
        };
        self.closer(f, plain, alt)
    }
}
