// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Work of one compile on several threads, with the output of one thread (REQ-TC-1390).
//!
//! The functions of a module are compiled independently: each starts from its own `sir`
//! function and the settings of the compile, and every choice it makes is its own
//! ([`crate::FnCompiler::compile`] clears what a function's compile keeps). [`map`] runs such
//! independent units on up to `SIR_CLOCK_JOBS` threads and returns their results in the
//! order of the units, whichever thread made them and whenever, so whatever reads them reads
//! what one thread gives.
//!
//! A unit reads the settings of its compile from thread-local cells (the `with_*` scopes of
//! the modules, the clocking settings, the injected bugs of the tests); a worker runs with a
//! copy of the caller's ([`Settings`]). The counters a unit adds to (statistics the tests
//! read) are added to the caller's in the order of the units ([`Tally`]). Each worker counts
//! against the threads of search while it runs (sharc_ksyn::idle::working): a kernel search
//! running in the background (docs/design/ksyn.md 5.13) takes no new II while the workers
//! and the search fill `SIR_CLOCK_JOBS`.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

/// The stack of a worker: the size a kernel search's threads get (sharc_ksyn::idle), so that
/// a deep function compiles wherever the main thread's would.
pub(crate) const STACK: usize = 64 << 20;

/// Copies a thread-local `Cell` setting of each listed module.
macro_rules! cells {
    ($($field:ident: $ty:ty = $key:path;)*) => {
        /// The thread-local settings a unit of work reads ([`Settings::capture`]).
        #[derive(Clone)]
        pub(crate) struct Settings {
            $($field: $ty,)*
            /// The clocking settings' scope (CPU and values set for the thread).
            clock: sir::clock::settings::Scope,
            /// The `double` model of the interpreter and folding.
            model: sir::dpplus::DoubleModel,
            /// The bugs the tests turned on, here and in `sir`.
            inject: Vec<String>,
            inject_sir: Vec<String>,
        }

        impl Settings {
            /// This thread's settings.
            pub(crate) fn capture() -> Settings {
                Settings {
                    $($field: $key.with(std::cell::Cell::get),)*
                    clock: sir::clock::settings::scope(),
                    model: sir::dpplus::model(),
                    inject: crate::hooks::inject::ON.with(|v| v.borrow().clone()),
                    inject_sir: sir::opt::inject::all(),
                }
            }

            /// Runs `f` on this thread with the settings captured; the thread's own come back
            /// after it.
            pub(crate) fn run<T>(&self, f: impl FnOnce() -> T) -> T {
                let mine = Settings::capture();
                self.set();
                struct Back(Settings);
                impl Drop for Back {
                    fn drop(&mut self) {
                        self.0.set();
                    }
                }
                let _back = Back(mine);
                sir::clock::settings::with_scope(&self.clock, || {
                    sir::dpplus::with_model(self.model, f)
                })
            }

            /// Sets this thread's cells to these (the clocking scope and model are scoped by
            /// [`Settings::run`]).
            fn set(&self) {
                $($key.with(|c| c.set(self.$field));)*
                crate::hooks::inject::ON.with(|v| *v.borrow_mut() = self.inject.clone());
                for n in sir::opt::inject::all() {
                    sir::opt::inject::set(&n, false);
                }
                for n in &self.inject_sir {
                    sir::opt::inject::set(n, true);
                }
            }
        }
    };
}

cells! {
    cpu: sharc_isa::target::Cpu = crate::target::CPU;
    clock_cpu: Option<sharc_isa::target::Cpu> = crate::clockk::CPU;
    ret_fill: bool = crate::peep::RET_FILL;
    seed: u64 = crate::seed::SEED;
    same_loads: bool = crate::dagsplit::SAME_LOADS;
    cstream: Option<bool> = crate::cstream::FORCE;
    fstream: Option<bool> = crate::fstream::FORCE;
    sstream: Option<bool> = crate::sstream::FORCE;
    window: Option<bool> = crate::window::FORCE;
    pairspill: Option<bool> = crate::pairspill::FORCE;
    slotfill: Option<bool> = crate::slotfill::FORCE;
    slotfill_quick: bool = crate::slotfill::QUICK;
    costsim: bool = crate::costsim::FORCED;
    early: bool = crate::dagdist::EARLY;
    rings: bool = crate::circ::RINGS;
    pair_prefs: bool = crate::bundle::PAIR_PREFS;
    mfpair: bool = crate::mfpair::ON;
    fixed_m: bool = crate::isel::FIXED_M;
    reserved: Option<crate::mir::Reg> = crate::regalloc::RESERVED;
    spill_budget: Option<usize> = crate::regalloc::SPILL_BUDGET;
    spill_limit: Option<usize> = crate::regalloc::SPILL_LIMIT;
    steer: bool = crate::regalloc::STEER;
    rotate_m: Option<usize> = crate::regalloc::ROTATE_M;
    lru_data: bool = crate::regalloc::LRU_DATA;
    shome: bool = crate::regalloc::SHOME_ON;
    no_region_remat: bool = crate::regalloc::NO_REGION_REMAT;
    no_fusion: bool = crate::slpblock::NO_FUSION;
    press_off: bool = crate::slpblock::PRESS_OFF;
    strict_groups: bool = crate::sched::STRICT_GROUPS;
    px_in_order: bool = crate::sched::PX_IN_ORDER;
    spillidx: bool = crate::spillidx::ON;
    reuse: bool = crate::slptrial::REUSE;
    final_probe: bool = crate::slptrial::FINAL_PROBE;
}

/// What a unit added to the counters of its thread: the refusals of the lane pairing
/// (crate::slp::take_refusals), the loops left unpipelined (crate::sched::skipped_large), the
/// work of the schedulers (crate::sched::slots_tried, crate::postsched::runs_scheduled), the
/// proven rewrites (crate::peep_proven::stats) and the allocator's rematerialisations and
/// spill code (crate::regalloc::remats, crate::regalloc::spill_cost).
#[derive(Default)]
pub(crate) struct Tally {
    refusals: Vec<String>,
    skipped_large: u64,
    places_tried: u64,
    runs_scheduled: u64,
    stats: std::collections::BTreeMap<&'static str, u64>,
    remats: usize,
    spill_cost: u64,
}

impl Tally {
    // TRLC-LINKS: REQ-TC-1390
    /// This thread's counters, set back to zero.
    pub(crate) fn take() -> Tally {
        Tally {
            refusals: crate::slp::REFUSALS.with(|r| std::mem::take(&mut *r.borrow_mut())),
            skipped_large: crate::sched::SKIPPED_LARGE.with(|c| c.replace(0)),
            places_tried: crate::sched::TRIED.with(|c| c.replace(0)),
            runs_scheduled: crate::postsched::memo::FRESH.with(|c| c.replace(0)),
            stats: crate::peep_proven::STATS.with(|s| std::mem::take(&mut *s.borrow_mut())),
            remats: crate::regalloc::REMATS.with(|c| c.replace(0)),
            spill_cost: crate::regalloc::SPILL_COST.with(|c| c.replace(0)),
        }
    }

    // TRLC-LINKS: REQ-TC-1390
    /// Adds the counts to this thread's, as if the unit had run here (the refusals kept up to
    /// the 256 crate::slp keeps).
    pub(crate) fn add(self) {
        crate::slp::REFUSALS.with(|r| {
            let mut r = r.borrow_mut();
            let room = 256usize.saturating_sub(r.len());
            r.extend(self.refusals.into_iter().take(room));
        });
        crate::sched::SKIPPED_LARGE.with(|c| c.set(c.get() + self.skipped_large));
        crate::sched::TRIED.with(|c| c.set(c.get() + self.places_tried));
        crate::postsched::memo::FRESH.with(|c| c.set(c.get() + self.runs_scheduled));
        crate::peep_proven::STATS.with(|s| {
            let mut s = s.borrow_mut();
            for (k, v) in self.stats {
                *s.entry(k).or_insert(0) += v;
            }
        });
        crate::regalloc::REMATS.with(|c| c.set(c.get() + self.remats));
        crate::regalloc::SPILL_COST.with(|c| c.set(c.get() + self.spill_cost));
    }
}

// TRLC-LINKS: REQ-TC-1390
/// The threads [`map`] may use: `SIR_CLOCK_JOBS` (the budget the kernel search keeps to), one
/// when `SHARC_CC_PAR_FUNCS` is off.
pub(crate) fn jobs() -> usize {
    // wasm32-unknown-unknown starts no threads; the output is the same at any count
    if cfg!(target_family = "wasm") || !sir::clock::settings::switch_on("SHARC_CC_PAR_FUNCS") {
        return 1;
    }
    sir::clock::settings::number("SIR_CLOCK_JOBS").max(1) as usize
}

// TRLC-LINKS: REQ-TC-1390
/// Runs `f` counted against the threads of search (sharc_ksyn::idle::working) unless this
/// thread already is (a helper's place, or an outer [`counted`]).
pub(crate) fn counted<T>(f: impl FnOnce() -> T) -> T {
    if COUNTED.with(std::cell::Cell::get) {
        return f();
    }
    COUNTED.with(|c| c.set(true));
    struct Done;
    impl Drop for Done {
        // TRLC-LINKS: REQ-TC-1390
        fn drop(&mut self) {
            COUNTED.with(|c| c.set(false));
        }
    }
    let _done = Done;
    sharc_ksyn::idle::working(f)
}

thread_local! {
    /// Whether this thread counts against the threads of search now ([`counted`]).
    static COUNTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-1394
/// The size from which a function's independent trials go to [`map`] ([`trials`]): its
/// machine instructions before allocation. Below it the threads cost more than they gain.
pub(crate) const TRIALS_FROM: usize = 400;

// TRLC-LINKS: REQ-TC-1394
/// `f` of every unit in order, all at once ([`map`], the units the same size) when `wide` (the function's
/// size at least [`TRIALS_FROM`]), `SHARC_CC_PAR_TRIALS` is on, the hooks have no machine-IR
/// pass or observer and no search seed is active; else on this thread, each when it is
/// asked for.
/// For the independent trials of a variant choice: each a function of its unit and the
/// settings alone, reduced in order by the caller as before.
pub(crate) fn trials<'a, U: Sync, R: Send + 'a>(
    (wide, passive): (bool, bool),
    units: &'a [U],
    f: impl Fn(&U) -> R + Sync + 'a,
) -> Box<dyn Iterator<Item = R> + 'a> {
    let threads = wide && passive && trials_on();
    if !threads || units.len() <= 1 {
        // as they are asked for: a caller that stops early runs no more
        return Box::new(units.iter().map(f));
    }
    Box::new(map(units, |_| 0, |u| crate::slptrial::scope(|| f(u))).into_iter())
}

// TRLC-LINKS: REQ-TC-1394
/// Whether [`trials`] may use threads: no search seed active and `SHARC_CC_PAR_TRIALS` on.
fn trials_on() -> bool {
    !crate::seed::active() && sir::clock::settings::not_off("SHARC_CC_PAR_TRIALS")
}

// TRLC-LINKS: REQ-TC-1390
/// `f` of every unit, in the order of `units`: on this thread and on as many more as there are
/// free places among [`jobs`] (sharc_ksyn::idle::try_place; none free: on this thread
/// alone), the largest units (`size`) first, each with this thread's settings ([`Settings`])
/// and its counts added to this thread's in the order of the units ([`Tally`]). This thread
/// counts against the threads of search while it works (sharc_ksyn::idle::working). A unit
/// that panics panics here.
pub(crate) fn map<U: Sync, R: Send>(
    units: &[U],
    size: impl Fn(&U) -> usize,
    f: impl Fn(&U) -> R + Sync,
) -> Vec<R> {
    let jobs = jobs();
    if jobs <= 1 || units.len() <= 1 {
        return counted(|| units.iter().map(&f).collect());
    }
    let settings = Settings::capture();
    let mut order: Vec<usize> = (0..units.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(size(&units[i])));
    let next = AtomicUsize::new(0);
    let done: Mutex<Vec<Option<(R, Tally)>>> = Mutex::new((0..units.len()).map(|_| None).collect());
    let work = || loop {
        let k = next.fetch_add(1, Ordering::SeqCst);
        let Some(&i) = order.get(k) else {
            break;
        };
        let r = f(&units[i]);
        let t = Tally::take();
        done.lock().unwrap_or_else(|e| e.into_inner())[i] = Some((r, t));
    };
    let own = Tally::take();
    let room = u32::try_from(jobs).unwrap_or(u32::MAX);
    std::thread::scope(|s| {
        let mut helpers = Vec::new();
        while helpers.len() + 1 < jobs.min(units.len()) && sharc_ksyn::idle::try_place(room) {
            let h = std::thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(s, || {
                    let _place = Place::held();
                    settings.run(work);
                })
                .expect("a compile thread");
            helpers.push(h);
        }
        counted(work);
        for h in helpers {
            if let Err(p) = h.join() {
                std::panic::resume_unwind(p);
            }
        }
    });
    own.add();
    let done = done.into_inner().unwrap_or_else(|e| e.into_inner());
    done.into_iter()
        .map(|d| {
            let (r, t) = d.expect("every unit ran");
            t.add();
            r
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-1393
/// `(a(), b())`, with `b` on a thread of its own with this thread's settings ([`Settings`];
/// its counts added to this thread's after `a`'s) while this thread runs `a`, when
/// `SHARC_CC_PAR_FUNCS` and [`jobs`] allow; else one after the other. Two independent compiles
/// of the same source (crate::clockgain). The thread of `b` counts against the threads of
/// search while it works (sharc_ksyn::idle::working).
pub(crate) fn beside<A: Send, B: Send>(
    a: impl FnOnce() -> A,
    b: impl FnOnce() -> B + Send,
) -> (A, B) {
    if jobs() <= 1 {
        let x = a();
        return (x, b());
    }
    let settings = Settings::capture();
    let (x, (y, t)) = std::thread::scope(|s| {
        let h = std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(s, || {
                settings.run(|| {
                    let y = counted(b);
                    (y, Tally::take())
                })
            })
            .expect("a compile thread");
        let x = a();
        match h.join() {
            Ok(v) => (x, v),
            Err(p) => std::panic::resume_unwind(p),
        }
    });
    t.add();
    (x, y)
}

/// A place taken with sharc_ksyn::idle::try_place, given back when dropped; the thread that
/// holds it counts against the threads of search ([`counted`]).
pub(crate) struct Place(());

impl Place {
    // TRLC-LINKS: REQ-TC-1390
    /// This thread's hold on a place it took.
    pub(crate) fn held() -> Place {
        COUNTED.with(|c| c.set(true));
        Place(())
    }
}

impl Drop for Place {
    // TRLC-LINKS: REQ-TC-1390
    fn drop(&mut self) {
        COUNTED.with(|c| c.set(false));
        sharc_ksyn::idle::leave_place();
    }
}
