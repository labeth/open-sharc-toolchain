// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Kernels for clocked loops (docs/design/clocking.md section 4.7, REQ-TC-834, REQ-TC-836):
//! `sir::clock` describes the hot path of a clocked loop; here the kernel synthesis engine
//! (`sharc-ksyn`) is asked for a validated kernel of that description, and the routine its
//! exit guard calls is written: a shim from the kernel's fire code to the function that
//! runs the exact iteration, which `sir::clock` builds and today's backend compiles.
//!
//! No kernel (the loop then stays as it is) when the engine refuses the description, finds
//! no schedule, its emitter or validator fails, the kernel is no exit kernel without live
//! registers, its instance needs program memory the program's instance has no room for (a
//! front end's reserve there, docs/design/clocking.md 4.18), or its iteration is not
//! shorter than the first estimate of today's code (the loop's sir instructions); the
//! driver then weighs every kernel kept against the plain loop's emitted code
//! ([`crate::clockgain`], REQ-TC-949).
//!
//! The kernel's state is per call and per instance (docs/design/ksyn.md 5.6): its frame,
//! and an instance block the bound function makes in its own frame for each call
//! (`sir::clock::bind`); the routine gets that block's address from the kernel's frame.
//! Nothing here is static (REQ-TC-861).
//!
//! On by default (docs/design/clocking.md 4.25, 4.34; `SIR_CLOCK=0` turns it off), a kernel
//! kept only when the gain decision keeps it; `sharc-cc -fwcet-safe` or
//! `-Os` keeps every loop as it is whatever the settings say. Every setting and its default is in `sir::clock::settings` (one table;
//! a variable of the environment overrides its default, `=0` turns a stage off). The
//! engine's: `SIR_CLOCK_ATTEMPTS` its attempts per II (default 40), `SIR_CLOCK_STAGES` the
//! stages an iteration may span (3), `SIR_CLOCK_SPILLS` its spill rounds (0),
//! `SIR_CLOCK_CORE` its constructive core (0 off, 1 before the searches, 2 alone, the
//! default: the core and the serial schedule when nothing better stands),
//! `SIR_CLOCK_EXACT` the effort of its exact times phase in SAT conflicts per run (0 off; an
//! effort, so the kernel never depends on the machine), `SIR_CLOCK_TF` lane stores as one
//! conditional store on BTF where the engine may (1, the default; REQ-TC-902), `SIR_CLOCK_MIN_II` the II its
//! search starts at when above the bound (0), `SIR_CLOCK_WARM=1` starts each run of the core
//! after a repair from the exact times of the run before it (REQ-TC-906), `SIR_CLOCK_CHAINS`
//! (on) counts the index registers by the chains' steps and lays out and addresses by them
//! (REQ-TC-908), `SIR_CLOCK_CHOOSE=1` makes the core's register repairs choices of the exact
//! times (second loads offered, values kept apart or not, REQ-TC-909), `SIR_CLOCK_LEVELS=1`
//! with the chains walks the objects accessed more than once on level chains (REQ-TC-910),
//! `SIR_CLOCK_SWING=1` (on by default, clocking.md 4.31) takes the core's times from the
//! swing scheduler (REQ-TC-911), `SIR_CLOCK_JOBS` the IIs the core searches at once (4; the
//! kernel is the same at any count, REQ-TC-1061), `SIR_CLOCK_EFFORT` the core's effort budget
//! in millions of engine steps (REQ-TC-1062, ksyn.md 5.8),
//! `SIR_CLOCK_GAIN=0` takes a kernel whatever today's code costs (the first check here and
//! the driver's decision are on whenever kernels are).
//! The engine's search cache (a file, not a setting, REQ-TC-1400): `-fkernel-cache=FILE` or
//! `SIR_CLOCK_CACHE=FILE` names it, `-fno-kernel-cache` or `SIR_CLOCK_CACHE=0` turns it off;
//! the `sharc-cc` command keeps it per user by default ([`default_cache_on`]).

use crate::clockk_spec::{Mode, Out};
use sharc_isa::target::Cpu;
use sharc_ksyn::emit::Kernel;
use sharc_ksyn::{ksd, model::Model, prep::Ctx, search};
use sir::clock::{settings, Bound, Pointer, Ref, Request, TableWord};
use sir::Module;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

thread_local! {
    /// The target of the kernels the pipeline asks for on this thread.
    pub(crate) static CPU: Cell<Option<Cpu>> = const { Cell::new(None) };
    /// The engine's wall-clock safety cap stopped a search of this compilation (its note):
    /// the compilation fails ([`take_capped`]), it never falls back to today's code.
    static CAPPED: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
    /// The loops bound on this thread, until the driver takes them ([`take_bids`]).
    static BIDS: std::cell::RefCell<Vec<Bid>> = const { std::cell::RefCell::new(Vec::new()) };
    /// Under [`deferring`]: the loops a kernel was asked for, none searched.
    static ASKS: std::cell::RefCell<Option<Vec<Ask>>> = const { std::cell::RefCell::new(None) };
}

/// The search results of this process by the engine's cache key: a description searched
/// again with the same budget (the driver's compile after its gain decision, a profile
/// run's build and the build with its profile) is replayed, as from the cache file.
static MEMO: std::sync::OnceLock<std::sync::Mutex<BTreeMap<u64, sharc_ksyn::cache::Record>>> =
    std::sync::OnceLock::new();

/// The forms of this process a race beat, by the engine's cache key: their core's sweep has
/// no schedule below the II (REQ-TC-1272), as in the cache file.
static ABOVE: std::sync::OnceLock<std::sync::Mutex<BTreeMap<u64, i32>>> =
    std::sync::OnceLock::new();

// TRLC-LINKS: REQ-TC-1272
/// What this process or the cache file `cache` knows of the form with cache key `key` that a
/// race beat: the II below which its core's sweep has no schedule.
fn above_get(key: u64, cache: Option<&std::path::Path>) -> Option<i32> {
    let mine = ABOVE.get().and_then(|m| m.lock().ok()?.get(&key).copied());
    mine.or_else(|| sharc_ksyn::cache::get_above(cache?, key))
}

// TRLC-LINKS: REQ-TC-1272
/// Keeps that a race beat the form with cache key `key` below II `ii`, for this process and
/// in the cache file `cache`.
fn above_put(key: u64, ii: i32, cache: Option<&std::path::Path>) {
    let m = ABOVE.get_or_init(Default::default);
    if let Ok(mut m) = m.lock() {
        m.insert(key, ii);
    }
    if let Some(c) = cache {
        if let Err(e) = sharc_ksyn::cache::put_above(c, key, ii) {
            cache_note(c, &e);
        }
    }
}

// TRLC-LINKS: REQ-TC-1094
/// The search result of this process with cache key `key`, if any.
fn memo_get(key: u64) -> Option<sharc_ksyn::cache::Record> {
    let m = MEMO.get()?.lock().ok()?;
    m.get(&key).cloned()
}

// TRLC-LINKS: REQ-TC-1094
/// Keeps the search result `r` with cache key `key` for the rest of the process.
fn memo_put(key: u64, r: &sharc_ksyn::cache::Record) {
    let m = MEMO.get_or_init(Default::default);
    if let Ok(mut m) = m.lock() {
        m.insert(key, r.clone());
    }
}

/// A loop the pipeline asked a kernel for under [`deferring`]: what the gain decision can
/// weigh before the search (sharc-cc `clockgain`, docs/design/clocking.md 4.35).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ask {
    /// The symbol of the function whose loop it is.
    pub func: String,
    /// The kernel's symbol.
    pub kernel: String,
    /// The exact iteration's symbol.
    pub exact: String,
    /// The kernel's instance may be in the program's (a front end's reserve): where it is
    /// then depends on the kernel the search finds, and so does the exact iteration.
    pub reserve: bool,
    /// The loop's second kernel (the quiet one, clocking.md 4.33), weighed with its first.
    pub paired: bool,
    /// A lower bound of the II any search of its description finds (0: none known): the
    /// engine's bound at the budget's stages, at most the serial schedule's length, the
    /// least of the description's forms the search may take.
    pub ii_floor: u32,
    /// The estimate of today's code a kernel has to beat ([`Request::today`]).
    pub today: usize,
}

// TRLC-LINKS: REQ-TC-1092
/// Runs `f` (a compile) with every kernel request recorded and bound to a stand-in without
/// a search ([`stand_in`]); what `f` returned and the requests. The compile's listing has
/// each loop's exact iteration as a kernel's would be but for where the kernel's words are.
pub fn deferring<T>(f: impl FnOnce() -> T) -> (T, Vec<Ask>) {
    let prev = ASKS.with(|a| a.replace(Some(Vec::new())));
    let r = f();
    let asks = ASKS.with(|a| a.replace(prev)).unwrap_or_default();
    (r, asks)
}

// TRLC-LINKS: REQ-TC-1092
/// Under [`deferring`]: records request `r` and binds it to a stand-in ([`stand_in`]).
fn deferred(r: &Request, cpu: Cpu) -> Option<Result<Bound, String>> {
    ASKS.with(|a| a.borrow().is_some()).then(|| {
        let name = r
            .desc
            .ksd
            .lines()
            .next()
            .and_then(|l| l.strip_prefix("kernel "));
        let ask = Ask {
            func: r.func.to_string(),
            kernel: format!("_{}", name.unwrap_or_default()),
            exact: r.exact.to_string(),
            reserve: r.reserve.is_some() || r.reserve_pm.is_some(),
            paired: r.pairs_with.is_some(),
            ii_floor: ii_floor(r, cpu),
            today: r.today,
        };
        let b = stand_in(&ask.kernel, r);
        ASKS.with(|a| a.borrow_mut().as_mut().map(|v| v.push(ask)));
        if settings::not_off("SIR_CLOCK_EARLY") {
            if let Some(plan) = ahead_plan(r, cpu) {
                crate::clockk_spec::early(plan);
            }
        }
        Ok(b)
    })
}

// TRLC-LINKS: REQ-TC-1391
/// Runs `f` (the gain decision's compiles) and then stops the searches started early for the
/// requests of its first compile ([`deferring`]) that no request took.
pub fn with_early<T>(f: impl FnOnce() -> T) -> T {
    struct End;
    impl Drop for End {
        // TRLC-LINKS: REQ-TC-1391
        fn drop(&mut self) {
            crate::clockk_spec::end_early();
        }
    }
    let _end = End;
    f()
}

// TRLC-LINKS: REQ-TC-1092
/// A stand-in for the kernel `kernel` of request `r`, made without the engine: no code (its
/// symbols stay undefined in a listing), no record, its instance outside the program's, the
/// elapsed count (when tracked) in its first word and a word for each lane of each table
/// object of the description after it, in data memory. A kernel the engine makes has the
/// same table words, where its layout puts them; binding the loop to the stand-in gives the
/// exact iteration such a kernel's would be but for those places.
fn stand_in(kernel: &str, r: &Request) -> Bound {
    let tables = stand_in_tables(&r.desc.ksd);
    Bound {
        kernel: kernel.to_string(),
        inst_words: 1 + tables.len() as u32,
        tables,
        pm_words: 0,
        min_count: 1,
        resident: false,
        record: Vec::new(),
        rec_places: BTreeMap::new(),
        elapsed_word: r.desc.has_elapsed.then_some(0),
        left_word: None,
        asm: String::new(),
        ii: 1,
        scratch: 0,
    }
}

// TRLC-LINKS: REQ-TC-1092
/// The table words of [`stand_in`]: each lane of each object of description `text`'s table
/// regions, from word 1 on (none when the text does not parse).
fn stand_in_tables(text: &str) -> Vec<TableWord> {
    let Ok(d) = ksd::parse(text) else {
        return Vec::new();
    };
    let table = |o: &&sharc_ksyn::desc::Obj| {
        d.regions[o.region].kind == sharc_ksyn::desc::RegionKind::Table
    };
    let mut out = Vec::new();
    for o in d.objs.iter().filter(table) {
        for e in [&o.x, &o.y].into_iter().take(usize::from(d.lanes)) {
            out.push(TableWord {
                word: 1 + out.len() as u32,
                pm: false,
                value: e.as_deref().and_then(Ref::parse),
                int: o.int,
            });
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-1092
/// A lower bound of the II [`make`] finds for request `r` on `cpu` (0: none): the least of
/// the bounds of the forms [`synth_parts`] may search (the description as it is, with words
/// in program memory, and with them in data memory). Each is the bound the search starts
/// at (`SIR_CLOCK_MIN_II` included) and at most the serial schedule's length; with spill
/// rounds (`SIR_CLOCK_SPILLS`) the description the engine schedules changes, so none.
fn ii_floor(r: &Request, cpu: Cpu) -> u32 {
    if setting("SIR_CLOCK_SPILLS") != 0 {
        return 0;
    }
    let text = &r.desc.ksd;
    let dm = DM_ONLY
        .iter()
        .fold(text.clone(), |t, (from, to)| t.replacen(from, to, 1));
    let forms = match r.reserve_pm.is_some() {
        true => vec![text.clone(), dm],
        false => vec![dm],
    };
    let b = budget();
    let floor = |t: &String| {
        let desc = ksd::parse(t).ok()?;
        let model = Model::new(cpu).with_tf(setting("SIR_CLOCK_TF") != 0);
        let cx = Ctx::new(&desc, model);
        let lb = sharc_ksyn::bound::Bounds::of(&cx, b.stages).top().ii;
        let lb = lb.max(1).max(b.min_ii);
        let lb = sharc_ksyn::core::serial_length(&cx).map_or(lb, |s| lb.min(s));
        u32::try_from(lb).ok()
    };
    forms.iter().map(floor).min().flatten().unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-898
/// The error of a compilation whose kernel search the engine's wall-clock safety cap
/// stopped (the first one), cleared; the pipeline fails with it rather than keep the loop
/// as it is, which would make the output depend on the machine's speed or load.
pub fn take_capped() -> Option<String> {
    CAPPED.with(|c| c.borrow_mut().take())
}

// TRLC-LINKS: REQ-TC-834
/// Runs `f` with the pipeline's kernel maker registered and `cpu` as the kernels' target.
pub fn with<T>(cpu: Cpu, f: impl FnOnce() -> T) -> T {
    if sir::clock::kernel_enabled() {
        sir::clock::set_kernel_maker(for_target);
        if settings::not_off("SIR_CLOCK_AHEAD") {
            sir::clock::set_kernel_prefetch((prefetch, prefetch_end));
        }
    }
    let prev = CPU.with(|c| c.replace(Some(cpu)));
    let r = f();
    CPU.with(|c| c.set(prev));
    r
}

// TRLC-LINKS: REQ-TC-834
/// The pipeline's maker: [`make`] for the target in effect.
fn for_target(r: &Request) -> Result<Bound, String> {
    let cpu = CPU.with(|c| c.get()).unwrap_or_else(crate::target::cpu);
    if let Some(b) = deferred(r, cpu) {
        return b;
    }
    let gain = settings::not_off("SIR_CLOCK_GAIN");
    let b = make(r, cpu, gain)?;
    BIDS.with(|v| {
        v.borrow_mut().push(Bid {
            func: r.func.to_string(),
            kernel: b.kernel.clone(),
            routine: r.routine.to_string(),
            exact: r.exact.to_string(),
            ii: b.ii,
            pairs_with: r.pairs_with.clone(),
            leaves: b.left_word.is_some(),
        })
    });
    Ok(b)
}

/// A loop the pipeline bound on this thread: what the driver's gain decision weighs
/// (sharc-cc `clockgain`, docs/design/clocking.md 4.25).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bid {
    /// The symbol of the function whose loop it was.
    pub func: String,
    /// The kernel's symbol.
    pub kernel: String,
    /// The guard's routine and the exact iteration (symbols).
    pub routine: String,
    pub exact: String,
    /// The kernel's initiation interval (cycles an iteration in its steady state).
    pub ii: u32,
    /// For the second kernel of a loop (the quiet one, docs/design/clocking.md 4.33): the
    /// symbol of the loop's first kernel, with which it is weighed.
    pub pairs_with: Option<String>,
    /// The kernel leaves when a mode turns on, and the loop goes on in its first kernel
    /// (clocking.md 4.36): a hand-off, about a call of the first kernel.
    pub leaves: bool,
}

// TRLC-LINKS: REQ-TC-949
/// The loops bound on this thread since the last call (the driver's gain decision).
pub fn take_bids() -> Vec<Bid> {
    BIDS.with(|v| std::mem::take(&mut *v.borrow_mut()))
}

// TRLC-LINKS: REQ-TC-834
/// Adds what the loops the pipeline bound need to module `m` and runs the function passes
/// on the functions added (the exact iterations).
pub fn finish(m: &mut Module) {
    let added = sir::clock::take_added();
    if !added.funcs.is_empty() {
        let first = added.into_module(m);
        sir::opt::optimize_added(m, first);
    }
}

// TRLC-LINKS: REQ-TC-834
/// Binds every clocked loop of `m` that gets a kernel for `cpu` with the guard `how`,
/// whatever the environment says and whatever today's code costs; the number of loops
/// bound. The functions added are not optimised.
pub fn bind_module(m: &mut Module, cpu: Cpu, how: sir::clock::Guard) -> usize {
    sir::clock::set_prover(crate::clock_obligation);
    sir::clock::set_asker(crate::clock_question);
    sir::clock::survey(m);
    let mut make = |r: &Request| make(r, cpu, false);
    let mut n = 0;
    for fi in 0..m.funcs.len() {
        let added = sir::clock::bind_kernels(&mut m.funcs[fi], how, &mut make);
        n += added.funcs.len();
        added.into_module(m);
    }
    n
}

// TRLC-LINKS: REQ-TC-862
/// The descriptions the engine would be asked for if the clocked loops of `m` were bound
/// with the guard `how`. Nothing is bound and no kernel is made.
pub fn descriptions(m: &Module, how: sir::clock::Guard) -> Vec<String> {
    sir::clock::set_prover(crate::clock_obligation);
    sir::clock::set_asker(crate::clock_question);
    let mut seen = Vec::new();
    let mut make = |r: &Request| {
        seen.push(r.desc.ksd.clone());
        Err("only the description".to_string())
    };
    for f in &m.funcs {
        sir::clock::bind_kernels(&mut f.clone(), how, &mut make);
    }
    seen
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-943
/// A numeric setting (`sir::clock::settings`: the environment, else its default).
fn setting(name: &str) -> u32 {
    settings::number(name)
}

/// The engine steps of one unit of `SIR_CLOCK_EFFORT` (REQ-TC-1062).
const EFFORT_UNIT: u64 = 1_000_000;

// TRLC-LINKS: REQ-TC-834, REQ-TC-943, REQ-TC-1063, REQ-TC-1066
/// The engine's search budget from the settings: attempts per II, the stages an iteration
/// may span (REQ-TC-841), the spill rounds (REQ-TC-843), the constructive core and its
/// times. Efforts only, so a kernel never depends on the machine.
fn budget() -> search::Budget {
    search::Budget {
        attempts: setting("SIR_CLOCK_ATTEMPTS"),
        ii_span: 40,
        seed: 1,
        stages: setting("SIR_CLOCK_STAGES") as i32,
        core: setting("SIR_CLOCK_CORE") as u8,
        exact: u64::from(setting("SIR_CLOCK_EXACT")),
        warm: setting("SIR_CLOCK_WARM") != 0,
        chains: setting("SIR_CLOCK_CHAINS") != 0,
        choose: setting("SIR_CLOCK_CHOOSE") != 0,
        levels: setting("SIR_CLOCK_LEVELS") != 0,
        swing: setting("SIR_CLOCK_SWING") != 0,
        regp: setting("SIR_CLOCK_REGP").min(2) as u8,
        descent: setting("SIR_CLOCK_DESCENT"),
        jobs: setting("SIR_CLOCK_JOBS").max(1),
        effort: u64::from(setting("SIR_CLOCK_EFFORT")) * EFFORT_UNIT,
        min_ii: setting("SIR_CLOCK_MIN_II") as i32,
        spill: (
            setting("SIR_CLOCK_SPILLS") as usize,
            search::SPILLS_PER_ROUND,
        ),
        ..search::Budget::default()
    }
}

/// A schedule and the spill rounds of the description it schedules.
type Scheduled = (
    sharc_ksyn::sched::Schedule,
    Vec<Vec<sharc_ksyn::spill::Spill>>,
);

// TRLC-LINKS: REQ-TC-834
/// The schedule of `cx` within budget `b`: replayed from the cache file if it has one,
/// else searched (and recorded).
fn schedule(cx: &Ctx, b: search::Budget) -> Result<Scheduled, String> {
    let cache = cache_file();
    let key = sharc_ksyn::cache::key(cx, &b);
    if let Some((_, s)) = recorded(cx, key, cache.as_deref()) {
        return Ok(s);
    }
    let ahead = crate::clockk_spec::take(&[cx], (Mode::Single, &[key], &[]));
    let got = match ahead {
        Some(Out::Single(got)) => *got,
        _ => search::search_why(cx, b),
    };
    found(key, cache.as_deref(), got)
}

/// The kernel cache the command line chose (`-fkernel-cache=FILE`, `-fno-kernel-cache`):
/// `Some(None)` none, `Some(Some(file))` that file; `None` when it chose nothing.
static CACHE_CHOSEN: std::sync::Mutex<Option<Option<std::path::PathBuf>>> =
    std::sync::Mutex::new(None);

/// Whether the per-user kernel cache ([`user_cache`]) is the default: the `sharc-cc`
/// command's (its `main`), not the library's, so that tests and tools that compile in their
/// own process (sharc-bench) never write it unless they name a file.
static CACHE_DEFAULT_ON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The diagnostic of a kernel cache that cannot be written has been given (one at most).
static CACHE_NOTED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

// TRLC-LINKS: REQ-TC-1400
/// Makes the per-user kernel cache the default of this process (`sharc-cc`'s `main`).
pub fn default_cache_on() {
    CACHE_DEFAULT_ON.store(true, std::sync::atomic::Ordering::Relaxed);
}

// TRLC-LINKS: REQ-TC-1400
/// The kernel cache the command line chose: `None` none (`-fno-kernel-cache`), else that
/// file (`-fkernel-cache=FILE`); over `SIR_CLOCK_CACHE` and the default.
pub fn choose_cache(file: Option<std::path::PathBuf>) {
    if let Ok(mut c) = CACHE_CHOSEN.lock() {
        *c = Some(file);
    }
}

// TRLC-LINKS: REQ-TC-1400
/// Under `SIR_CLOCK_TRACE`, says once that the kernel cache `what` cannot be used and why;
/// the compile goes on as without a cache.
fn cache_note(what: &std::path::Path, why: &dyn std::fmt::Display) {
    let first = !CACHE_NOTED.swap(true, std::sync::atomic::Ordering::Relaxed);
    if first && std::env::var_os("SIR_CLOCK_TRACE").is_some() {
        eprintln!("sharc-cc: no kernel cache ({}: {why})", what.display());
    }
}

// TRLC-LINKS: REQ-TC-1400
/// The per-user cache directory of the platform: `$XDG_CACHE_HOME` (when absolute) or
/// `$HOME/.cache` on Linux and the other Unix systems, `$HOME/Library/Caches` on macOS,
/// `%LOCALAPPDATA%` on Windows.
fn user_cache_dir() -> Option<std::path::PathBuf> {
    let abs = |v: &str| {
        let p = std::path::PathBuf::from(std::env::var_os(v)?);
        p.is_absolute().then_some(p)
    };
    if cfg!(windows) {
        return abs("LOCALAPPDATA");
    }
    if cfg!(target_os = "macos") {
        return abs("HOME").map(|h| h.join("Library/Caches"));
    }
    abs("XDG_CACHE_HOME").or_else(|| abs("HOME").map(|h| h.join(".cache")))
}

// TRLC-LINKS: REQ-TC-1400
/// The per-user kernel cache, `sharc-cc/ksyn-cache` in [`user_cache_dir`], its directory
/// made when missing; none (one diagnostic under `SIR_CLOCK_TRACE`) when it cannot be.
fn user_cache() -> Option<std::path::PathBuf> {
    let dir = user_cache_dir()?.join("sharc-cc");
    match std::fs::create_dir_all(&dir) {
        Ok(()) => Some(dir.join("ksyn-cache")),
        Err(e) => {
            cache_note(&dir, &e);
            None
        }
    }
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-1400
/// The kernel cache file: the command line's choice ([`choose_cache`]), else
/// `SIR_CLOCK_CACHE` (a file; `0` or empty: none), else the per-user cache when it is the
/// default ([`default_cache_on`]), else none.
fn cache_file() -> Option<std::path::PathBuf> {
    if let Some(c) = CACHE_CHOSEN.lock().ok().and_then(|c| c.clone()) {
        return c;
    }
    match std::env::var_os("SIR_CLOCK_CACHE") {
        Some(v) if v.is_empty() || v == "0" => None,
        Some(v) => Some(v.into()),
        None if CACHE_DEFAULT_ON.load(std::sync::atomic::Ordering::Relaxed) => {
            static USER: std::sync::OnceLock<Option<std::path::PathBuf>> =
                std::sync::OnceLock::new();
            USER.get_or_init(user_cache).clone()
        }
        None => None,
    }
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-1094
/// The search result of `cx` with cache key `key` this process or the cache file `cache` has,
/// with the schedule it replays (none when there is none or it no longer replays).
fn recorded(
    cx: &Ctx,
    key: u64,
    cache: Option<&std::path::Path>,
) -> Option<(sharc_ksyn::cache::Record, Scheduled)> {
    let r = memo_get(key).or_else(|| sharc_ksyn::cache::get(cache?, key))?;
    memo_put(key, &r);
    let rd = sharc_ksyn::spill::apply_rounds(cx.d, &r.spills);
    let rcx = Ctx::rewritten(&rd, cx.orig, cx.m);
    let at = if r.spills.is_empty() { cx } else { &rcx };
    let sched = sharc_ksyn::cache::replay(at, &r)?;
    let spills = r.spills.clone();
    Some((r, (sched, spills)))
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-898, REQ-TC-1094
/// The schedule of search result `got` (cache key `key`), recorded for this process and in
/// the cache file `cache`; why there is none (the safety cap's stop noted for the compile).
fn found(
    key: u64,
    cache: Option<&std::path::Path>,
    got: Result<search::Found, search::Decline>,
) -> Result<Scheduled, String> {
    let found = got.map_err(|why| {
        if let Some(note) = &why.capped {
            CAPPED.with(|c| c.borrow_mut().get_or_insert_with(|| note.clone()).clone());
        }
        why.to_string()
    })?;
    let r = sharc_ksyn::cache::Record {
        ii: found.sched.ii,
        knobs: found.knobs.clone(),
        spills: found.spills.clone(),
    };
    memo_put(key, &r);
    if let Some(c) = cache {
        if let Err(e) = sharc_ksyn::cache::put(c, key, &r) {
            cache_note(c, &e);
        }
    }
    Ok((found.sched, found.spills))
}

/// What a race gives for a form: its schedule or why there is none, `None` when the race beat it.
type RacedSchedule = Option<Result<Scheduled, String>>;

// TRLC-LINKS: REQ-TC-1271, REQ-TC-1272
/// The schedules of `cxs`, forms of one kernel of which the lowest II wins and the earlier on a
/// tie, within budget `b`: replayed where this process or the cache file has a record, the
/// others searched as one race (`search::race_why`) on `SIR_CLOCK_JOBS` threads, each whole
/// with `whole` (REQ-TC-1278). `None` for a form the race beat: whatever its search gives, it
/// loses to a form the race searched or replayed.
fn schedule_raced(cxs: &[&Ctx], (b, whole): (&search::Budget, bool)) -> Vec<RacedSchedule> {
    let cache = cache_file();
    let (keys, known, priors) = knowledge(cxs, (b, whole));
    let forms: Vec<search::Form> = cxs
        .iter()
        .zip(&priors)
        .map(|(cx, &prior)| search::Form {
            cx,
            b: b.clone(),
            prior,
        })
        .collect();
    let ahead = || crate::clockk_spec::take(cxs, (Mode::Raced(whole), &keys, &priors));
    let raced = match priors.iter().all(|p| matches!(p, search::Prior::Found(_))) {
        true => Vec::new(),
        false => match ahead() {
            Some(Out::Raced(raced)) => raced,
            _ => search::race_why(&forms, b.jobs),
        },
    };
    let mut raced = raced.into_iter();
    let out = known.into_iter().zip(keys).map(|(k, key)| {
        let r = raced.next();
        match (k, r) {
            (Some((_, s)), _) => Some(Ok(s)),
            (None, Some(search::Raced::Searched(got))) => Some(found(key, cache.as_deref(), *got)),
            (None, Some(search::Raced::Beaten(ii))) => {
                above_put(key, ii, cache.as_deref());
                None
            }
            (None, _) => Some(Err("the race lost the form".into())),
        }
    });
    out.collect()
}

/// What a race of forms knows before it runs: each form's cache key, its record (with the
/// schedule it replays) and its prior.
type Knowledge = (
    Vec<u64>,
    Vec<Option<(sharc_ksyn::cache::Record, Scheduled)>>,
    Vec<search::Prior>,
);

// TRLC-LINKS: REQ-TC-1271, REQ-TC-1272, REQ-TC-1382
/// What this process and the cache file know of the forms `cxs` within budget `b`, raced each
/// whole with `whole` ([`schedule_raced`]).
fn knowledge(cxs: &[&Ctx], (b, whole): (&search::Budget, bool)) -> Knowledge {
    let cache = cache_file();
    let keys: Vec<u64> = cxs.iter().map(|cx| sharc_ksyn::cache::key(cx, b)).collect();
    let known: Vec<Option<(sharc_ksyn::cache::Record, Scheduled)>> = cxs
        .iter()
        .zip(&keys)
        .map(|(cx, &key)| recorded(cx, key, cache.as_deref()))
        .collect();
    let prior = |(k, key): (&Option<(sharc_ksyn::cache::Record, Scheduled)>, &u64)| match k {
        Some((r, _)) => search::Prior::Found(r.ii),
        None if whole => search::Prior::Whole,
        None => above_get(*key, cache.as_deref()).map_or(search::Prior::None, search::Prior::Above),
    };
    let priors: Vec<search::Prior> = known.iter().zip(&keys).map(prior).collect();
    (keys, known, priors)
}

// TRLC-LINKS: REQ-TC-1382
/// Makes the search for request `r` (the quiet kernel of a loop whose first kernel is about to
/// be searched, docs/design/ksyn.md 5.13) ready to run ahead, as [`make`] would search it: not
/// under [`deferring`], nor when everything it would search is known.
pub fn prefetch(r: &Request) {
    if ASKS.with(|a| a.borrow().is_some()) {
        return;
    }
    let cpu = CPU.with(|c| c.get()).unwrap_or_else(crate::target::cpu);
    if let Some(plan) = ahead_plan(r, cpu) {
        crate::clockk_spec::ahead(plan);
    }
}

// TRLC-LINKS: REQ-TC-1382
/// Stops the searches ahead no request took ([`prefetch`]).
pub fn prefetch_end() {
    crate::clockk_spec::end();
}

// TRLC-LINKS: REQ-TC-1382
/// The descriptions [`kernel_of`] searches first for request `r` on `cpu` and how: its forms
/// in data memory raced, those of a program-memory reserve raced whole, or one description.
fn searched_first(r: &Request, cpu: Cpu) -> Option<(Vec<String>, Mode)> {
    let forms = forms(r, cpu);
    let pm = r.reserve_pm.is_some();
    let texts = match pm {
        true => forms,
        false => forms.iter().map(|t| dm_text(t)).collect(),
    };
    let mode = match texts.len() {
        0 => return None,
        1 => Mode::Single,
        _ => Mode::Raced(pm),
    };
    Some((texts, mode))
}

// TRLC-LINKS: REQ-TC-1382
/// The search [`kernel_of`] starts for request `r` on `cpu`: the descriptions it searches
/// first and how (its forms raced, or one description), with their keys and priors; none when
/// nothing is left to search.
fn ahead_plan(r: &Request, cpu: Cpu) -> Option<crate::clockk_spec::Plan> {
    let (texts, mode) = searched_first(r, cpu)?;
    let tf = setting("SIR_CLOCK_TF") != 0;
    let model = Model::new(cpu).with_tf(tf);
    let descs: Vec<sharc_ksyn::desc::Desc> = texts
        .iter()
        .map(|t| ksd::parse(t).ok())
        .collect::<Option<_>>()?;
    let cxs: Vec<Ctx> = descs.iter().map(|d| Ctx::new(d, model)).collect();
    let refs: Vec<&Ctx> = cxs.iter().collect();
    let mut b = budget();
    b.log |= crate::clockk_diag::on();
    let whole = mode != Mode::Raced(false);
    let (keys, known, priors) = knowledge(&refs, (&b, whole));
    if known.iter().all(Option::is_some) {
        return None;
    }
    let priors = if mode == Mode::Single {
        Vec::new()
    } else {
        priors
    };
    let shown: Vec<String> = keys.iter().map(|k| format!("{k:016x}")).collect();
    crate::clockk_diag::log(&format!("ahead: {mode:?} keys {}", shown.join(" ")));
    Some(crate::clockk_spec::Plan {
        texts,
        cpu,
        tf,
        b,
        mode,
        keys,
        priors,
    })
}

// TRLC-LINKS: REQ-TC-834
/// The validated kernel of description `text` with its II and the names of the
/// description's values, or why there is none.
fn synth(text: &str, cpu: Cpu) -> Result<Synth, String> {
    let desc = ksd::parse(text).map_err(|e| format!("description: {e}"))?;
    let model = Model::new(cpu).with_tf(setting("SIR_CLOCK_TF") != 0);
    let cx = Ctx::new(&desc, model);
    let mut b = budget();
    // Under the diagnosis the engine logs each II's first miss to standard error.
    b.log |= crate::clockk_diag::on();
    let file = crate::clockk_diag::request(text, (cpu, &cx, &b));
    let at = sharc_ksyn::wall::Instant::now();
    let found = synth_of(&desc, &cx, b);
    if let Some(file) = file {
        let how = found.as_ref().map(|s| format!("II {}", s.1));
        crate::clockk_diag::log(&format!("{file}: {how:?} in {:.1?}", at.elapsed()));
    }
    found
}

// TRLC-LINKS: REQ-TC-834
/// [`synth`] of the parsed description `desc` in context `cx` with budget `b`.
fn synth_of(desc: &sharc_ksyn::desc::Desc, cx: &Ctx, b: search::Budget) -> Result<Synth, String> {
    emitted((desc, cx), schedule(cx, b)?)
}

// TRLC-LINKS: REQ-TC-834
/// The validated kernel of the parsed description `desc` (context `cx`) from its schedule.
fn emitted(
    (desc, cx): (&sharc_ksyn::desc::Desc, &Ctx),
    (sched, spills): Scheduled,
) -> Result<Synth, String> {
    let model = cx.m;
    // The description the engine scheduled (with its spills); the kernel is validated
    // against the one it was given.
    let rd = sharc_ksyn::spill::apply_rounds(desc, &spills);
    let rcx = Ctx::rewritten(&rd, desc, model);
    let cx = if spills.is_empty() { cx } else { &rcx };
    let k = sharc_ksyn::emit::emit(cx, &sched)?;
    sharc_ksyn::validate::validate(cx, &sched, &k).map_err(|e| format!("validate: {e}"))?;
    let record = record_words(&k, cx.d)?;
    let cycles = k.body_cycles;
    Ok((k, cycles, cx.d.vals.clone(), record))
}

/// A validated kernel, its II, the description's values, and the words of its record.
type Synth = (Kernel, i32, Vec<String>, BTreeMap<String, (u32, bool)>);

// TRLC-LINKS: REQ-TC-900, REQ-TC-930
/// The word of the kernel's instance of each object of region `REC` (lane x's word; lane
/// y's follows it) and whether it is in the instance's part in program memory, by object
/// name.
fn record_words(
    k: &Kernel,
    d: &sharc_ksyn::desc::Desc,
) -> Result<BTreeMap<String, (u32, bool)>, String> {
    let Some(r) = d.regions.iter().position(|r| r.name == "REC") else {
        return Ok(BTreeMap::new());
    };
    let objs = d.objs.iter().enumerate().filter(|(_, o)| o.region == r);
    let word = |(o, obj): (usize, &sharc_ksyn::desc::Obj)| {
        let place = k.layout.place.get(o).copied().unwrap_or_default();
        let at = |(b, w): (usize, u32)| Some(k.inst.blocks.get(b).copied()?? + w);
        let at = match place {
            [Some(p), None] => at(p).map(|w| (w, false)),
            [None, Some(p)] => at(p).map(|w| (w, true)),
            _ => None,
        };
        let at = at.ok_or_else(|| format!("record object {} is not in the instance", obj.name))?;
        Ok((obj.name.clone(), at))
    };
    objs.map(word).collect()
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-861, REQ-TC-930
/// The table words of kernel `k` (words of its instance's DM part or of its part in
/// program memory) with their references.
fn tables(k: &Kernel) -> Result<Vec<TableWord>, String> {
    let word = |w: &sharc_ksyn::emit::TableWord| {
        let value = match &w.value {
            Some(t) => Some(Ref::parse(t).ok_or_else(|| format!("table reference {t}"))?),
            None => None,
        };
        Ok(TableWord {
            word: w.word,
            pm: w.bus == sharc_ksyn::mrt::Bus::Pm,
            value,
            int: w.int,
        })
    };
    k.setup.iter().map(word).collect()
}

/// The regions `sir::clock` may let the engine put in program memory, and the same with
/// their words in data memory.
const DM_ONLY: [(&str, &str); 4] = [
    ("region TAB table bus=any\n", "region TAB table bus=dm\n"),
    ("region TAB table bus=pm\n", "region TAB table bus=dm\n"),
    ("region REC record bus=any\n", "region REC record bus=dm\n"),
    ("region REC record bus=pm\n", "region REC record bus=dm\n"),
];

// TRLC-LINKS: REQ-TC-861, REQ-TC-930, REQ-TC-976, REQ-TC-979
/// The validated kernel of description `text` whose instance has a part in program
/// memory only where `fits` its words (the instance is in the program's reserve with a
/// part there, docs/design/clocking.md 4.18): when the engine puts more words into
/// program memory, or finds nothing better than the serial schedule with them, the
/// kernel of the description with them in data memory (the one with the shorter
/// iteration of the two). Without a part at all (`pm` false) the description goes to the
/// engine with them in data memory at once: a kernel with words in program memory could
/// not be taken, so its search would be spent for nothing.
fn synth_parts(
    text: &str,
    (cpu, pm): (Cpu, bool),
    fits: impl Fn(&Kernel) -> bool,
) -> Result<Synth, String> {
    match pm {
        true => parts_from(text, (cpu, synth(text, cpu)), fits),
        false => synth_dm(text, cpu),
    }
}

// TRLC-LINKS: REQ-TC-976, REQ-TC-1278
/// [`synth_parts`] of description `text` with words in either memory, from `found`, its
/// kernel as it is (the program-memory form's).
fn parts_from(
    text: &str,
    (cpu, found): (Cpu, Result<Synth, String>),
    fits: impl Fn(&Kernel) -> bool,
) -> Result<Synth, String> {
    let kept = match pm_kept(text, (cpu, found?), fits) {
        Some(Ok(found)) => return Ok(found),
        kept => kept.and_then(Result::err),
    };
    let found = synth_dm(text, cpu);
    match (kept, found) {
        (Some(k), Ok(f)) => Ok(if f.1 < k.1 { f } else { k }),
        (Some(k), Err(_)) => Ok(k),
        (None, found) => found,
    }
}

// TRLC-LINKS: REQ-TC-976
/// The kernel of description `text` with the record and the table in data memory.
fn synth_dm(text: &str, cpu: Cpu) -> Result<Synth, String> {
    dm_only(synth(&dm_text(text), cpu))
}

// TRLC-LINKS: REQ-TC-976
/// Description `text` with the record and the table in data memory.
fn dm_text(text: &str) -> String {
    DM_ONLY
        .iter()
        .fold(text.to_string(), |t, (from, to)| t.replacen(from, to, 1))
}

// TRLC-LINKS: REQ-TC-976
/// Kernel `found` of a description in data memory, refused when its instance still needs
/// program memory.
fn dm_only(found: Result<Synth, String>) -> Result<Synth, String> {
    let found = found?;
    match found.0.inst.pm {
        0 => Ok(found),
        _ => Err("the kernel's instance needs program memory".into()),
    }
}

// TRLC-LINKS: REQ-TC-1130, REQ-TC-1131, REQ-TC-1180, REQ-TC-1271
/// The forms of request `r`'s kernel on `cpu` the compiler searches, the preferred first:
/// its description, and with `SIR_CLOCK_UNPIN=1` (on `cpu`) the description with its pinned
/// constants loaded ([`sir::clock::KernelDesc::unpinned`]).
fn forms(r: &Request, cpu: Cpu) -> Vec<String> {
    let mut out = vec![r.desc.ksd.clone()];
    if settings::number_on("SIR_CLOCK_UNPIN", cpu) != 0 {
        out.extend(r.desc.unpinned());
    }
    out
}

// TRLC-LINKS: REQ-TC-930, REQ-TC-1131, REQ-TC-1271
/// The kernel of request `r` on `cpu`: with a reserve in program memory, of its forms
/// ([`forms`]) with their words in either memory where `fits` takes the instance
/// ([`parts_from`]), their searches raced whole, the unpinned one's kept only when shorter
/// ([`unpinned_or`]); else of its forms in data memory, raced ([`synth_forms`]).
fn kernel_of(
    (r, cpu): (&Request, Cpu),
    fits: impl Fn(&Kernel) -> bool + Copy,
) -> Result<Synth, String> {
    let texts = forms(r, cpu);
    if r.reserve_pm.is_none() {
        return synth_forms(&texts, cpu);
    }
    if texts.len() == 1 {
        return synth_parts(&texts[0], (cpu, true), fits);
    }
    // Searched whole (REQ-TC-1278): a form whose program-memory kernel does not fit or is no
    // better than the serial schedule goes on to its data-memory form, which a cap would hide.
    let raced = synth_raced(&texts, (cpu, true)).into_iter();
    let found = raced.map(|f| f.unwrap_or_else(|| Err("the race lost the form".into())));
    let mut parts = texts
        .iter()
        .zip(found)
        .map(|(t, f)| parts_from(t, (cpu, f), fits));
    let pinned = parts.next().unwrap_or_else(|| Err("no form".into()));
    let unpinned = parts.next().unwrap_or_else(|| Err("no form".into()));
    unpinned_or(pinned, unpinned)
}

// TRLC-LINKS: REQ-TC-976, REQ-TC-1131, REQ-TC-1271, REQ-TC-1273
/// The kernel of the forms `texts` of one kernel with their words in data memory: the one
/// with the shortest iteration, the earlier on a tie, as their kernels one at a time
/// ([`synth_dm`]) give. Their searches race ([`synth_raced`]); a form the race beat loses to a
/// form with a kernel, unless a form the race searched has none (its emission or validation
/// failed, say), when the beaten forms are searched alone (REQ-TC-1273).
fn synth_forms(texts: &[String], cpu: Cpu) -> Result<Synth, String> {
    if texts.len() == 1 {
        return synth_dm(&texts[0], cpu);
    }
    let dm: Vec<String> = texts.iter().map(|t| dm_text(t)).collect();
    let raced: Vec<Option<Result<Synth, String>>> = synth_raced(&dm, (cpu, false))
        .into_iter()
        .map(|r| r.map(dm_only))
        .collect();
    let failed = raced.iter().flatten().any(Result::is_err);
    let alone = |(r, t): (Option<Result<Synth, String>>, &String)| match r {
        Some(r) => r,
        None if failed => synth_dm(t, cpu),
        None => Err("a form the race beat".into()),
    };
    shortest(raced.into_iter().zip(texts).map(alone).collect())
}

// TRLC-LINKS: REQ-TC-1131, REQ-TC-1271
/// The kernel of `found` with the shortest iteration, the earlier on a tie; the first error
/// when none has one.
fn shortest(found: Vec<Result<Synth, String>>) -> Result<Synth, String> {
    let mut best: Option<Synth> = None;
    let mut first_err: Option<String> = None;
    for f in found {
        match f {
            Ok(s) if best.as_ref().is_none_or(|b| s.1 < b.1) => best = Some(s),
            Ok(_) => {}
            Err(e) => {
                first_err.get_or_insert(e);
            }
        }
    }
    best.ok_or_else(|| first_err.unwrap_or_default())
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-974, REQ-TC-1271
/// The validated kernels of the descriptions `texts` (forms of one kernel, the first preferred
/// on a tie) on `cpu`, their schedules raced ([`schedule_raced`], each whole with `whole`);
/// `None` for a form the race beat.
fn synth_raced(texts: &[String], (cpu, whole): (Cpu, bool)) -> Vec<Option<Result<Synth, String>>> {
    let model = Model::new(cpu).with_tf(setting("SIR_CLOCK_TF") != 0);
    let parse = |t: &String| ksd::parse(t).map_err(|e| format!("description: {e}"));
    let descs: Vec<Result<sharc_ksyn::desc::Desc, String>> = texts.iter().map(parse).collect();
    let cxs: Vec<Option<Ctx>> = descs
        .iter()
        .map(|d| d.as_ref().ok().map(|d| Ctx::new(d, model)))
        .collect();
    let mut b = budget();
    b.log |= crate::clockk_diag::on();
    let request =
        |(t, cx): (&String, &Option<Ctx>)| crate::clockk_diag::request(t, (cpu, cx.as_ref()?, &b));
    let files: Vec<Option<String>> = texts.iter().zip(&cxs).map(request).collect();
    let at = sharc_ksyn::wall::Instant::now();
    let parsed: Vec<&Ctx> = cxs.iter().flatten().collect();
    let mut scheds = schedule_raced(&parsed, (&b, whole)).into_iter();
    let emit = |(d, cx): (&Result<sharc_ksyn::desc::Desc, String>, &Option<Ctx>)| match (d, cx) {
        (Ok(d), Some(cx)) => scheds
            .next()
            .flatten()
            .map(|s| s.and_then(|s| emitted((d, cx), s))),
        (Err(e), _) => Some(Err(e.clone())),
        (Ok(_), None) => Some(Err("description".into())),
    };
    let out: Vec<Option<Result<Synth, String>>> = descs.iter().zip(&cxs).map(emit).collect();
    for (file, o) in files.iter().zip(&out) {
        let how = match o {
            None => "beaten by the race".to_string(),
            Some(r) => format!("{:?}", r.as_ref().map(|s| format!("II {}", s.1))),
        };
        if let Some(file) = file {
            crate::clockk_diag::log(&format!("{file}: {how} in {:.1?} (raced)", at.elapsed()));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-976, REQ-TC-979
/// Kernel `found` of description `text` with words in program memory where `fits` them:
/// `Ok` to take as it is, `Err` to compare with the data-memory form's (no better than
/// the serial schedule), `None` when it cannot be taken.
fn pm_kept(
    text: &str,
    (cpu, found): (Cpu, Synth),
    fits: impl Fn(&Kernel) -> bool,
) -> Option<Result<Synth, Synth>> {
    if found.0.inst.pm != 0 && !fits(&found.0) {
        return None;
    }
    let dm = DM_ONLY.iter().any(|(from, _)| text.contains(from));
    Some(match dm && serial(text, cpu, found.1) {
        true => Err(found),
        false => Ok(found),
    })
}

// TRLC-LINKS: REQ-TC-979
/// Whether a kernel of description `text` with iteration `ii` is no better than the
/// engine's serial schedule of it.
fn serial(text: &str, cpu: Cpu, ii: i32) -> bool {
    let Ok(desc) = ksd::parse(text) else {
        return false;
    };
    let model = Model::new(cpu).with_tf(setting("SIR_CLOCK_TF") != 0);
    let cx = Ctx::new(&desc, model);
    sharc_ksyn::core::serial_length(&cx).is_some_and(|len| ii >= len)
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-942
/// Whether kernel `k` (iteration `ii`) is the one request `r` asks for: its guard and,
/// with `gain`, an iteration shorter than the estimate of today's code.
fn accept(k: &Kernel, ii: i32, (r, gain): (&Request, bool)) -> Result<(), String> {
    let wrong_exit = k.exit == r.desc.after;
    let live_at_exit = k.exits_on_fire() && k.live != 0;
    let wrong_elapsed = k.elapsed_inst().is_some() != r.desc.has_elapsed;
    if wrong_exit || live_at_exit || wrong_elapsed {
        return Err("the kernel's guard is not the one asked for".into());
    }
    if gain && ii as usize >= r.today {
        return Err(format!(
            "no gain: II {ii} against {} instructions today",
            r.today
        ));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-1131
/// The kernel of the pinned description's `pinned` and the unpinned one's `unpinned`: the
/// unpinned one only when it is shorter, or the pinned one has none.
fn unpinned_or(
    pinned: Result<Synth, String>,
    unpinned: Result<Synth, String>,
) -> Result<Synth, String> {
    match (pinned, unpinned) {
        (Ok(p), Ok(u)) => Ok(if u.1 < p.1 { u } else { p }),
        (Err(_), Ok(u)) => Ok(u),
        (pinned, _) => pinned,
    }
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-942, REQ-TC-1173
/// The kernel for request `r` on `cpu`, with the routine of its guard; `gain`: only a
/// kernel whose iteration is shorter than the estimate of today's code. With
/// `SIR_CLOCK_LEAN_CALL=1` its frame's saves and restores carry the marks of the lean call
/// (crate::clockk_call).
pub fn make(r: &Request, cpu: Cpu, gain: bool) -> Result<Bound, String> {
    let text = &r.desc.ksd;
    let name = text.lines().next().and_then(|l| l.strip_prefix("kernel "));
    let name = name.ok_or("a description without a name")?;
    // The kernel's instance and its dirty word in the reserve of the program's instance,
    // its part in program memory (if it has one) in the reserve's part there.
    let in_dm = |k: &Kernel| {
        r.reserve
            .is_some_and(|(_, w)| u64::from(k.inst.dm) < u64::from(w))
    };
    let in_pm = |k: &Kernel| r.reserve_pm.is_some_and(|w| k.inst.pm <= w);
    let fits = |k: &Kernel| in_dm(k) && in_pm(k);
    let (k, ii, vals, rec) = kernel_of((r, cpu), fits)?;
    let taken = accept(&k, ii, (r, gain));
    crate::clockk_diag::log(&format!("{name}: II {ii} taken {taken:?}"));
    taken?;
    let resident = in_dm(&k);
    let record = r
        .desc
        .record
        .iter()
        .map(|(x, _)| rec.get(&format!("w{x}")).copied());
    let record: Vec<(u32, bool)> = record
        .collect::<Option<_>>()
        .ok_or("a record object the kernel does not place")?;
    if !record.is_empty() && !resident {
        return Err("a record whose kernel's instance is not in the program's".into());
    }
    let lean = r.fast_fire && setting("SIR_CLOCK_LEAN_FIRE") != 0;
    let shim = match r.fast_fire {
        true => crate::clockk_shim::shim_fast(&k, (r, resident, lean), &vals)?,
        false => shim(&k, (r, resident), &vals)?,
    };
    let asm = match setting("SIR_CLOCK_LEAN_CALL") != 0 {
        true => crate::clockk_call::mark(&k.asm, &format!("_{name}"), k.frame_ctx),
        false => k.asm.clone(),
    };
    Ok(Bound {
        kernel: format!("_{name}"),
        inst_words: k.inst.dm,
        tables: tables(&k)?,
        pm_words: k.inst.pm,
        // One more than the passes an iteration spans, and one for a peeled last iteration.
        min_count: k.min_count(),
        resident,
        record,
        rec_places: rec,
        elapsed_word: k.elapsed_inst(),
        left_word: k.left,
        asm: format!("{asm}{shim}"),
        ii: u32::try_from(ii).unwrap_or(u32::MAX),
        scratch: if lean { scratch_routine(&k) } else { 0 },
    })
}

/// The callee-saved data registers of the C ABI (docs/abi.md), one bit per number.
const CALLEE_SAVED_DATA: u16 = 0b1110_1110_1110_1000;

// TRLC-LINKS: REQ-TC-1150
/// The callee-saved data registers kernel `k`'s guard routine may use without saving them:
/// those the kernel's own frame saves for its caller, when the kernel enters again after the
/// call (an exit or tracked guard), so that it holds nothing in a data register across it
/// (its pins are set again where it enters); none otherwise.
pub(crate) fn scratch_routine(k: &Kernel) -> u16 {
    match k.exits_on_fire() && k.live == 0 {
        true => k.saves[0] & CALLEE_SAVED_DATA,
        false => 0,
    }
}

/// The DAG registers a C function may change (docs/abi.md, Registers): the kernel keeps
/// its chains in any of them, so the shim saves them all.
pub(crate) const CALLER_SAVED_DAG: [&str; 5] = ["I4", "I12", "I13", "M4", "M12"];

/// The argument registers of the C ABI (docs/abi.md).
pub(crate) const ARG_REGS: [&str; 3] = ["R4", "R8", "R12"];

// TRLC-LINKS: REQ-TC-836
/// The MODE1 bits the kernel sets for its loop (SIMD, broadcast loads), as its text names
/// them; `None` for a kernel that sets none.
pub(crate) fn mode_bits(asm: &str) -> Option<&str> {
    let set = asm
        .lines()
        .find_map(|l| l.trim().strip_prefix("BIT SET MODE1 "))?;
    set.strip_suffix(';')
}

// TRLC-LINKS: REQ-TC-836
/// The DAG registers whose length register the kernel sets to something other than zero
/// (its circular blocks): their B and L registers are not what a C function expects.
fn circular(asm: &str) -> BTreeSet<u8> {
    let length = |l: &str| {
        let (reg, value) = l.trim().strip_suffix(';')?.split_once(" = ")?;
        let n: u8 = reg.strip_prefix('L')?.parse().ok()?;
        (value.trim() != "0").then_some(n)
    };
    asm.lines().filter_map(length).collect()
}

// TRLC-LINKS: REQ-TC-836, REQ-TC-837, REQ-TC-838, REQ-TC-839
/// The routine `r.routine` the guard of kernel `k` calls: a shim to the C ABI function
/// `r.exact` (docs/abi.md). `vals` names the values of the kernel's description.
///
/// At the call the kernel is in its loop mode (SIMD and broadcast bits of MODE1 set), its
/// chains are in DAG registers, some of them circular (B and L set), and I6 / I7 are the
/// frame and stack pointer of the kernel's own frame (the kernel is entered by `CJUMP`,
/// reserves its frame below the stack pointer and pushes nothing else, so I7 is the next
/// free stack word, the stack arguments of the kernel's call are at `I6 + 1 ...` and the
/// kernel's instance pointer is a word of its frame). After an exit guard no data register is live;
/// after a call guard the kernel goes on with the registers of `Kernel::live`, and the
/// guard keeps the registers of the description's `kept` list for the routine.
///
/// The shim clears the mode bits and pushes, in this order: both lanes of every live
/// data register (a C function keeps neither the caller-saved registers nor any PEy
/// register); the kept registers, as the frame the function reads (word `2 * i` and
/// `2 * i + 1` are the lanes of kept register `i`); the DAG registers the ABI lets a
/// callee change (I4, I12, I13, M4, M12) and, per circular register, its B, I and L
/// registers (through R0: a DAG1 register is not stored through I7). It clears those L
/// registers (the ABI wants every L zero) and passes each pointer (the chain register
/// minus the contract's lead: the region's place of the fired iteration), the kernel's
/// instance pointer, then the address of the outside values among the kernel's own stack
/// arguments, then the frame's address: in R4, R8, R12, then in stack words below everything pushed. It calls
/// with the ABI's sequence, restores (B before I: a write to B loads I; the data
/// registers last), drops its stack words and returns with the mode bits set again. The
/// callee keeps the registers the ABI calls callee-saved, which covers the other index
/// and modify registers of the kernel; the constant modify registers are never written
/// by a kernel. Every word the shim writes is on the stack: nothing of a call is in
/// static storage.
fn shim(k: &Kernel, (r, resident): (&Request, bool), vals: &[String]) -> Result<String, String> {
    let circ = circular(&k.asm);
    let mut dag: Vec<String> = CALLER_SAVED_DAG.iter().map(|r| r.to_string()).collect();
    let chain = |c: &u8| [format!("B{c}"), format!("I{c}"), format!("L{c}")];
    dag.extend(
        circ.iter()
            .flat_map(chain)
            .filter(|r| !CALLER_SAVED_DAG.contains(&r.as_str())),
    );
    let lanes = |n: u8| [format!("R{n}"), format!("S{n}")];
    let live: Vec<String> = (0..16u8)
        .filter(|n| k.live >> n & 1 != 0)
        .flat_map(lanes)
        .collect();
    let kept = kept(k, r, vals)?;
    // Word 0 of the frame is the lowest address: pushed last.
    let both = |n: &u8| [format!("S{n}"), format!("R{n}")];
    let frame: Vec<String> = kept.iter().rev().flat_map(both).collect();
    let bits = mode_bits(&k.asm);
    let mut lines: Vec<String> = Vec::new();
    lines.extend(
        bits.iter()
            .flat_map(|b| [format!("BIT CLR MODE1 {b}"), "NOP".into()]),
    );
    let direct = |reg: &String| format!("DM(I7, M7) = {reg}");
    lines.extend(live.iter().chain(&frame).map(direct));
    let push = |reg: &String| [format!("R0 = {reg}"), "DM(I7, M7) = R0".into()];
    lines.extend(dag.iter().flat_map(push));
    lines.extend(circ.iter().map(|c| format!("L{c} = 0")));
    let mut args = arguments(k, (r, resident))?;
    let out = (args.len() + usize::from(!frame.is_empty())).saturating_sub(ARG_REGS.len());
    args.extend((!frame.is_empty()).then(|| Argument {
        from: "I7".into(),
        plus: (1 + out + dag.len()) as i64,
    }));
    lines.extend((out > 0).then(|| format!("MODIFY(I7, -{out})")));
    for (j, arg) in args.iter().enumerate() {
        let to = ARG_REGS.get(j).map_or("R0", |a| a);
        lines.extend(arg.load(to));
        let word = format!("DM({}, I7) = R0", 1 + j.saturating_sub(ARG_REGS.len()));
        lines.extend((j >= ARG_REGS.len()).then_some(word));
    }
    lines.push(format!("CJUMP {} (DB)", r.exact));
    lines.extend(["DM(I7, M7) = R2".into(), "DM(I7, M7) = PC".into()]);
    // The word pushed as number j is at I7 + total - j.
    let total = live.len() + frame.len() + dag.len() + out;
    lines.extend(restores(&dag, total - live.len() - frame.len()));
    let back = |(j, reg): (usize, &String)| format!("{reg} = DM({}, I7)", total - j);
    lines.extend(live.iter().enumerate().map(back));
    lines.push(format!("MODIFY(I7, {total})"));
    lines.push("RTS (DB)".into());
    lines.push(bits.map_or("NOP".into(), |b| format!("BIT SET MODE1 {b}")));
    lines.push("NOP".into());
    let body: String = lines.iter().map(|l| format!("    {l};\n")).collect();
    Ok(format!(".section .text\n{}:\n{body}", r.routine))
}

// TRLC-LINKS: REQ-TC-839
/// The data registers of the values the guard of kernel `k` keeps for the routine, in
/// the order of the description's list.
pub(crate) fn kept(k: &Kernel, r: &Request, vals: &[String]) -> Result<Vec<u8>, String> {
    let reg = |name: &String| {
        let held = k.keep.iter().find(|(v, _)| vals.get(*v) == Some(name));
        held.map(|(_, reg)| *reg)
            .ok_or(format!("the guard does not keep {name}"))
    };
    r.desc.kept.iter().map(reg).collect()
}

/// An argument of the exact iteration: a register of the kernel or a word of its frame,
/// plus a constant.
pub(crate) struct Argument {
    pub(crate) from: String,
    pub(crate) plus: i64,
}

impl Argument {
    // TRLC-LINKS: REQ-TC-838
    /// The instructions that put the argument into data register `to` (R1 is free: no data
    /// register is live at the routine's call).
    fn load(&self, to: &str) -> Vec<String> {
        let mut lines = vec![format!("{to} = {}", self.from)];
        if self.plus != 0 {
            lines.push(format!("R1 = {}", self.plus));
            lines.push(format!("{to} = {to} + R1"));
        }
        lines
    }
}

// TRLC-LINKS: REQ-TC-836, REQ-TC-837, REQ-TC-838
/// The arguments of the exact iteration of request `r` from kernel `k`: each pointer
/// (region order) is its chain register less the contract's lead; then the kernel's
/// instance pointer, a word of the kernel's frame (not for a `resident` instance, which the
/// exact iteration finds in the program's instance); the last one, if the request has
/// outside values, their address among the kernel's stack arguments.
pub(crate) fn arguments(
    k: &Kernel,
    (r, resident): (&Request, bool),
) -> Result<Vec<Argument>, String> {
    let pointer = |j: usize| {
        let p = k.pointers.iter().find(|p| p.region == j);
        let p = p.ok_or("a pointer the kernel's contract does not give")?;
        Ok(Argument {
            from: format!("I{}", p.ireg),
            plus: -p.lead,
        })
    };
    // The pointers' regions: the instance's or the record's first, then the streams'.
    let record = !r.desc.pointers.contains(&Pointer::Instance);
    let first = usize::from(record);
    let ptrs = (first..first + r.desc.pointers.len()).map(pointer);
    let mut args: Vec<Argument> = Vec::new();
    if record {
        // A record: the kernel has no pointer to the program's instance, whose reserve
        // its own instance is in.
        let (base, _) = r.reserve.ok_or("a record without a reserve")?;
        args.push(Argument {
            from: format!("DM({}, I6)", -2 - i64::from(k.inst_frame())),
            plus: -i64::from(base),
        });
    }
    args.extend(ptrs.collect::<Result<Vec<_>, String>>()?);
    args.extend((!resident).then(|| Argument {
        from: format!("DM({}, I6)", -2 - i64::from(k.inst_frame())),
        plus: 0,
    }));
    args.extend(r.env.map(|w| Argument {
        from: "I6".into(),
        plus: 1 + i64::from(w),
    }));
    Ok(args)
}

// TRLC-LINKS: REQ-TC-836, REQ-TC-837
/// The loads of the registers `regs` from the stack words they were pushed to, the first
/// of them at `I7 + top`: B registers first (a write to B loads I), then the index and
/// modify registers, then L.
fn restores(regs: &[String], top: usize) -> Vec<String> {
    let order = |reg: &(usize, &String)| match reg.1.as_bytes()[0] {
        b'B' => 0,
        b'L' => 2,
        _ => 1,
    };
    let mut back: Vec<(usize, &String)> = regs.iter().enumerate().collect();
    back.sort_by_key(order);
    let n = top;
    let load =
        |(at, reg): (usize, &String)| [format!("R0 = DM({}, I7)", n - at), format!("{reg} = R0")];
    back.into_iter().flat_map(load).collect()
}
