// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The SIMD trials of a function: its SIMD loops and lane-paired straight-line regions
//! ([`crate::simd::vectorize`]) are tried one by one, each kept if the allocation then needs
//! no more spills and leaves its regions clean (the driver of [`crate::pipeline_and_allocate`]).
//!
//! A function is allocated several times (steered pointers, rotated or hard-wired modify
//! registers, multiplier/ALU pairs: lib.rs `FnCompiler::allocate`), and every allocation runs
//! these trials again. What a trial builds depends only on the function, the candidates it
//! wants and the build state ([`crate::slpblock::build_state`], [`crate::slp::pooled_loops`]),
//! so inside one [`scope`] each SIMD form is built once and reused ([`Forms`]). A trial
//! allocation depends only on the code and the allocator settings ([`AllocKey`]), so each is
//! made once per scope, and the allocation without SIMD forms that trials are judged against
//! only when a trial needs it. All give the results a fresh computation gives, so the output
//! does not change (with a search seed every allocation is made, in order: the allocator draws
//! from the seed).

use crate::mir::{Class, MFunc, Reg, MI};
use crate::{regalloc, simd, slp, slpblock};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

mod probe;
use probe::Probe;

/// The candidates a SIMD form takes: every one the vectoriser forms, or the listed ones.
#[derive(Clone, Copy)]
enum Keep<'a> {
    All,
    Only(&'a [u32]),
}

/// A trial's result: the function with its SIMD forms, the spill slots its allocation adds
/// (`usize::MAX`: the allocation failed), and whether the allocated SIMD regions are clean
/// (simd::regions_clean) and the candidate the trial needs was applied.
type Alloc = (MFunc, usize, bool);

/// What a SIMD form is built from besides the function: the wanted candidates (sorted; `None`:
/// all), whether fusion is off, the build modes and the pooled loops.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct FormKey {
    base: usize,
    keep: Option<Vec<u32>>,
    no_fusion: bool,
    modes: Vec<(u32, u8)>,
    pooled: Vec<u32>,
    unhoisted: Vec<u32>,
}

/// A built SIMD form: the function, the candidates applied and the runs fused on the way.
#[derive(Clone)]
struct Form {
    mf: MFunc,
    applied: Vec<u32>,
    fused: BTreeSet<u32>,
}

/// What a trial allocation depends on: the code (its text) and the allocator settings
/// (regalloc::settings, the register regalloc::with_reserved keeps free; multiplier/ALU
/// pairing matters only for code with register preferences, regalloc `prefs_mergeable`) and
/// whether it is the final allocation's probe ([`with_final_probe`]).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct AllocKey {
    text: String,
    settings: (bool, Option<usize>, bool),
    shome: bool,
    reserved: Option<Reg>,
    pairing: bool,
    final_probe: bool,
    /// Constants recreated in SIMD regions (regalloc::without_region_remat).
    region_remat: bool,
    /// Straight-line pair preferences (crate::bundle::pair_prefs_on; [`piped`] only).
    pair_prefs: bool,
}

/// The SIMD forms built and the trial allocations made inside one [`scope`].
#[derive(Default)]
struct Forms {
    bases: Vec<String>,
    built: BTreeMap<FormKey, Form>,
    /// Trial allocations, each with whether no code it allocated would get an S-register home
    /// (then it is the allocation with homes on too).
    allocs: BTreeMap<AllocKey, (Probe, bool)>,
    /// Final allocations of scheduled code ([`piped`]), each with whether no code it allocated
    /// would get an S-register home.
    piped: BTreeMap<AllocKey, (crate::PipeAlloc, bool)>,
    /// Finished functions by their input and settings ([`finished`]).
    finished: BTreeMap<String, Result<MFunc, crate::Unsupported>>,
    /// Estimates of allocated functions by their code and settings ([`sized`]).
    sized: BTreeMap<String, u64>,
    /// Instructions held in `built` and key bytes in `allocs` (each bounded by [`MAX_HELD`]).
    held: (usize, usize),
    /// The results of [`spill_code`] by the code's text.
    costs: BTreeMap<String, Option<(bool, u64)>>,
}

/// Most instructions (or allocation key bytes, times 64) the forms of one scope hold; beyond
/// it new results are not kept.
const MAX_HELD: usize = 1 << 22;

thread_local! {
    /// The forms of the current [`scope`] (`None`: outside one, nothing is kept).
    static FORMS: RefCell<Option<Forms>> = const { RefCell::new(None) };
    /// The results [`keeping_results`] carries between scopes (`None`: outside it).
    static CARRY: RefCell<Option<Carried>> = const { RefCell::new(None) };
    /// Whether [`scope`] keeps anything (tests compare against a build without reuse).
    pub(crate) static REUSE: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
    /// Whether [`allocate`] judges a SIMD trial on the allocation `crate::pipe_alloc` makes.
    pub(crate) static FINAL_PROBE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-385
/// Runs `f` with the SIMD trials' probe allocations made as the final allocation makes them
/// (`crate::pipe_alloc` without pipelined loops: the SHARC+ list schedule and the
/// multiplier/ALU pairs before allocation), so that a region the final allocation would spill
/// into is not kept.
pub(crate) fn with_final_probe<T>(f: impl FnOnce() -> T) -> T {
    let old = FINAL_PROBE.with(|c| c.replace(true));
    let r = f();
    FINAL_PROBE.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-385
/// Whether the trials are judged on the final allocation ([`with_final_probe`]).
fn final_probe() -> bool {
    FINAL_PROBE.with(std::cell::Cell::get)
}

// TRLC-LINKS: REQ-TC-470, REQ-TC-471
/// `f` with the SIMD forms its trials build and the pairings of its runs kept for reuse (one
/// function's allocations); a nested scope shares the outer one's.
pub(crate) fn scope<T>(f: impl FnOnce() -> T) -> T {
    if !REUSE.with(std::cell::Cell::get) {
        return f();
    }
    let opened = FORMS.with(|c| {
        let mut c = c.borrow_mut();
        let open = c.is_none();
        if open {
            *c = Some(Forms::carried());
        }
        open
    });
    let out =
        slpblock::memo::scope(|| crate::sched::remembering(|| crate::postsched::memo::scope(f)));
    if opened {
        if let Some(forms) = FORMS.with(|c| c.borrow_mut().take()) {
            forms.carry();
        }
    }
    out
}

/// The results of a [`scope`] that hold in the next one of [`keeping_results`]: those keyed
/// by the code they were made from and every setting they depend on.
#[derive(Default)]
struct Carried {
    allocs: BTreeMap<AllocKey, (Probe, bool)>,
    piped: BTreeMap<AllocKey, (crate::PipeAlloc, bool)>,
    finished: BTreeMap<String, Result<MFunc, crate::Unsupported>>,
    sized: BTreeMap<String, u64>,
    held: usize,
}

impl Forms {
    // TRLC-LINKS: REQ-TC-470
    /// New forms with the results carried from the last scope ([`keeping_results`]).
    fn carried() -> Forms {
        let c = CARRY.with(|c| c.borrow_mut().as_mut().map(std::mem::take));
        let c = c.unwrap_or_default();
        Forms {
            allocs: c.allocs,
            piped: c.piped,
            finished: c.finished,
            sized: c.sized,
            held: (0, c.held),
            ..Forms::default()
        }
    }

    // TRLC-LINKS: REQ-TC-470
    /// Keeps the results of the closing scope for the next ([`keeping_results`]).
    fn carry(self) {
        CARRY.with(|c| {
            if let Some(c) = c.borrow_mut().as_mut() {
                *c = Carried {
                    allocs: self.allocs,
                    piped: self.piped,
                    finished: self.finished,
                    sized: self.sized,
                    held: self.held.1,
                };
            }
        });
    }
}

// TRLC-LINKS: REQ-TC-470, REQ-TC-175
/// `f` with the allocations, finished functions and estimates of one [`scope`] kept for the
/// next (crate::lib compiles a function in two region orders: the code both orders share is
/// allocated and finished once). The SIMD forms are not kept: the region order builds them.
/// `SHARC_CC_KEEP_RESULTS=0` keeps nothing.
pub(crate) fn keeping_results<T>(f: impl FnOnce() -> T) -> T {
    if !REUSE.with(std::cell::Cell::get)
        || std::env::var_os("SHARC_CC_KEEP_RESULTS").is_some_and(|v| v == "0")
    {
        return f();
    }
    let old = CARRY.with(|c| c.replace(Some(Carried::default())));
    let out = f();
    CARRY.with(|c| *c.borrow_mut() = old);
    out
}

/// One run of the SIMD trials of `base`: its index among the scope's functions and the spill
/// slots its allocation without SIMD forms adds (made when first needed).
struct Trials<'a> {
    base: &'a MFunc,
    id: Option<usize>,
    base_spills: std::cell::OnceCell<usize>,
    /// The weighted spill code of the function without SIMD forms ([`spill_code`]).
    base_cost: std::cell::OnceCell<Option<(bool, u64)>>,
    /// The pooled trial kept for its weighted spill code ([`pooled`]).
    cost_kept: std::cell::Cell<Option<u32>>,
}

impl<'a> Trials<'a> {
    // TRLC-LINKS: REQ-TC-470
    fn new(base: &'a MFunc) -> Trials<'a> {
        let id = FORMS.with(|c| {
            let mut c = c.borrow_mut();
            let forms = c.as_mut()?;
            let text = format!("{base:?}");
            let at = forms.bases.iter().position(|b| *b == text);
            Some(at.unwrap_or_else(|| {
                forms.bases.push(text);
                forms.bases.len() - 1
            }))
        });
        let t = Trials {
            base,
            id,
            base_spills: std::cell::OnceCell::new(),
            base_cost: std::cell::OnceCell::new(),
            cost_kept: std::cell::Cell::new(None),
        };
        // A seeded allocation draws from the seed: it is made first, as it always was.
        if crate::seed::active() || reporting() {
            t.base_spills();
        }
        t
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-470
    /// The spill slots the allocation of the function without SIMD forms adds.
    fn base_spills(&self) -> usize {
        *self
            .base_spills
            .get_or_init(|| vec_alloc(self, Keep::Only(&[]), None).1)
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-470
    /// The SIMD form of the candidates `keep` (built, or the scope's copy of the same build:
    /// the runs it fused are recorded again) and the candidates applied.
    fn form(&self, keep: Keep) -> (MFunc, Vec<u32>) {
        let Some(base) = self.id else {
            let f = build(self.base, keep);
            return (f.mf, f.applied);
        };
        let (no_fusion, modes) = slpblock::build_state();
        let key = FormKey {
            base,
            keep: wanted(keep),
            no_fusion,
            modes,
            pooled: slp::pooled_loops(),
            unhoisted: simd::unhoisted_loops(),
        };
        let hit = FORMS.with(|c| c.borrow().as_ref().and_then(|f| f.built.get(&key).cloned()));
        if let Some(f) = hit {
            slpblock::add_fused(&f.fused);
            return (f.mf, f.applied);
        }
        let f = build(self.base, keep);
        keep_form(key, &f);
        (f.mf, f.applied)
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-470, REQ-TC-471, REQ-TC-543, REQ-TC-557
/// The spill slots the allocation of `mf` adds and whether its SIMD regions are clean (made
/// once per [`AllocKey`] in a scope; with a search seed every time, the allocator draws from
/// it; a stopped final-allocation probe as probe::resume says).
fn allocation(mf: &MFunc) -> (usize, bool) {
    let open = FORMS.with(|c| c.borrow().is_some());
    if !open || crate::seed::active() {
        return allocate(mf).result();
    }
    let key = AllocKey {
        text: format!("{mf:?}"),
        settings: regalloc::settings(),
        shome: regalloc::shome_on(),
        reserved: regalloc::reserved(),
        pairing: crate::mfpair::pairing_on() && !mf.prefs.is_empty(),
        final_probe: final_probe(),
        region_remat: regalloc::region_remat(),
        pair_prefs: false,
    };
    let hit = FORMS.with(|c| {
        let c = c.borrow();
        let allocs = &c.as_ref()?.allocs;
        allocs.get(&key).map(|h| h.0).or_else(|| {
            // With homes on, the allocation without them where no code got a home.
            let off = AllocKey {
                shome: false,
                ..key.clone()
            };
            let h = key.shome.then(|| allocs.get(&off)).flatten()?;
            h.1.then_some(h.0)
        })
    });
    if let Some(Probe::Done(r)) = hit {
        return r;
    }
    let (r, homes) = regalloc::tracking_homes(|| match hit {
        Some(Probe::Stopped(b, s)) => probe::resume(mf, (b, s)).unwrap_or_else(|| allocate(mf)),
        _ => allocate(mf),
    });
    remember(key, (r, !homes));
    r.result()
}

// TRLC-LINKS: REQ-TC-470, REQ-TC-543, REQ-TC-557, REQ-TC-697
/// Keeps allocation result `r` (and whether no code it allocated would get an S-register
/// home, regalloc::tracking_homes) under `key` in the scope, while the keys hold less than 64
/// [`MAX_HELD`] bytes; not one that failed under a spill budget (regalloc::with_spill_budget),
/// which is no answer for a larger budget (and drops what `key` held): a stopped final probe is
/// kept as such (probe::resume).
fn remember(key: AllocKey, r: (Probe, bool)) {
    FORMS.with(|c| {
        let mut c = c.borrow_mut();
        let Some(forms) = c.as_mut() else { return };
        let failed = matches!(r.0, Probe::Done((usize::MAX, _)));
        if failed && regalloc::spill_budget().is_some() {
            forms.allocs.remove(&key);
            return;
        }
        if forms.allocs.contains_key(&key) {
            forms.allocs.insert(key, r);
        } else if forms.held.1 + key.text.len() <= 64 * MAX_HELD {
            forms.held.1 += key.text.len();
            forms.allocs.insert(key, r);
        }
    });
}

// TRLC-LINKS: REQ-TC-470, REQ-TC-697
/// `alloc(mf)`, the allocation of scheduled code (crate::pipe_alloc), made once per code and
/// allocator settings in a [`scope`] (as [`allocation`]'s trials: with homes on, the
/// allocation without them where no code got a home). Not kept: a failed allocation, one
/// under a spill budget, and any with a search seed (the allocator draws from it).
pub(crate) fn piped(
    mf: MFunc,
    alloc: impl FnOnce(MFunc) -> Result<crate::PipeAlloc, crate::Unsupported>,
) -> Result<crate::PipeAlloc, crate::Unsupported> {
    let open = FORMS.with(|c| c.borrow().is_some());
    if !open || crate::seed::active() || regalloc::spill_budget().is_some() {
        return alloc(mf);
    }
    let key = AllocKey {
        text: format!("{mf:?}"),
        settings: regalloc::settings(),
        shome: regalloc::shome_on(),
        reserved: regalloc::reserved(),
        pairing: crate::mfpair::pairing_on(),
        final_probe: false,
        region_remat: regalloc::region_remat(),
        pair_prefs: crate::bundle::pair_prefs_on(),
    };
    let hit = FORMS.with(|c| {
        let c = c.borrow();
        let piped = &c.as_ref()?.piped;
        piped.get(&key).map(|h| h.0.clone()).or_else(|| {
            let off = AllocKey {
                shome: false,
                ..key.clone()
            };
            let h = key.shome.then(|| piped.get(&off)).flatten()?;
            h.1.then(|| h.0.clone())
        })
    });
    if let Some(r) = hit {
        return Ok(r);
    }
    let (r, homes) = regalloc::tracking_homes(|| alloc(mf));
    let got = r?;
    FORMS.with(|c| {
        let mut c = c.borrow_mut();
        let Some(forms) = c.as_mut() else { return };
        if forms.held.1 + key.text.len() <= 64 * MAX_HELD {
            forms.held.1 += key.text.len();
            forms.piped.insert(key, (got.clone(), !homes));
        }
    });
    Ok(got)
}

// TRLC-LINKS: REQ-TC-470
/// `finish()`, the finishing passes of an allocated function (crate::finish_passes), made
/// once per `key` (the function, its registers and the settings the passes read) in a
/// [`scope`]: the stream variants and the runners-up of one function often finish the same
/// code (a stream mode that plans nothing, the same allocation reached twice).
pub(crate) fn finished(
    key: String,
    finish: impl FnOnce() -> Result<MFunc, crate::Unsupported>,
) -> Result<MFunc, crate::Unsupported> {
    let open = FORMS.with(|c| c.borrow().is_some());
    if !open || crate::seed::active() {
        return finish();
    }
    let hit = FORMS.with(|c| c.borrow().as_ref()?.finished.get(&key).cloned());
    if let Some(r) = hit {
        return r;
    }
    let r = finish();
    FORMS.with(|c| {
        let mut c = c.borrow_mut();
        let Some(forms) = c.as_mut() else { return };
        if forms.held.1 + key.len() <= 64 * MAX_HELD {
            forms.held.1 += key.len();
            forms.finished.insert(key, r.clone());
        }
    });
    r
}

// TRLC-LINKS: REQ-TC-470, REQ-TC-096
/// `size()`, an estimate of an allocated function (crate::weighted_size), made once per `key`
/// (the code and the settings the estimate reads) in a [`scope`]: [`finished`]'s choice of
/// early DAG writes and the variant choices estimate the same code again.
pub(crate) fn sized(key: String, size: impl FnOnce() -> u64) -> u64 {
    let open = FORMS.with(|c| c.borrow().is_some());
    if !open || crate::seed::active() {
        return size();
    }
    if let Some(v) = FORMS.with(|c| c.borrow().as_ref()?.sized.get(&key).copied()) {
        return v;
    }
    let v = size();
    FORMS.with(|c| {
        let mut c = c.borrow_mut();
        let Some(forms) = c.as_mut() else { return };
        if forms.held.1 + key.len() <= 64 * MAX_HELD {
            forms.held.1 += key.len();
            forms.sized.insert(key, v);
        }
    });
    v
}

// TRLC-LINKS: REQ-TC-470
/// The candidates of `keep` as a key: sorted, each once (`None`: all).
fn wanted(keep: Keep) -> Option<Vec<u32>> {
    match keep {
        Keep::All => None,
        Keep::Only(v) => Some(
            v.iter()
                .copied()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
        ),
    }
}

// TRLC-LINKS: REQ-TC-054
/// The SIMD form of `keep` built from `base`, with the runs fused on the way.
fn build(base: &MFunc, keep: Keep) -> Form {
    let mut mf = base.clone();
    let (applied, fused) = slpblock::recording_fused(|| match keep {
        Keep::All => simd::vectorize(&mut mf, &|_| true),
        Keep::Only(v) => simd::vectorize(&mut mf, &|x| v.contains(&x)),
    });
    Form { mf, applied, fused }
}

// TRLC-LINKS: REQ-TC-470
/// Keeps form `f` under `key` in the scope, while it holds fewer than [`MAX_HELD`]
/// instructions.
fn keep_form(key: FormKey, f: &Form) {
    FORMS.with(|c| {
        let mut c = c.borrow_mut();
        let Some(forms) = c.as_mut() else { return };
        if forms.held.0 + f.mf.insts.len() <= MAX_HELD {
            forms.held.0 += f.mf.insts.len();
            forms.built.insert(key, f.clone());
        }
    });
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-385, REQ-TC-543, REQ-TC-557
/// The spill slots a trial allocation of `mf` adds (`usize::MAX`: it failed) and whether
/// the allocated SIMD regions are clean; the final-allocation probe may stop over its budget
/// (probe::final_alloc).
fn allocate(mf: &MFunc) -> Probe {
    if final_probe() {
        return probe::final_alloc(mf);
    }
    let mut probe = mf.clone();
    let slots = probe.slots.len() + regalloc::remats();
    Probe::Done(match regalloc::allocate_dp(&mut probe) {
        Ok(_) => (
            probe.slots.len() + regalloc::remats() - slots,
            simd::regions_clean(&probe),
        ),
        Err(_) => (usize::MAX, false),
    })
}

// TRLC-LINKS: REQ-TC-149
/// Whether the trials report their allocations (`SHARC_CC_DUMP`, `SHARC_CC_SLP_DEBUG`).
fn reporting() -> bool {
    std::env::var_os("SHARC_CC_DUMP").is_some() || slp::debug_on()
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-470
/// The SIMD form of `keep`, the spill slots its allocation adds, and whether its regions are
/// clean and the candidate `need` was applied (a straight-line region that does not pay in
/// its build mode is not). A form without `need` is not allocated: it is never kept (it is
/// when the trials report why).
fn vec_alloc(t: &Trials, keep: Keep, need: Option<u32>) -> Alloc {
    let (mf, applied) = t.form(keep);
    let wanted = need.is_none_or(|l| applied.contains(&l));
    if !wanted && !reporting() {
        return (mf, 0, false);
    }
    if need.is_some() && cannot_fit(t, &mf) {
        return (mf, 1, false);
    }
    let (spills, ok) = allocation(&mf);
    (mf, spills, ok && wanted)
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-470, REQ-TC-471
/// A trial whose code must spill ([`must_spill`]) cannot fit a function that needs no spill
/// (not decided so with a search seed or while the trials report: they allocate every trial).
fn cannot_fit(t: &Trials, mf: &MFunc) -> bool {
    if reporting() || crate::seed::active() {
        return false;
    }
    let skip = must_spill(mf) && t.base_spills() == 0;
    if skip {
        check_must_spill(mf);
    }
    skip
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-470
/// Whether every allocation of `mf` adds a spill slot or a rematerialised constant (or
/// fails): at some instruction more data-register values are live than there are data
/// registers (regalloc::order). Liveness is the allocator's own (regalloc::segments, after
/// its exit-copy rewrite); values joined by copies count once (coalescing merges only those),
/// and instructions coalescing may remove are not counted at ([`removable`]). Two values live at one instruction
/// never share a register, and a value without one is spilled or split, which adds a slot
/// or a rematerialised constant.
fn must_spill(mf: &MFunc) -> bool {
    let mut code = mf.clone();
    crate::carried::sink_exit_copies(&mut code);
    regalloc::sunk_code(&mut code);
    let regs = regalloc::order(Class::R).len();
    let counted = |q: usize| code.insts.get(q / 2).is_some_and(|mi| !removable(mi));
    let live = group_pressure(&code);
    (0..live.len()).any(|q| live[q] > regs && counted(q))
}

// TRLC-LINKS: REQ-TC-470
/// The number of copy groups of data-register values ([`copy_groups`]) live at every position
/// of `code` (use of instruction i at 2i, definition at 2i + 1, as regalloc::segments).
fn group_pressure(code: &MFunc) -> Vec<usize> {
    let n = 2 * code.insts.len() + 2;
    let mut delta = vec![0i64; n + 1];
    for s in group_ranges(code).into_values() {
        for (a, b) in merged(s) {
            delta[a.min(n)] += 1;
            delta[(b + 1).min(n)] -= 1;
        }
    }
    let mut live = 0i64;
    delta[..n]
        .iter()
        .map(|d| {
            live += d;
            live.max(0) as usize
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-470
/// The live segments of each copy group of data-register values, by group.
fn group_ranges(code: &MFunc) -> BTreeMap<u32, Vec<(usize, usize)>> {
    let mut groups = copy_groups(code);
    let seg = regalloc::segments(code, &regalloc::cfg(code));
    let mut by_group: BTreeMap<u32, Vec<(usize, usize)>> = BTreeMap::new();
    for (r, s) in seg {
        if let Some(v) = data_value(code, r) {
            by_group.entry(groups.find(v)).or_default().extend(s);
        }
    }
    by_group
}

// TRLC-LINKS: REQ-TC-470
/// The virtual data-register values of `code` joined by the copies between them.
fn copy_groups(code: &MFunc) -> Groups {
    let mut groups = Groups::new(code.vclass.len());
    let copies = code.insts.iter().filter_map(|mi| match mi {
        MI::Mov(_, a, b) => Some((data_value(code, *a)?, data_value(code, *b)?)),
        _ => None,
    });
    for (a, b) in copies {
        groups.join(a, b);
    }
    groups
}

// TRLC-LINKS: REQ-TC-470
/// The number of `r` if it is a virtual data register.
fn data_value(code: &MFunc, r: Reg) -> Option<u32> {
    match r {
        Reg::V(v) if code.vclass[v as usize] == Class::R => Some(v),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-470
/// With `SHARC_CC_SLPTRIAL_CHECK` set: the allocation of `mf`, which [`must_spill`] says
/// spills, does (a test of the bound on real programs).
fn check_must_spill(mf: &MFunc) {
    if std::env::var_os("SHARC_CC_SLPTRIAL_CHECK").is_some() {
        let (spills, _) = allocate(mf).result();
        assert!(
            spills >= 1,
            "slptrial: {} allocated without a spill",
            mf.name
        );
    }
}

// TRLC-LINKS: REQ-TC-470
/// An instruction coalescing may turn into a self-copy and remove (regalloc::coalesce).
fn removable(mi: &MI) -> bool {
    matches!(mi, MI::Mov(..) | MI::MrCopy(..) | MI::Modify(_, _, 0))
}

// TRLC-LINKS: REQ-TC-470
/// Sorted, merged copies of inclusive ranges.
fn merged(mut s: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    s.sort_unstable();
    let mut out: Vec<(usize, usize)> = Vec::with_capacity(s.len());
    for x in s {
        match out.last_mut() {
            Some(l) if x.0 <= l.1 + 1 => l.1 = l.1.max(x.1),
            _ => out.push(x),
        }
    }
    out
}

/// Virtual registers joined by copies (union-find with path halving).
struct Groups(Vec<u32>);

impl Groups {
    // TRLC-LINKS: REQ-TC-470
    fn new(n: usize) -> Groups {
        Groups((0..n as u32).collect())
    }

    // TRLC-LINKS: REQ-TC-470
    fn find(&mut self, mut v: u32) -> u32 {
        while self.0[v as usize] != v {
            let up = self.0[self.0[v as usize] as usize];
            self.0[v as usize] = up;
            v = up;
        }
        v
    }

    // TRLC-LINKS: REQ-TC-470
    fn join(&mut self, a: u32, b: u32) {
        let (a, b) = (self.find(a), self.find(b));
        self.0[a.max(b) as usize] = a.min(b);
    }
}

// TRLC-LINKS: REQ-TC-054
/// The function with the SIMD loops that allocate without more spills than none, tried one
/// by one (in a seeded order, `-fsearch-seed`).
pub(crate) fn simd_trials(base: &MFunc, nosimd: bool) -> MFunc {
    let t = Trials::new(base);
    let key = share_on().then(|| decided_key(base, nosimd));
    if let Some(n) = key.and_then(|k| DECIDED.with(|c| c.borrow().get(&k).cloned())) {
        return decided_form(&t, &n);
    }
    let vcands = if nosimd {
        Vec::new()
    } else {
        simd_candidates(&t)
    };
    let mut vaccepted: Vec<u32> = Vec::new();
    let mut vbase = base.clone();
    // The estimated cost of `vbase` allocated, made when a trial needs it (pair spills).
    let mut vcost: Option<u64> = None;
    for l in crate::seed_rotate(vcands) {
        let mut trial = vaccepted.clone();
        trial.push(l);
        if let Some((mf, cost)) = simd_trial(&t, &trial, (&vbase, &mut vcost)) {
            vaccepted = trial;
            vbase = mf;
            vcost = cost;
        }
    }
    if let Some(k) = key {
        let decided = Decided {
            accepted: vaccepted,
            modes: slpblock::build_state().1,
            pooled: slp::pooled_loops(),
        };
        log_decided(k, &decided);
        DECIDED.with(|c| c.borrow_mut().insert(k, decided));
    }
    slp::clear_pooled();
    simd::clear_unhoisted();
    slpblock::clear_modes();
    vbase
}

/// The outcome of one run of the SIMD trials: the candidates kept, in order, and the build
/// modes and pooled loops they were kept with.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct Decided {
    accepted: Vec<u32>,
    modes: Vec<(u32, u8)>,
    pooled: Vec<u32>,
}

thread_local! {
    /// The SIMD trials decided in the function being compiled, by [`decided_key`].
    static DECIDED: RefCell<BTreeMap<u64, Decided>> = const { RefCell::new(BTreeMap::new()) };
    /// The trials this thread decided itself since [`logging_decided`] (`None`: not logged).
    static LOGGED: RefCell<Option<Vec<(u64, Decided)>>> = const { RefCell::new(None) };
}

/// The SIMD trials decided in a function, by [`decided_key`].
pub(crate) type DecidedMap = BTreeMap<u64, Decided>;

// TRLC-LINKS: REQ-TC-1392
/// The trials decided so far in the function being compiled on this thread.
pub(crate) fn decided() -> DecidedMap {
    DECIDED.with(|c| c.borrow().clone())
}

// TRLC-LINKS: REQ-TC-1392
/// Runs `f` (a function's other register order on a thread of its own, crate::orders) with
/// `known` as the trials decided so far; what it returned and the trials it decided itself,
/// in order.
pub(crate) fn logging_decided<T>(
    known: DecidedMap,
    f: impl FnOnce() -> T,
) -> (T, Vec<(u64, Decided)>) {
    DECIDED.with(|c| *c.borrow_mut() = known);
    LOGGED.with(|c| *c.borrow_mut() = Some(Vec::new()));
    let out = f();
    let logged = LOGGED.with(|c| c.borrow_mut().take()).unwrap_or_default();
    (out, logged)
}

// TRLC-LINKS: REQ-TC-1392
/// Notes trial `k` decided as `d` in the log of [`logging_decided`], when one is open.
fn log_decided(k: u64, d: &Decided) {
    LOGGED.with(|c| {
        if let Some(v) = c.borrow_mut().as_mut() {
            v.push((k, d.clone()));
        }
    });
}

// TRLC-LINKS: REQ-TC-1392
/// Whether every trial of `logged` is decided the same way, or not at all, on this thread.
pub(crate) fn decided_alike(logged: &[(u64, Decided)]) -> bool {
    DECIDED.with(|c| {
        let c = c.borrow();
        logged.iter().all(|(k, d)| c.get(k).is_none_or(|x| x == d))
    })
}

// TRLC-LINKS: REQ-TC-1392
/// Adds the trials of `logged` this thread has not decided (as if decided here after it).
pub(crate) fn add_decided(logged: Vec<(u64, Decided)>) {
    DECIDED.with(|c| {
        let mut c = c.borrow_mut();
        for (k, d) in logged {
            c.entry(k).or_insert(d);
        }
    });
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-470
/// What the SIMD trials of `base` are decided under: the function and whether the trials
/// are judged on the final allocation ([`with_final_probe`]), not the allocator settings of
/// the variant chain (steered, rotated, least-recently-freed order, S-register homes,
/// pairing): a variant is allocated with the SIMD loops its function's first trials kept.
/// The region order (crate::slpblock::without_press) counts unless the function's choices
/// are replayed (crate::replaying, large functions): then both orders take the first's.
fn decided_key(base: &MFunc, nosimd: bool) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    format!("{base:?}").hash(&mut h);
    let press = slpblock::press_on() || crate::replaying();
    (final_probe(), nosimd, press).hash(&mut h);
    h.finish()
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-470
/// The SIMD form the decided trials `n` kept, built in the current region order without
/// allocating the trials again.
fn decided_form(t: &Trials, n: &Decided) -> MFunc {
    for &(id, m) in &n.modes {
        slpblock::set_mode(id, m);
    }
    for &l in &n.pooled {
        slp::set_pooled(l, true);
    }
    let vbase = if n.accepted.is_empty() {
        t.base.clone()
    } else {
        t.form(Keep::Only(&n.accepted)).0
    };
    slp::clear_pooled();
    slpblock::clear_modes();
    vbase
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-470
/// Whether the SIMD trials are decided once per function ([`decided_key`];
/// `SHARC_CC_TRIAL_SHARE=0`: for every allocator setting and region order again).
fn share_on() -> bool {
    std::env::var_os("SHARC_CC_TRIAL_SHARE").is_none_or(|v| v != "0")
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-470
/// Forgets the decided SIMD trials (a new function).
pub(crate) fn clear_decided() {
    DECIDED.with(|c| c.borrow_mut().clear());
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-356
/// The SIMD candidates of `base`: every loop and region the vectoriser forms, and the regions
/// of runs whose lane work an earlier run takes ([`slpblock::without_fusion`]), so that they
/// are still tried when the earlier run's region is kept without that work.
fn simd_candidates(t: &Trials) -> Vec<u32> {
    let mut out = t.form(Keep::All).1;
    let apart = slpblock::without_fusion(|| t.form(Keep::All).1);
    for l in apart {
        if !out.contains(&l) {
            out.push(l);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-147, REQ-TC-543
/// The SIMD trial `trial` (its last loop new) if it allocates cleanly without more spills
/// than the function without SIMD forms; a lane-paired loop that does not is tried again with
/// its invariants re-loaded from a pool (slp::set_pooled) instead of held in registers.
fn simd_trial(
    t: &Trials,
    trial: &[u32],
    (vbase, vcost): (&MFunc, &mut Option<u64>),
) -> Option<(MFunc, Option<u64>)> {
    let l = *trial.last()?;
    let fits = |r: &Alloc| r.2 && r.1 <= t.base_spills();
    let r = regalloc::with_spill_budget(budget(t), || trial_alloc(t, trial, &fits))?;
    report(t, l, &r);
    if fits(&r) || t.cost_kept.get() == Some(l) {
        return Some((r.0, None));
    }
    if let Some(c) = pays_with_pair_spills(t, &r, (vbase, vcost)) {
        if slp::debug_on() {
            eprintln!(
                "simd {} loop {}: kept with pair spills ({} > {})",
                t.base.name,
                l,
                r.1,
                t.base_spills()
            );
        }
        return Some((r.0, Some(c)));
    }
    if slp::debug_on() {
        let why = simd_drop_reason(r.2, r.1, t.base_spills());
        eprintln!("simd {} loop {}: dropped: {}", t.base.name, l, why);
    }
    None
}

// TRLC-LINKS: REQ-TC-543
/// The spill budget of a trial's allocations (regalloc::with_spill_budget): the spills of the
/// function without SIMD forms, since a trial with more is not kept whatever it spills. None
/// while the trials report their spill counts or a search seed draws from the allocations.
fn budget(t: &Trials) -> Option<usize> {
    let b = t.base_spills() + pair_spill_slack();
    (!reporting() && !crate::seed::active()).then_some(b)
}

// TRLC-LINKS: REQ-TC-385
/// The spill slots a trial with pair spills (crate::pairspill) may add over the function
/// without SIMD forms and still be judged by its estimated cost (`SHARC_CC_PAIRSPILL_SLACK`,
/// measurements: no bench gained, and each judged trial costs two more allocations); 0 when
/// pair spills are off or the knob is unset.
fn pair_spill_slack() -> usize {
    if !crate::pairspill::enabled() {
        return 0;
    }
    std::env::var("SHARC_CC_PAIRSPILL_SLACK")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-385, REQ-TC-543
/// With pair spills on (crate::pairspill): the estimated cost of trial allocation `r`
/// (allocated, lib.rs `weighted_size`) when its regions are clean, it adds at most
/// [`pair_spill_slack`] spill slots more than the function without SIMD forms, and its
/// estimate is below that of the forms kept so far (`vbase`, its estimate cached in `vcost`).
fn pays_with_pair_spills(
    t: &Trials,
    r: &Alloc,
    (vbase, vcost): (&MFunc, &mut Option<u64>),
) -> Option<u64> {
    let slack = pair_spill_slack();
    if slack == 0 || !r.2 || r.1 > t.base_spills() + slack {
        return None;
    }
    let cost = |mf: &MFunc| {
        let mut m = mf.clone();
        regalloc::allocate_dp(&mut m).ok()?;
        Some(crate::weighted_size(&m))
    };
    let old = match *vcost {
        Some(c) => c,
        None => {
            let c = cost(vbase)?;
            *vcost = Some(c);
            c
        }
    };
    let new = cost(&r.0)?;
    if slp::debug_on() {
        eprintln!("simd {}: pair-spill trial cost {new} vs {old}", t.base.name);
    }
    // `SHARC_CC_PAIRSPILL_FORCE=1`: kept whatever the estimate (measurements).
    let force = std::env::var_os("SHARC_CC_PAIRSPILL_FORCE").is_some();
    (new < old || force).then_some(new)
}

// TRLC-LINKS: REQ-TC-147, REQ-TC-175
/// The allocation of trial `trial` in its first build that fits (a region in its other build
/// modes, a loop with pooled invariants), else in its first build.
fn trial_alloc(t: &Trials, trial: &[u32], fits: &dyn Fn(&Alloc) -> bool) -> Option<Alloc> {
    let l = *trial.last()?;
    let r = vec_alloc(t, Keep::Only(trial), Some(l));
    if fits(&r) {
        return Some(r);
    }
    let other = if l & slpblock::REGION != 0 {
        region_modes(t, trial, fits)
    } else {
        loop_modes(t, trial, (fits, &r.0))
    };
    Some(other.unwrap_or(r))
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-147
/// The allocation of trial `trial` whose last element is a paired loop (form `first` in the
/// default mode did not fit), in the first other build mode that fits: invariants pooled, then
/// for a loop with a SIMD division fix-up its tests kept in place (simd::set_unhoisted), with
/// and without the pool. The loop is left in the default mode when none does.
fn loop_modes(
    t: &Trials,
    trial: &[u32],
    (fits, first): (&dyn Fn(&Alloc) -> bool, &MFunc),
) -> Option<Alloc> {
    let l = *trial.last()?;
    let pool = std::env::var_os("SHARC_CC_NOPOOL").is_none();
    if let Some(r) = pool.then(|| pooled(t, trial, fits)).flatten() {
        return Some(r);
    }
    if !simd::has_lanes_fixup(first) {
        return None;
    }
    simd::set_unhoisted(l, true);
    let r = vec_alloc(t, Keep::Only(trial), Some(l));
    if fits(&r) {
        return Some(r);
    }
    if spill_code_pays(t, trial) {
        t.cost_kept.set(Some(l));
        return Some((r.0, r.1, true));
    }
    let r = pool.then(|| pooled(t, trial, fits)).flatten();
    if r.is_none() {
        simd::set_unhoisted(l, false);
    }
    r
}

// TRLC-LINKS: REQ-TC-149
/// The trial allocation of candidate `l` (`SHARC_CC_DUMP`).
fn report(t: &Trials, l: u32, r: &Alloc) {
    if std::env::var_os("SHARC_CC_DUMP").is_some() {
        eprintln!(
            "simd loop {}: clean {}, spills {} (base {})",
            l,
            r.2,
            r.1,
            t.base_spills()
        );
    }
}

// TRLC-LINKS: REQ-TC-147
/// The allocation of trial `trial` whose last loop is lane-paired with its invariants pooled
/// (slp::set_pooled), if it fits; pool mode is left off when it does not.
fn pooled(t: &Trials, trial: &[u32], fits: &dyn Fn(&Alloc) -> bool) -> Option<Alloc> {
    let l = *trial.last()?;
    slp::set_pooled(l, true);
    let r = vec_alloc(t, Keep::Only(trial), Some(l));
    if fits(&r) {
        return Some(r);
    }
    if spill_code_pays(t, trial) {
        t.cost_kept.set(Some(l));
        let (mf, spills, _) = r;
        return Some((mf, spills, true));
    }
    slp::set_pooled(l, false);
    None
}

// TRLC-LINKS: REQ-TC-147
/// Whether the pooled trial `trial` (its form built, pool mode on) allocates with clean SIMD
/// regions and no more weighted spill code ([`spill_code`]) than the function without SIMD
/// forms: it adds spill slots or rematerialised constants only where they run less often
/// than those it removes from the loop (the slot count does not weigh them). Not with a
/// search seed (the allocator draws from it).
fn spill_code_pays(t: &Trials, trial: &[u32]) -> bool {
    if crate::seed::active() {
        return false;
    }
    let Some((true, cost)) = spill_code(&t.form(Keep::Only(trial)).0) else {
        return false;
    };
    let base = t
        .base_cost
        .get_or_init(|| spill_code(&t.form(Keep::Only(&[])).0));
    base.is_some_and(|(_, b)| cost <= b)
}

// TRLC-LINKS: REQ-TC-147
/// An allocation of `mf` without a spill budget: whether its SIMD regions are clean and its
/// weighted spill code (regalloc::spill_cost: inserted instructions by estimated executions);
/// `None` if it fails. Kept in the scope's memo by the code's text.
fn spill_code(mf: &MFunc) -> Option<(bool, u64)> {
    let key = format!("{mf:?}");
    if let Some(hit) = FORMS.with(|c| c.borrow().as_ref().and_then(|f| f.costs.get(&key).copied()))
    {
        return hit;
    }
    let mut probe = mf.clone();
    let c0 = regalloc::spill_cost();
    let got = regalloc::with_spill_budget(None, || regalloc::allocate_dp(&mut probe))
        .ok()
        .map(|_| (simd::regions_clean(&probe), regalloc::spill_cost() - c0));
    FORMS.with(|c| {
        if let Some(f) = c.borrow_mut().as_mut() {
            f.costs.insert(key, got);
        }
    });
    got
}

// TRLC-LINKS: REQ-TC-175
/// The allocation of trial `trial` whose last element is a straight-line region, in the first
/// of its other build modes that fits (slpblock::set_mode: without fusion if its run took a
/// later run's lane work, split into parts, isolated, isolated and split); the region is left
/// in mode 0 when none does.
fn region_modes(t: &Trials, trial: &[u32], fits: &dyn Fn(&Alloc) -> bool) -> Option<Alloc> {
    let l = *trial.last()?;
    // A run that took a later run's lane work is first tried without it.
    let fused = slpblock::fused(l);
    let modes = [
        slpblock::NOFUSE,
        slpblock::SPLIT,
        slpblock::ISOLATED,
        slpblock::ISOLATED | slpblock::SPLIT,
    ];
    for m in modes
        .into_iter()
        .filter(|m| fused || *m != slpblock::NOFUSE)
    {
        slpblock::set_mode(l, m);
        let r = vec_alloc(t, Keep::Only(trial), Some(l));
        if fits(&r) {
            return Some(r);
        }
    }
    slpblock::set_mode(l, 0);
    None
}

// TRLC-LINKS: REQ-TC-149
/// Why a SIMD trial allocation is not kept (`SHARC_CC_SLP_DEBUG`).
fn simd_drop_reason(clean: bool, spills: usize, base: usize) -> String {
    if spills == usize::MAX {
        "allocation of the paired body failed (register pressure)".into()
    } else if !clean {
        "allocation put stack accesses or unsupported code into the SIMD region".into()
    } else {
        format!("more spills than without it ({spills} > {base})")
    }
}

#[cfg(test)]
mod tests {
    use crate::driver::{to_asm, Opts};

    /// Two isomorphic band updates on interleaved state (a straight-line region) and a loop
    /// whose iterations pair (a SIMD loop), in a function with modify registers (several
    /// allocation variants).
    const SRC: &str = r#"
float st[8], x[64], y[64];
void bands(float *s, float g)
{
    float a = s[0] * g + s[2], b = s[1] * g + s[3];
    float c = a * s[4] - s[6], d = b * s[5] - s[7];
    s[0] = a; s[1] = b; s[2] = c; s[3] = d;
    s[4] = c * 0.5f + a; s[5] = d * 0.5f + b;
}
void scale(float *o, const float *in, float k, int n)
{
    for (int i = 0; i < n; i++) o[i] = in[i] * k + in[i];
}
int main(void) { bands(st, 0.25f); scale(y, x, 0.5f, 64); return 0; }
"#;

    // TRLC-LINKS: REQ-TC-470
    /// The assembly of [`SRC`] with `o`, with or without reuse.
    fn asm(o: &Opts, reuse: bool) -> String {
        let was = super::REUSE.with(|c| c.replace(reuse));
        let out = to_asm(SRC, "trial.c", o);
        super::REUSE.with(|c| c.set(was));
        out.unwrap()
    }

    use crate::mir::{Addr, Class, Imm, MFunc, Reg, MI};

    // TRLC-LINKS: REQ-TC-470
    /// `n` data-register constants all live at once (stored after the last is set), the last
    /// `copies` of them copies of the first.
    fn pressure(n: u32, copies: u32) -> MFunc {
        let mut mf = MFunc::default();
        let p = mf.vreg(Class::I1);
        let vals: Vec<Reg> = (0..n).map(|_| mf.vreg(Class::R)).collect();
        mf.insts.push(MI::Li(p, Imm::Num(0)));
        for (k, v) in vals.iter().enumerate() {
            let copy = k as u32 >= n - copies;
            mf.insts.push(if copy {
                MI::Mov(None, *v, vals[0])
            } else {
                MI::Li(*v, Imm::Num(k as u32))
            });
        }
        // The first value is stored last: its life holds its copies' (they may merge).
        for (k, v) in vals.iter().enumerate().rev() {
            mf.insts.push(MI::St(*v, false, Addr::Off(p, k as i32)));
        }
        mf
    }

    // TRLC-LINKS: REQ-TC-470
    #[test]
    fn more_live_values_than_data_registers_must_spill() {
        assert!(super::must_spill(&pressure(17, 0)));
        assert!(!super::must_spill(&pressure(16, 0)));
        // A copy may share its source's register: 18 values, two of them copies, fit.
        assert!(!super::must_spill(&pressure(18, 2)));
        for (n, copies) in [(17, 0), (16, 0), (18, 2)] {
            let mut mf = pressure(n, copies);
            let slots = mf.slots.len() + crate::regalloc::remats();
            let spilled = crate::regalloc::allocate_dp(&mut mf)
                .map_or(true, |_| mf.slots.len() + crate::regalloc::remats() > slots);
            // The bound never claims a spill the allocator does not make.
            assert!(
                spilled || !super::must_spill(&pressure(n, copies)),
                "{n} values"
            );
        }
    }

    // TRLC-LINKS: REQ-TC-470
    #[test]
    fn reuse_gives_the_same_assembly() {
        for o in [
            Opts::default(),
            Opts {
                fast_math: true,
                ..Default::default()
            },
            Opts {
                opt_size: true,
                ..Default::default()
            },
        ] {
            assert_eq!(asm(&o, true), asm(&o, false));
        }
    }
}
