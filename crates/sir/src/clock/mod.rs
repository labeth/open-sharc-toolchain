// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Clocking: guarded sample bodies from a lifted equation system
//! (docs/design/clocking.md, ADR-TC-CLOCK).
//!
//! The body of an event-driven sample loop is lifted to equations ([`lift`]), its state
//! words are classified by rate ([`rates`]), a superset guard and the hot-path values are
//! planned ([`plan`]) and the loop is rewritten ([`emit`]): a hot block computes the
//! every-sample values and the guard; when the guard is false the hot values are stored,
//! otherwise the original body runs. Outputs and state are bit-identical.
//!
//! The pass is on by default (`SIR_CLOCK=0` takes it out of the pipeline, [`pipeline`]; every
//! setting and its default is in [`settings`], docs/design/clocking.md 4.25, 4.34): a
//! qualifying loop is bound to a
//! synthesised kernel when a kernel maker is registered ([`set_kernel_maker`], `sharc-cc`
//! registers one) and the maker gives one ([`bind`], section 4.7 of the design); every
//! other loop stays as it is. A function that is `wcet_safe` (`sharc-cc -fwcet-safe`) or
//! optimised for size is never clocked ([`enabled_for`]). `SIR_CLOCK=1` with
//! `SIR_CLOCK_KERNEL=0` gives the guarded body of [`clock_loops`] instead of a
//! kernel (slower than the plain loop on today's backend, a measuring aid).
//! `SIR_CLOCK_TRACE=1` reports what each loop was classified as. `SIR_CLOCK_FIRE=1` makes
//! the kernel's guard fire on every iteration (the factory WCET). The fast fire path
//! (`SIR_CLOCK_FAST_FIRE`) cuts the cost of a guard fire by building an equation-driven
//! exact iteration with shadow elimination, per-component guarded groups,
//! mode-product short-circuiting, a store-as-you-go table refill with sentinel-gated
//! flip-test skipping, and a minimal guard shim. Lazy counters (`SIR_CLOCK_LAZY`) move
//! counter deadlines out of the hot body into a carried segment budget, drop hot
//! load/add/store of lazy counters and per-sample stores of lazy latches, and commit them
//! from `elapsed` at fires and call exit.

mod bind;
mod deadline;
mod dnf;
mod emit;
mod expr;
mod fire;
mod fold;
mod freeze;
mod hoist;
mod kdesc;
mod lanes;
mod lazy;
mod lift;
mod modes;
mod plan;
mod rates;
mod resident;
mod residual;
pub mod settings;
mod split;
mod table;

pub use bind::{Added, Bound, Maker, Request, TableWord};
pub use deadline::{
    obligation as deadline_obligation, CmpKind as DeadlineCmp, ALL_KINDS as DEADLINE_KINDS,
};
pub use fire::{
    assoc_or_obligation, comm_obligation, one_mul_obligation, select_nest_comm_obligation,
    zero_absorb_obligation, zero_id_obligation, COMM_OPS, SELECT_COMM_TYS, ZERO_ABSORB_OPS,
    ZERO_ID_OPS,
};
pub use fold::{
    deadline_obligation as fold_deadline_obligation,
    deadline_only_obligation as fold_deadline_only_obligation, obligation as fold_obligation, Fold,
};
pub use kdesc::{Buses, KernelDesc, Options as KernelOptions, Place, Pointer, Ref, Touched};
pub use lanes::LaneReport;
pub use lazy::{
    budget_min_obligation, budget_sub_obligation, counter_step_obligation, epoch_sub_obligation,
    horizon_step_obligation, latch_obligation, LATCH_KINDS,
};
pub use modes::drop_obligation_of as mode_drop_obligation;
pub use resident::{mark_inits, survey, survey_of, watch_test_obligation, PmRoom, Survey, Writes};
pub use residual::ResidualReport;
pub use table::{set_asker, set_prover, Prover};

use crate::ir::*;
use crate::loopcopy::innermost_loops;
use rates::{Rate, Rates};

/// Fewest assumptions (held words, counters) that make the rewrite worth its guard.
const ASSUMED_MIN: usize = 2;

// TRLC-LINKS: REQ-TC-793, REQ-TC-943
/// Whether the pipeline runs the pass (`SIR_CLOCK`, on by default since the flip, 4.34).
pub fn enabled() -> bool {
    settings::on("SIR_CLOCK")
}

// TRLC-LINKS: REQ-TC-945
/// Whether the pipeline clocks the loops of `f`: the pass is on and `f` may be clocked
/// ([`FuncAttrs::clock`]: neither `wcet_safe` nor optimised for size, whatever the
/// settings say).
pub fn enabled_for(f: &Function) -> bool {
    enabled() && f.attrs.clock()
}

// TRLC-LINKS: REQ-TC-945, REQ-TC-948
/// Whether the pipeline may clock a loop of module `m` ([`enabled_for`] one of its
/// functions): only then does a driver prepare the module for it ([`survey`]).
pub fn wanted(m: &Module) -> bool {
    m.funcs.iter().any(enabled_for)
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-943
/// Whether the pipeline binds clocked loops to kernels (`SIR_CLOCK_KERNEL`, with
/// `SIR_CLOCK`; both on by default since the flip, 4.34).
pub fn kernel_enabled() -> bool {
    enabled() && settings::on("SIR_CLOCK_KERNEL")
}

/// A kernel maker the pipeline can call.
pub type KernelMaker = fn(&Request) -> Result<Bound, String>;

static MAKER: std::sync::OnceLock<KernelMaker> = std::sync::OnceLock::new();

/// What a driver does with a kernel request before it comes (docs/design/ksyn.md 5.13): make
/// its search ready to run ahead, and stop the searches ahead no request took.
pub type KernelPrefetch = (fn(&Request), fn());

static PREFETCH: std::sync::OnceLock<KernelPrefetch> = std::sync::OnceLock::new();

// TRLC-LINKS: REQ-TC-1382
/// Registers the driver's kernel prefetch (once per process; later calls are ignored): the
/// pipeline hands it a loop's quiet kernel request before it searches the loop's first kernel.
pub fn set_kernel_prefetch(p: KernelPrefetch) {
    let _ = PREFETCH.set(p);
}

thread_local! {
    /// What the loops bound on this thread added, until the driver takes it.
    static ADDED: std::cell::RefCell<Added> = std::cell::RefCell::new(Added::default());
    /// The kernels (their symbols) a driver's gain decision refused, by [`with_refused`].
    static REFUSED: std::cell::RefCell<std::collections::BTreeSet<String>> =
        const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
}

// TRLC-LINKS: REQ-TC-949
/// Runs `f` with the loops whose kernels are named in `kernels` (their symbols, as
/// [`Bound::kernel`] gives them) kept as they are, without a search: a driver's compile
/// after its gain decision refused them (sharc-cc `clockgain`).
pub fn with_refused<T>(kernels: std::collections::BTreeSet<String>, f: impl FnOnce() -> T) -> T {
    let prev = REFUSED.with(|r| r.replace(kernels));
    struct Back(Option<std::collections::BTreeSet<String>>);
    impl Drop for Back {
        // TRLC-LINKS: REQ-TC-949
        fn drop(&mut self) {
            let prev = self.0.take().unwrap_or_default();
            REFUSED.with(|r| r.replace(prev));
        }
    }
    let _back = Back(Some(prev));
    f()
}

// TRLC-LINKS: REQ-TC-949
/// Whether the kernel with base name `kernel` (without its underscore) was refused
/// ([`with_refused`]).
fn refused(kernel: &str) -> bool {
    REFUSED.with(|r| r.borrow().contains(&format!("_{kernel}")))
}

// TRLC-LINKS: REQ-TC-834
/// Registers the kernel maker of the pipeline (once per process; later calls are ignored).
pub fn set_kernel_maker(m: KernelMaker) {
    let _ = MAKER.set(m);
}

// TRLC-LINKS: REQ-TC-834
/// What the loops the pipeline bound on this thread add to their module (functions that
/// still have to be optimised, globals, externals, assembly); the list is emptied.
pub fn take_added() -> Added {
    ADDED.with(|a| a.take())
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-834
/// Binds every innermost loop of `f` that clocks and gets a kernel from `make`, with
/// the guard as `how` says; what the module of `f` gets. A loop without a kernel is
/// unchanged.
pub fn bind_kernels(f: &mut Function, how: Guard, make: &mut Maker) -> Added {
    let mut added = Added::default();
    for l in innermost_loops(f) {
        match bind_loop(f, &l, (how, make)) {
            Ok(a) => added.extend(a),
            Err(why) => trace(f, l.header, &format!("no kernel: {why}")),
        }
    }
    added
}

/// The guard of a bound kernel.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Guard {
    /// It fires on every iteration (the worst case; for measuring and for tests).
    pub fire: bool,
    /// It is an exit before the hot stores and its routine runs the whole exact iteration
    /// (clocking.md 4.7); else a call after them, whose routine runs the rest (4.8).
    pub exit: bool,
    /// `Some`: whether the rows of an active mode are forced instead of tested (4.9),
    /// whatever the settings say (`SIR_CLOCK_FORCE`).
    pub force: Option<bool>,
    /// `Some`: whether the levels among those rows are frozen instead of forced (4.14),
    /// whatever the settings say (`SIR_CLOCK_FREEZE`).
    pub freeze: Option<bool>,
    /// `Some`: whether the instance words of the hot path are a record the engine lays
    /// out in the kernel's instance (clocking.md 4.17; only where that instance is in the
    /// reserve of the program's), whatever the settings say (`SIR_CLOCK_RECORD`).
    pub record: Option<bool>,
    /// `Some(true)`: the record and the tables of a kernel whose instance may have a part
    /// in program memory (clocking.md 4.18) are put on the PM bus, not on the bus the
    /// engine chooses (a setting for tests and measurements; `SIR_CLOCK_PM=1`).
    pub pm: Option<bool>,
    /// `Some`: whether values that change at edges only are computed there and frozen
    /// latches are carried words (clocking.md 4.19), whatever the settings say
    /// (`SIR_CLOCK_HOIST`).
    pub hoist: Option<bool>,
    /// `Some`: whether qualifying counter flip tests become one integer deadline test
    /// (clocking.md 4.20), whatever the settings say (`SIR_CLOCK_DEADLINE`).
    pub deadline: Option<bool>,
    /// `Some`: whether the fast-fire exact iteration, table refill and guard shim are
    /// used, whatever the settings say (`SIR_CLOCK_FAST_FIRE`).
    pub fast_fire: Option<bool>,
    /// `Some`: whether sliced fast-fire (static guarded table refill, incremental epoch
    /// segment budget, no-event bypass, and per-lane level slicing) is used together with
    /// `fast_fire`, whatever the environment says (`SIR_CLOCK_SLICE=1`, off by default).
    pub slice: Option<bool>,
    /// `Some`: whether lazy counters, lazy latches and carried segment budgets are used
    /// (clocking.md 4.22), whatever the settings say (`SIR_CLOCK_LAZY`).
    pub lazy: Option<bool>,
}

impl Guard {
    // TRLC-LINKS: REQ-TC-943
    /// The pass's first form, whatever the settings say: a call guard that does not always
    /// fire, no rows forced, no levels frozen, no record, no hoisting, no deadlines, no
    /// lazy words, no sliced fires, the copy of the blocks as the exact iteration (tests of one stage start
    /// from it, so they do not depend on the defaults of [`settings`]).
    pub const fn plain() -> Guard {
        Guard {
            fire: false,
            exit: false,
            force: Some(false),
            freeze: Some(false),
            record: Some(false),
            pm: Some(false),
            hoist: Some(false),
            deadline: Some(false),
            fast_fire: Some(false),
            slice: Some(false),
            lazy: Some(false),
        }
    }
}

// TRLC-LINKS: REQ-TC-951
/// Whether the fast-fire mechanism is enabled ([`Guard::fast_fire`], `SIR_CLOCK_FAST_FIRE`).
fn fast_fire_on(how: &Guard) -> bool {
    how.fast_fire
        .unwrap_or_else(|| settings::on("SIR_CLOCK_FAST_FIRE"))
}

// TRLC-LINKS: REQ-TC-957
/// Whether the sliced fast-fire mechanism is enabled ([`Guard::slice`], `SIR_CLOCK_SLICE`).
fn slice_on(how: &Guard) -> bool {
    how.slice.unwrap_or_else(|| settings::on("SIR_CLOCK_SLICE"))
}

// TRLC-LINKS: REQ-TC-931
/// The buses the description of a loop in `f` lets the engine use for the kernel's
/// instance: either bus where the instance may have a part in program memory (a front
/// end's reserve there, clocking.md 4.18), else DM for the record.
fn buses(f: &Function, how: &Guard) -> Buses {
    let pm = how.pm.unwrap_or_else(|| settings::on("SIR_CLOCK_PM"));
    match (resident::pm_room(f).is_some(), pm) {
        (false, _) => Buses::Dm,
        (true, false) => Buses::Either,
        (true, true) => Buses::Pm,
    }
}

// TRLC-LINKS: REQ-TC-900
/// Whether the description of a loop in `f` takes the record form ([`Guard::record`]).
fn record_form(f: &Function, how: &Guard) -> bool {
    let asked = how
        .record
        .unwrap_or_else(|| settings::on("SIR_CLOCK_RECORD"));
    asked && resident::room(f).is_some()
}

type Bind<'a, 'm> = (Guard, &'a mut Maker<'m>);

// TRLC-LINKS: REQ-TC-833, REQ-TC-933
/// One loop of [`bind_kernels`].
fn bind_loop(f: &mut Function, l: &crate::loopcopy::Loop, how: Bind) -> Result<Added, String> {
    let lf = lift::lift(f, l).ok_or("the body does not lift")?;
    let mut rates = Rates::new(f, &lf);
    let head = &f.blocks[l.header];
    let defs = head.insts.iter().filter_map(|i| i.result);
    let carried = head.params.iter().copied().chain(defs).collect();
    let plan = under(&how.0, || plan::plan(&mut rates, &carried));
    let plan = plan.filter(|p| p.assumed >= ASSUMED_MIN);
    let plan = plan.ok_or("nothing to assume")?;
    bind_planned(f, (&lf, &plan), how)
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-1050, REQ-TC-1053, REQ-TC-1057
/// Binds the planned loop of `lf`: to the plan's kernel, and with `SIR_CLOCK_MODES=1` also
/// to the kernel of its quiet plan, which runs while the modes are off at a call's entry
/// (clocking.md 4.33; without one the loop keeps the plan's kernel alone). With
/// `SIR_CLOCK_MODES=2` the quiet plan's kernel alone.
fn bind_planned(
    f: &mut Function,
    (lf, plan): (&lift::Lifted, &plan::Plan),
    (how, make): Bind,
) -> Result<Added, String> {
    let names = bind::Names::of(f, lf.l.header);
    let modes = modes::setting();
    if modes == 2 {
        let q = modes::quiet(plan)?;
        return bind_kernel(f, (lf, &q.plan, &names, None), (how, &mut *make));
    }
    let quiet = (modes == 1).then(|| modes::quiet(plan));
    let leave = settings::on("SIR_CLOCK_LEAVE") && matches!(quiet, Some(Ok(_)));
    let (lf, resume) = match leave {
        true => resume_block(f, lf),
        false => (lf.clone(), None),
    };
    let lf = &lf;
    let _ahead = match &quiet {
        Some(Ok(q)) => prefetch_quiet(f, (lf, q, &names, resume), &how),
        _ => None,
    };
    let enter = f.blocks[lf.l.pre].term.clone();
    let before = f.blocks.len();
    let mut added = bind_kernel(f, (lf, plan, &names, None), (how, &mut *make))?;
    let Some(quiet) = quiet else {
        return Ok(added);
    };
    let note = match quiet {
        Ok(q) => {
            let first = (enter, before, resume);
            bind_quiet(f, (lf, &q, &names), (first, &mut added, (how, make)))
        }
        Err(why) => format!("one kernel: {why}"),
    };
    trace(f, lf.l.header, &note);
    Ok(added)
}

/// Stops the searches ahead of a loop when its binding ends ([`KernelPrefetch`]).
struct Ahead(fn());

impl Drop for Ahead {
    // TRLC-LINKS: REQ-TC-1382
    fn drop(&mut self) {
        (self.0)();
    }
}

// TRLC-LINKS: REQ-TC-1382
/// Hands the driver's prefetch ([`set_kernel_prefetch`]) the request of the quiet kernel `q`
/// of the loop of `lf` as its binding will ask for it after the first kernel's (its
/// description from the function as it is now, before the first binding); what stops the
/// searches ahead when dropped. Nothing when no prefetch is registered, the gain decision
/// refused the quiet kernel, or its description fails.
fn prefetch_quiet(
    f: &Function,
    (lf, q, names, resume): (&lift::Lifted, &modes::Quiet, &bind::Names, Option<Block>),
    how: &Guard,
) -> Option<Ahead> {
    let (start, end) = *PREFETCH.get()?;
    let quiet = names.quiet();
    if refused(&quiet.kernel) {
        return None;
    }
    let leave = resume.map(|_| q.force_word);
    let (desc, _) = describe_kernel(f, (lf, &q.plan, &quiet, leave), how).ok()?;
    let func = f.name.clone();
    let req = Request {
        desc: &desc,
        routine: &quiet.routine,
        exact: &quiet.exact,
        func: &func,
        today: 0,
        env: None,
        reserve: resident::room(f),
        reserve_pm: resident::pm_room(f).map(|r| r.words),
        fast_fire: fast_fire_on(how),
        pairs_with: Some(format!("_{}", names.kernel)),
    };
    start(&req);
    Some(Ahead(end))
}

// TRLC-LINKS: REQ-TC-1053, REQ-TC-1103
/// Merges the pure instructions block `b` computes twice (the two bindings of a loop each
/// put their run test, pointers and count in its preheader, clocking.md 4.36): a later
/// one with the same operation, immediate and operands as an earlier one is dropped, and
/// its uses take the earlier one's value. Loads and stack slots stay.
fn merge_pure(f: &mut Function, b: usize) {
    let mut same: std::collections::BTreeMap<Value, Value> = Default::default();
    let mut kept: Vec<Inst> = Vec::new();
    for mut i in std::mem::take(&mut f.blocks[b].insts) {
        i.args
            .iter_mut()
            .for_each(|a| *a = same.get(a).copied().unwrap_or(*a));
        match (earlier(&kept, &i), i.result) {
            (Some(e), Some(r)) => {
                same.insert(r, e);
            }
            _ => kept.push(i),
        }
    }
    f.blocks[b].insts = kept;
    if !same.is_empty() {
        substitute(f, &same);
    }
}

// TRLC-LINKS: REQ-TC-1103
/// The value of an instruction of `kept` that computes what pure instruction `i` does.
fn earlier(kept: &[Inst], i: &Inst) -> Option<Value> {
    let pure = !i.op.has_side_effects() && !matches!(i.op, Opcode::Load | Opcode::Stack);
    let found = kept.iter().find(|k| k.result.is_some() && same_op(k, i));
    found.filter(|_| pure && i.result.is_some())?.result
}

// TRLC-LINKS: REQ-TC-1103
/// Every use in `f` of a value of `same` takes the value it maps to.
fn substitute(f: &mut Function, same: &std::collections::BTreeMap<Value, Value>) {
    let to = |v: &mut Value| *v = same.get(v).copied().unwrap_or(*v);
    for blk in &mut f.blocks {
        blk.insts
            .iter_mut()
            .for_each(|i| i.args.iter_mut().for_each(to));
        if let Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) = &mut blk.term {
            to(c);
        }
        for t in blk.term.targets_mut() {
            t.args.iter_mut().for_each(to);
        }
    }
}

// TRLC-LINKS: REQ-TC-1103
/// Whether `a` and `b` compute the same value from the same operands.
fn same_op(a: &Inst, b: &Inst) -> bool {
    (a.op, a.ty, a.flags) == (b.op, b.ty, b.flags) && (&a.imm, &a.args) == (&b.imm, &b.args)
}

/// What the first binding of a loop left: the preheader's branch before it, the blocks
/// before it, and the resume block ([`resume_block`]).
type First = (Term, usize, Option<Block>);

// TRLC-LINKS: REQ-TC-1053, REQ-TC-1103
/// Binds the quiet kernel `q` of the loop of `lf` beside the first binding (`first`,
/// which added `added`); the note.
fn bind_quiet(
    f: &mut Function,
    (lf, q, names): (&lift::Lifted, &modes::Quiet, &bind::Names),
    ((enter, before, resume), added, (how, make)): (First, &mut Added, Bind),
) -> String {
    let other = bind::reopen(f, lf, enter);
    let alt = bind::Alt {
        on: q.on.clone(),
        dirty: added.dirty.clone(),
        other,
        kernel: format!("_{}", names.kernel),
        sibling: (before..f.blocks.len()).collect(),
        back: added.back.first().cloned().unwrap_or_default(),
        fills: added.fills.clone(),
        resume,
        leave: resume.map(|_| q.force_word),
    };
    let quiet = names.quiet();
    match bind_kernel(f, (lf, &q.plan, &quiet, Some(&alt)), (how, make)) {
        Ok(a) => {
            added.extend(a);
            merge_pure(f, lf.l.pre);
            format!("a second kernel _{} while the modes are off", quiet.kernel)
        }
        Err(why) => {
            // Back to the first binding's preheader.
            let bound = f.blocks[other.0 as usize].term.clone();
            f.blocks[lf.l.pre].term = bound;
            format!("one kernel: the quiet kernel: {why}")
        }
    }
}

// TRLC-LINKS: REQ-TC-1103
/// The resume block of a loop with two kernels (clocking.md 4.36): a block between the
/// preheader and the header whose parameter is the first sample, which becomes the loop's
/// preheader, so both bindings compute from it what they computed from the start, and the
/// quiet kernel's binding enters it again at the first sample it left undone. `None` (the
/// loop as it was) when the preheader does not branch to the header with the start alone.
fn resume_block(f: &mut Function, lf: &lift::Lifted) -> (lift::Lifted, Option<Block>) {
    let pre = lf.l.pre;
    let Term::Br(enter) = f.blocks[pre].term.clone() else {
        return (lf.clone(), None);
    };
    let [start] = enter.args[..] else {
        return (lf.clone(), None);
    };
    let p = f.add_block();
    let s = f.add_param(p, f.ty(start));
    f.blocks[pre].term = Term::Br(Target {
        block: p,
        args: vec![start],
    });
    f.block_mut(p).term = Term::Br(Target {
        block: enter.block,
        args: vec![s],
    });
    let mut moved = lf.clone();
    moved.l.pre = p.0 as usize;
    (moved, Some(p))
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-1053
/// Binds the loop of `lf` to the kernel of `plan` with the names `names`; with `alt` as the
/// loop's second kernel (clocking.md 4.33).
fn bind_kernel(
    f: &mut Function,
    (lf, plan, names, alt): (&lift::Lifted, &plan::Plan, &bind::Names, Option<&bind::Alt>),
    (how, make): Bind,
) -> Result<Added, String> {
    let leave = alt.and_then(|a| a.leave);
    let (desc, kept) = describe_kernel(f, (lf, plan, names, leave), &how)?;
    if leave.is_some() {
        let note = match kept {
            true => "the quiet kernel leaves when a mode turns on",
            false => "the quiet kernel has no leave word",
        };
        trace(f, lf.l.header, note);
    }
    let fast_fire = fast_fire_on(&how);
    let slice = fast_fire && slice_on(&how);
    let rest_eq = fast_fire && settings::on("SIR_CLOCK_REST");
    let job = bind::Job {
        lf,
        plan,
        desc: &desc,
        names,
        fast_fire,
        slice,
        rest_eq,
        alt,
    };
    if let Some(path) = std::env::var_os("SIR_CLOCK_KSD").filter(|_| desc.after) {
        // The description as the engine gets it (with what the guard keeps).
        let _ = std::fs::write(path, &desc.ksd);
    }
    if desc.after {
        let kept = format!("the guard keeps {:?} for words {:?}", desc.kept, desc.old);
        trace(f, lf.l.header, &kept);
    }
    let added = bind::bind(f, &job, make)?;
    trace(
        f,
        lf.l.header,
        &format!("bound to kernel _{}", names.kernel),
    );
    Ok(added)
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-1053, REQ-TC-1102, REQ-TC-1382
/// The description of the kernel of `plan` for the loop of `lf` in `f` with the names `names`
/// (with what a call guard keeps), with the leave word `leave` when the kernel has one, and
/// whether it kept that word ([`KernelDesc::with_leave`]). `f` is not changed.
fn describe_kernel(
    f: &Function,
    (lf, plan, names, leave): (&lift::Lifted, &plan::Plan, &bind::Names, Option<u32>),
    how: &Guard,
) -> Result<(KernelDesc, bool), String> {
    let how = *how;
    let mut opt = KernelOptions {
        name: names.kernel.clone(),
        routine: names.routine.clone(),
        fire: how.fire,
        old: (!how.exit).then(Vec::new),
        rest: None,
        record: record_form(f, &how),
        buses: buses(f, &how),
    };
    let params = f.blocks[lf.l.header].params.clone();
    let fast_fire = fast_fire_on(&how);
    let slice = fast_fire && slice_on(&how);
    let rest_eq = fast_fire && settings::on("SIR_CLOCK_REST");
    let job = |desc| bind::Job {
        lf,
        plan,
        desc,
        names,
        fast_fire,
        slice,
        rest_eq,
        alt: None,
    };
    let first = kdesc::describe(plan, &params, &opt)?;
    let desc = match how.exit {
        true => first,
        false => {
            // The guard keeps the words the routine needs as the iteration found them.
            // and its statement lists what the routine reads and writes.
            let (old, touched) = bind::rest_of(f, &job(&first))?;
            (opt.old, opt.rest) = (Some(old), Some(touched));
            kdesc::describe(plan, &params, &opt)?
        }
    };
    let mut desc = desc;
    let kept = leave.is_some_and(|coef| desc.with_leave(coef));
    Ok((desc, kept))
}

// TRLC-LINKS: REQ-TC-835
/// For every innermost loop of `f` that clocks: the obligation of the split whose part
/// ahead stores the instance words at the offsets `words` (with their exact next values,
/// which the rest reads from those words), or `None` when that split is the exact
/// iteration by identity.
pub fn split_obligations(f: &Function, words: &[i64]) -> Vec<Option<Function>> {
    let obligation = |l: &crate::loopcopy::Loop| {
        let lf = lift::lift(f, l)?;
        Some(split::Split::storing(&lf, words).obligation(&lf))
    };
    innermost_loops(f).iter().filter_map(obligation).collect()
}

// TRLC-LINKS: REQ-TC-796
/// The obligation of joining `n` difference tests by their minimum, as the pass asks its
/// prover for it (the same for every loop: a proof ledger records it once per `n`).
pub fn join_obligation(n: usize) -> Function {
    table::join_obligation(&expr::Dag::default(), n)
}

// TRLC-LINKS: REQ-TC-790, REQ-TC-793
/// Rewrites every qualifying innermost loop of `f` into its guarded form; returns whether
/// anything changed.
pub fn clock_loops(f: &mut Function) -> bool {
    let mut changed = false;
    for l in innermost_loops(f) {
        changed |= clock_loop(f, &l, false);
    }
    changed
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-943, REQ-TC-945
/// The pass as the pipeline runs it: nothing unless [`enabled_for`] `f`; else every
/// qualifying innermost loop bound to its kernel ([`kernel_enabled`]; a loop without one
/// stays as it is), or with `SIR_CLOCK_KERNEL=0` rewritten into its guarded form
/// ([`clock_loops`]). Whether anything changed.
pub fn pipeline(f: &mut Function) -> bool {
    if !enabled_for(f) {
        return false;
    }
    let bind = kernel_enabled();
    let mut changed = false;
    for l in innermost_loops(f) {
        changed |= clock_loop(f, &l, bind);
    }
    changed
}

// TRLC-LINKS: REQ-TC-793, REQ-TC-867, REQ-TC-933
/// [`clock_loops`] with the rows forced and the levels frozen as `how` says (its other
/// fields are for bound kernels), whatever the settings say.
pub fn clock_loops_as(f: &mut Function, how: Guard) -> bool {
    under(&how, || clock_loops(f))
}

// TRLC-LINKS: REQ-TC-860, REQ-TC-867, REQ-TC-933, REQ-TC-935, REQ-TC-937
/// Runs `f` with the plans of this thread forcing, freezing, hoisting, using counter
/// deadlines and using lazy counters/latches as `how` says where it says it (its `Some`
/// fields), else as the settings say ([`settings`]). For the reports and descriptions
/// without a guard of their own ([`lane_reports`], [`residual_reports`], ...).
pub fn with_guard<T>(how: Guard, f: impl FnOnce() -> T) -> T {
    under(&how, f)
}

// TRLC-LINKS: REQ-TC-860, REQ-TC-867, REQ-TC-933, REQ-TC-935, REQ-TC-937
/// [`with_guard`] by reference.
fn under<T>(how: &Guard, f: impl FnOnce() -> T) -> T {
    let forced = || match how.force {
        Some(on) => plan::with_force(on, f),
        None => f(),
    };
    let frozen = || match how.freeze {
        Some(on) => freeze::with_freeze(on, forced),
        None => forced(),
    };
    let hoisted = || match how.hoist {
        Some(on) => hoist::with_hoist(on, frozen),
        None => frozen(),
    };
    let deadlined = || match how.deadline {
        Some(on) => deadline::with_deadline(on, hoisted),
        None => hoisted(),
    };
    match how.lazy {
        Some(on) => lazy::with_lazy(on, deadlined),
        None => deadlined(),
    }
}

// TRLC-LINKS: REQ-TC-798
/// The lane plan (units, classes, pairs of the hot equations; docs/design/clocking.md
/// section 4.3) of every innermost loop of `f` that the pass would clock, in numbers. `f`
/// is not changed.
pub fn lane_reports(f: &Function) -> Vec<LaneReport> {
    plans(f).iter().map(|(_, p)| lanes::report(p)).collect()
}

// TRLC-LINKS: REQ-TC-831
/// The kernel description (docs/design/clocking.md section 4.5) of the hot path of every
/// innermost loop of `f` that the pass would clock, or the reason there is none. `f` is not
/// changed.
pub fn kernel_descs(f: &Function, opt: &KernelOptions) -> Vec<Result<KernelDesc, String>> {
    let plans = plans(f);
    let descs = plans
        .iter()
        .map(|(params, p)| kdesc::describe(p, params, opt));
    descs.collect()
}

// TRLC-LINKS: REQ-TC-831, REQ-TC-933
/// [`kernel_descs`] with the plans forced, frozen and hoisted as `how` says.
pub fn kernel_descs_as(
    f: &Function,
    opt: &KernelOptions,
    how: Guard,
) -> Vec<Result<KernelDesc, String>> {
    under(&how, || kernel_descs(f, opt))
}

// TRLC-LINKS: REQ-TC-839
/// The residual of every innermost loop of `f` that the pass would clock: what is left
/// of the exact iteration after the hot one, and what it needs (`SIR_CLOCK_TRACE=1` prints
/// it during a compile).
pub fn residual_reports(f: &Function) -> Vec<ResidualReport> {
    let report_of = |l: &crate::loopcopy::Loop| {
        let lf = lift::lift(f, l)?;
        let mut rates = Rates::new(f, &lf);
        let head = &f.blocks[l.header];
        let defs = head.insts.iter().filter_map(|i| i.result);
        let carried = head.params.iter().copied().chain(defs).collect();
        let plan = plan::plan(&mut rates, &carried).filter(|p| p.assumed >= ASSUMED_MIN)?;
        Some(residual::report(&lf, &plan))
    };
    innermost_loops(f).iter().filter_map(report_of).collect()
}

// TRLC-LINKS: REQ-TC-864
/// Per loop of `f` that the pass would clock, with the rows of an active mode forced
/// (docs/design/clocking.md section 4.9): the number of difference tests, and the number
/// of rows the force stands for (the levels; an edge keeps its test). `f` is not changed.
pub fn forced_reports(f: &Function) -> Vec<(usize, usize)> {
    let count = |(_, p): &(Vec<Value>, plan::Plan)| {
        let (force, tests): (Vec<_>, Vec<_>) = p.tests.iter().partition(|t| t.diffs.is_empty());
        (tests.len(), force.iter().map(|t| t.rows.len()).sum())
    };
    plan::with_force(true, || plans(f))
        .iter()
        .map(count)
        .collect()
}

// TRLC-LINKS: REQ-TC-867
/// Per loop of `f` that the pass would clock, with rows forced and levels frozen
/// (docs/design/clocking.md section 4.14): the number of tests, the number of rows still
/// forced, and the number of carried words that are frozen values. `f` is not changed.
pub fn frozen_reports(f: &Function) -> Vec<(usize, usize, usize)> {
    let count = |(_, p): &(Vec<Value>, plan::Plan)| {
        let (force, tests): (Vec<_>, Vec<_>) = p.tests.iter().partition(|t| t.diffs.is_empty());
        let forced = force.iter().map(|t| t.rows.len()).sum();
        (tests.len(), forced, p.words.len())
    };
    let plans = plan::with_force(true, || freeze::with_freeze(true, || plans(f)));
    plans.iter().map(count).collect()
}

// TRLC-LINKS: REQ-TC-798
/// The plan of every innermost loop of `f` that the pass would clock, with the loop
/// header's parameters.
fn plans(f: &Function) -> Vec<(Vec<Value>, plan::Plan)> {
    let plan_of = |l: &crate::loopcopy::Loop| {
        let lf = lift::lift(f, l)?;
        let mut rates = Rates::new(f, &lf);
        let head = &f.blocks[l.header];
        let defs = head.insts.iter().filter_map(|i| i.result);
        let carried = head.params.iter().copied().chain(defs).collect();
        let plan = plan::plan(&mut rates, &carried).filter(|p| p.assumed >= ASSUMED_MIN)?;
        Some((head.params.clone(), plan))
    };
    innermost_loops(f).iter().filter_map(plan_of).collect()
}

// TRLC-LINKS: REQ-TC-790, REQ-TC-793
/// One loop: lift, classify, plan, then bind it to a kernel (`bind`) or emit its guarded
/// form.
fn clock_loop(f: &mut Function, l: &crate::loopcopy::Loop, bind: bool) -> bool {
    let Some(lf) = lift::lift(f, l) else {
        trace(f, l.header, "declined: the body does not lift");
        return false;
    };
    let mut rates = Rates::new(f, &lf);
    let summary = summary(&rates);
    detail(&rates);
    let head = &f.blocks[l.header];
    let defs = head.insts.iter().filter_map(|i| i.result);
    let carried = head.params.iter().copied().chain(defs).collect();
    let Some(plan) = plan::plan(&mut rates, &carried).filter(|p| p.assumed >= ASSUMED_MIN) else {
        trace(
            f,
            l.header,
            &format!("declined: nothing to assume ({summary})"),
        );
        return false;
    };
    let rows = plan.rows.len();
    rows_detail(&plan);
    if std::env::var_os("SIR_CLOCK_TRACE").is_some() {
        trace(f, l.header, &format!("{:?}", lanes::report(&plan)));
        trace(f, l.header, &format!("{:?}", residual::report(&lf, &plan)));
    }
    if std::env::var("SIR_CLOCK_TRACE").is_ok_and(|v| v == "3") {
        eprint!("{}", lanes::dump(&plan));
    }
    dump_ksd(f, l.header, &plan);
    if bind {
        return bind_in_pipeline(f, (&lf, &plan));
    }
    let done = emit::emit(f, &lf, &plan);
    if let Some(path) = std::env::var_os("SIR_CLOCK_DUMP").filter(|_| done) {
        let _ = std::fs::write(path, f.to_string());
    }
    let what = if done {
        "clocked"
    } else {
        "declined: hot path traps"
    };
    let note = format!(
        "{what}: {summary}, assumed {}, rows {rows}, difference tests {}",
        plan.assumed,
        plan.tests.len()
    );
    trace(f, l.header, &note);
    done
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-935, REQ-TC-937
/// The pipeline's binding of a planned loop ([`kernel_enabled`]): with the registered
/// maker; what it adds waits for [`take_added`]. Without a kernel the loop stays as it is.
fn bind_in_pipeline(f: &mut Function, (lf, plan): (&lift::Lifted, &plan::Plan)) -> bool {
    let Some(maker) = MAKER.get() else {
        trace(f, lf.l.header, "no kernel: no kernel maker");
        return false;
    };
    let how = Guard {
        fire: settings::on("SIR_CLOCK_FIRE"),
        exit: settings::value("SIR_CLOCK_GUARD") == "exit",
        force: None,
        freeze: None,
        record: None,
        pm: None,
        hoist: None,
        deadline: None,
        fast_fire: None,
        slice: None,
        lazy: None,
    };
    let mut make = |r: &Request| maker(r);
    match bind_planned(f, (lf, plan), (how, &mut make)) {
        Ok(a) => {
            ADDED.with(|all| all.borrow_mut().extend(a));
            true
        }
        Err(why) => {
            trace(f, lf.l.header, &format!("no kernel: {why}"));
            false
        }
    }
}

// TRLC-LINKS: REQ-TC-831
/// `SIR_CLOCK_KSD=FILE`: writes the kernel description of the loop to FILE, or the reason
/// there is none to standard error.
fn dump_ksd(f: &Function, header: usize, plan: &plan::Plan) {
    let Some(path) = std::env::var_os("SIR_CLOCK_KSD") else {
        return;
    };
    let name: String = f.name.chars().filter(char::is_ascii_alphanumeric).collect();
    let opt = KernelOptions {
        routine: format!("_{name}_cold"),
        name: format!("{name}_hot"),
        fire: false,
        // The call form without the kept words (those need the routine's function).
        old: (settings::value("SIR_CLOCK_GUARD") != "exit").then(Vec::new),
        rest: None,
        record: settings::on("SIR_CLOCK_RECORD"),
        buses: buses(f, &Guard::default()),
    };
    match kdesc::describe(plan, &f.blocks[header].params, &opt) {
        Ok(d) => {
            let _ = std::fs::write(path, d.ksd);
        }
        Err(why) => eprintln!("clock: {} bb{header}: no kernel description: {why}", f.name),
    }
}

// TRLC-LINKS: REQ-TC-791
/// The number of words of each rate.
fn summary(r: &Rates) -> String {
    let count = |p: fn(&Rate) -> bool| r.word.values().filter(|x| p(x)).count();
    format!(
        "words {} held {} counters {} shadows {} tick {}",
        r.word.len(),
        count(|x| matches!(x, Rate::Held(_))),
        count(|x| matches!(x, Rate::Counter { .. })),
        count(|x| matches!(x, Rate::Shadow(_))),
        count(|x| matches!(x, Rate::Tick)),
    )
}

// TRLC-LINKS: REQ-TC-790
/// `SIR_CLOCK_TRACE=1`: one line per loop on standard error.
fn trace(f: &Function, header: usize, note: &str) {
    if std::env::var_os("SIR_CLOCK_TRACE").is_some() {
        eprintln!("clock: {} bb{header}: {note}", f.name);
    }
}

// TRLC-LINKS: REQ-TC-791
/// `SIR_CLOCK_TRACE=2`: every word's rate and condition on standard error.
fn detail(r: &Rates) {
    if !std::env::var("SIR_CLOCK_TRACE").is_ok_and(|v| v == "2") {
        return;
    }
    let dag = &r.lf.dag;
    let lit = |(a, pos): &dnf::Lit| {
        let n = match a {
            dnf::Atom::Mode(n) => format!("M[{}]", dag.show(*n, 0)),
            dnf::Atom::Cmp(n) => format!("A[{}]", dag.show(*n, 2)),
            dnf::Atom::Opaque(n) => format!("T[{}]", dag.show(*n, 2)),
        };
        if *pos {
            n
        } else {
            format!("!{n}")
        }
    };
    let cond = |d: &dnf::Dnf| {
        let cs =
            d.0.iter()
                .map(|c| c.iter().map(lit).collect::<Vec<_>>().join(" & "));
        cs.collect::<Vec<_>>().join("\n      | ")
    };
    for (k, rate) in &r.word {
        let next = dag.show(r.lf.next[k], 3);
        match rate {
            Rate::Held(d) => eprintln!("  w{} held: {}\n      next {next}", k.1, cond(d)),
            Rate::Counter { reset, .. } => eprintln!("  w{} counter, reset: {}", k.1, cond(reset)),
            Rate::Shadow(h) => eprintln!("  w{} shadow of w{}", k.1, h.1),
            Rate::Tick => eprintln!("  w{} tick: {next}", k.1),
        }
    }
}

// TRLC-LINKS: REQ-TC-792
/// `SIR_CLOCK_TRACE=2`: every guard row on standard error.
fn rows_detail(p: &plan::Plan) {
    if !std::env::var("SIR_CLOCK_TRACE").is_ok_and(|v| v == "2") {
        return;
    }
    for row in &p.rows {
        let test = |t: &plan::Test| match t {
            plan::Test::Mode(n, pos) => {
                format!("{}{}", if *pos { "" } else { "!" }, p.dag.show(*n, 0))
            }
            plan::Test::Cmp(n) => p.dag.show(*n, 3),
        };
        let ts: Vec<String> = row.iter().map(test).collect();
        eprintln!("  row: {}", ts.join(" & "));
    }
    for t in &p.tests {
        eprintln!(
            "  test: {} differences, {} coefficient words",
            t.diffs.len(),
            t.coefs.len()
        );
        for (cond, cmps) in &t.rows {
            let lit = |(n, pos): &(expr::Id, bool)| {
                format!("{}{}", if *pos { "" } else { "!" }, p.dag.show(*n, 0))
            };
            let conj = |c: &table::ModeConj| c.iter().map(lit).collect::<Vec<_>>().join("&");
            let on: Vec<String> = cond.iter().map(conj).collect();
            let cs: Vec<String> = cmps.iter().map(|c| p.dag.show(*c, 2)).collect();
            eprintln!("    [{}] {}", on.join(" | "), cs.join(" & "));
        }
    }
}
