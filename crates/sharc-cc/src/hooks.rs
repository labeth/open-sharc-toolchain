// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Pass hooks: extra IR and machine-IR passes, and observers of every pipeline step, for
//! crates that build on sharc-cc without editing it (an e-graph optimiser, proven peepholes,
//! translation validation). Hooks are registered once per process ([`register_ir_pass`], [`register_mir_pass`], [`register_observer`]), usually by
//! a wrapper binary before it calls [`crate::driver::run`], and each registered item is
//! enabled by a flag: the driver's `-f<flag>` / `-fno-<flag>`, or an environment variable
//! (`SHARC_CC_PROVEN_PEEP=1` = `proven-peep`, `SHARC_CC_TV=1` or `SHARC_CC_VALIDATE=1` =
//! `validate`, `SHARC_CC_EGRAPH=1` = `egraph`). With nothing registered or enabled the
//! pipeline is unchanged (byte-identical output; `tests/determinism.rs`), and the cost is
//! one check of an empty list per step.
//!
//! Insertion points: [`Point::AfterSirOpt`] (after `sir::opt::optimize`, in
//! [`crate::c_to_sir`] and [`crate::driver::to_sir`]) for [`IrPass`]es, and
//! [`Point::AfterPeep`] (right after `peep::run` in [`crate::compile_mir`]) for
//! [`MirPass`]es. Observers see each `sir::opt` pass per function (and `inline_calls` per
//! module) and each machine-IR stage per function, before and after.
//!
//! A function may be compiled more than once, with only one result kept (the choice between
//! two variants, such as the least-recently-freed register order or the SIMD region order):
//! [`MirPass`]es and observers run on every such compile, including the discarded ones, so a
//! hook must not assume it runs once per function or sees only the kept code (REQ-TC-203).

use crate::driver::Opts;
use crate::mir::MFunc;
use std::collections::BTreeSet;
use std::sync::{Arc, OnceLock, RwLock};

/// Where an extra pass runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Point {
    /// After `sir::opt::optimize` (the optimised module, before legalisation).
    AfterSirOpt,
    /// Right after `peep::run` (machine IR with physical registers and frames).
    AfterPeep,
}

/// An extra pass over a whole `sir` module.
pub trait IrPass: Send + Sync {
    fn name(&self) -> &str;
    fn run(&self, m: &mut sir::Module, o: &Opts);
}

/// An extra pass over one function's machine IR.
pub trait MirPass: Send + Sync {
    fn name(&self) -> &str;
    fn run(&self, f: &mut MFunc);
}

/// One observed step of the pipeline.
#[derive(Debug)]
pub enum Event<'a> {
    /// A `sir::opt` pass on one function: pass name, function before and after, and the
    /// module as it was when `optimize` started (globals, externs, signatures).
    SirFunction {
        pass: &'a str,
        before: &'a sir::Function,
        after: &'a sir::Function,
        module: &'a sir::Module,
        /// The pass's hints for the translation validator (untrusted), if any.
        witness: Option<&'a sir::witness::Witness>,
    },
    /// A module-level `sir` step (`inline_calls`; `legalize` in the backend).
    SirModule {
        pass: &'a str,
        before: &'a sir::Module,
        after: &'a sir::Module,
    },
    /// A machine-IR stage of one function (`isel` has no `before`).
    Mir {
        stage: &'a str,
        before: Option<&'a MFunc>,
        after: &'a MFunc,
    },
}

/// The start of every error an observer's finding becomes ([`Active::notify`]).
pub const FINDING: &str = "validation failed after pass";

// TRLC-LINKS: REQ-TC-468
/// Whether the error `e` is an observer's finding (a translation validator's
/// counterexample, or an UNKNOWN in strict mode) rather than a pass refusing its input.
pub fn is_finding(e: &str) -> bool {
    e.starts_with(FINDING)
}

/// Receives [`Event`]s, synchronously. An `Err` stops the compilation with
/// "validation failed after pass <name>: <message>".
pub trait PassObserver: Send + Sync {
    fn observe(&self, e: &Event) -> Result<(), String>;
}

fn event_name<'a>(e: &'a Event) -> &'a str {
    match e {
        Event::SirFunction { pass, .. } | Event::SirModule { pass, .. } => pass,
        Event::Mir { stage, .. } => stage,
    }
}

/// The registered hooks, each with the flag that enables it.
#[derive(Clone, Default)]
pub struct Hooks {
    ir: Vec<(String, Point, Arc<dyn IrPass>)>,
    mir: Vec<(String, Point, Arc<dyn MirPass>)>,
    observers: Vec<(String, Arc<dyn PassObserver>)>,
}

impl std::fmt::Debug for Hooks {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(
            f,
            "Hooks {{ ir: {}, mir: {}, observers: {} }}",
            self.ir.len(),
            self.mir.len(),
            self.observers.len()
        )
    }
}

impl Hooks {
    pub fn is_empty(&self) -> bool {
        self.ir.is_empty() && self.mir.is_empty() && self.observers.is_empty()
    }
    /// The flags of everything registered (the driver accepts `-f<flag>` for these).
    pub fn flags(&self) -> BTreeSet<String> {
        self.ir
            .iter()
            .map(|x| x.0.clone())
            .chain(self.mir.iter().map(|x| x.0.clone()))
            .chain(self.observers.iter().map(|x| x.0.clone()))
            .collect()
    }
}

static REGISTRY: OnceLock<RwLock<Hooks>> = OnceLock::new();

fn registry() -> &'static RwLock<Hooks> {
    REGISTRY.get_or_init(|| RwLock::new(Hooks::default()))
}

/// Registers an [`IrPass`] at `point`, enabled by `flag`.
pub fn register_ir_pass(flag: &str, point: Point, p: Arc<dyn IrPass>) {
    registry().write().unwrap().ir.push((flag.into(), point, p));
}

/// Registers a [`MirPass`] at `point`, enabled by `flag`.
pub fn register_mir_pass(flag: &str, point: Point, p: Arc<dyn MirPass>) {
    registry()
        .write()
        .unwrap()
        .mir
        .push((flag.into(), point, p));
}

/// Registers a [`PassObserver`], enabled by `flag`.
pub fn register_observer(flag: &str, o: Arc<dyn PassObserver>) {
    registry().write().unwrap().observers.push((flag.into(), o));
}

/// A copy of the registered hooks.
pub fn registered() -> Hooks {
    match REGISTRY.get() {
        Some(r) => r.read().unwrap().clone(),
        None => Hooks::default(),
    }
}

/// Flags enabled by the environment.
pub fn env_flags() -> BTreeSet<String> {
    let mut s = BTreeSet::new();
    let on = |v: &str| std::env::var(v).is_ok_and(|x| !x.is_empty() && x != "0");
    if on("SHARC_CC_PROVEN_PEEP") {
        s.insert("proven-peep".to_string());
    }
    if on("SHARC_CC_TV") || on("SHARC_CC_VALIDATE") {
        s.insert("validate".to_string());
    }
    if on("SHARC_CC_EGRAPH") {
        s.insert("egraph".to_string());
    }
    s
}

/// The hooks active for a compilation: registered ones whose flag is enabled in `o`.
#[derive(Clone, Default)]
pub struct Active {
    ir: Vec<(Point, Arc<dyn IrPass>)>,
    mir: Vec<(Point, Arc<dyn MirPass>)>,
    observers: Vec<Arc<dyn PassObserver>>,
}

impl std::fmt::Debug for Active {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let ir: Vec<&str> = self.ir.iter().map(|x| x.1.name()).collect();
        let mir: Vec<&str> = self.mir.iter().map(|x| x.1.name()).collect();
        write!(
            f,
            "Active {{ ir: {:?}, mir: {:?}, observers: {} }}",
            ir,
            mir,
            self.observers.len()
        )
    }
}

impl Active {
    pub fn for_opts(o: &Opts) -> Active {
        register_builtin();
        let Some(r) = REGISTRY.get() else {
            return Active::default();
        };
        let h = r.read().unwrap();
        if h.is_empty() {
            return Active::default();
        }
        let env = env_flags();
        let on = |f: &str| (o.flags.contains(f) || env.contains(f)) && !o.no_flags.contains(f);
        Active {
            ir: h
                .ir
                .iter()
                .filter(|x| on(&x.0))
                .map(|x| (x.1, x.2.clone()))
                .collect(),
            mir: h
                .mir
                .iter()
                .filter(|x| on(&x.0))
                .map(|x| (x.1, x.2.clone()))
                .collect(),
            observers: h
                .observers
                .iter()
                .filter(|x| on(&x.0))
                .map(|x| x.1.clone())
                .collect(),
        }
    }
    pub fn observing(&self) -> bool {
        !self.observers.is_empty()
    }
    // TRLC-LINKS: REQ-TC-203, REQ-TC-470
    /// Whether no machine-IR pass and no observer is active: then a machine-IR stage computes
    /// the same from the same function, and its result may be reused.
    pub fn mir_passive(&self) -> bool {
        self.mir.is_empty() && self.observers.is_empty()
    }
    /// Reports an event to every observer; the first failure becomes the error.
    pub fn notify(&self, e: &Event) -> Result<(), String> {
        for o in &self.observers {
            o.observe(e).map_err(|m| {
                let who = match e {
                    Event::SirFunction { after, .. } => format!(" ({})", after.name),
                    Event::Mir { after, .. } => format!(" ({})", after.name),
                    Event::SirModule { .. } => String::new(),
                };
                format!("{FINDING} {}{}: {}", event_name(e), who, m)
            })?;
        }
        Ok(())
    }
    /// Runs the sir passes registered at `point`, reporting each to the observers.
    // TRLC-LINKS: REQ-TC-203
    pub fn run_ir(&self, point: Point, m: &mut sir::Module, o: &Opts) -> Result<(), String> {
        for (_, pass) in self.ir.iter().filter(|(p, _)| *p == point) {
            let before = self.observing().then(|| m.clone());
            pass.run(m, o);
            if let Some(b) = before {
                self.notify(&Event::SirModule {
                    pass: pass.name(),
                    before: &b,
                    after: m,
                })?;
            }
        }
        Ok(())
    }
    /// Runs the machine-IR passes registered at `point`, reporting each to the observers.
    // TRLC-LINKS: REQ-TC-203
    pub fn run_mir(&self, point: Point, f: &mut MFunc) -> Result<(), String> {
        for (_, pass) in self.mir.iter().filter(|(p, _)| *p == point) {
            let before = self.observing().then(|| f.clone());
            pass.run(f);
            if let Some(b) = &before {
                self.notify(&Event::Mir {
                    stage: pass.name(),
                    before: Some(b),
                    after: f,
                })?;
            }
        }
        Ok(())
    }
    /// Runs one machine-IR stage, reporting it to the observers.
    pub fn mir_stage(
        &self,
        stage: &str,
        f: &mut MFunc,
        step: impl FnOnce(&mut MFunc),
    ) -> Result<(), String> {
        if self.observing() {
            let before = f.clone();
            step(f);
            self.notify(&Event::Mir {
                stage,
                before: Some(&before),
                after: f,
            })
        } else {
            step(f);
            Ok(())
        }
    }
}

/// Registers the passes that ship with sharc-cc, each off unless its flag is given:
/// `egraph` (equality saturation on sir, crates/sir-egraph, cargo feature `egraph`) and
/// `proven-peep` ([`crate::peep_proven`]). Runs once per process.
pub fn register_builtin() {
    static ONCE: OnceLock<()> = OnceLock::new();
    ONCE.get_or_init(|| {
        #[cfg(feature = "egraph")]
        register_ir_pass("egraph", Point::AfterSirOpt, Arc::new(Egraph));
        register_mir_pass(
            "proven-peep",
            Point::AfterPeep,
            Arc::new(crate::peep_proven::ProvenPeep),
        );
    });
}

#[cfg(feature = "egraph")]
struct Egraph;

#[cfg(feature = "egraph")]
impl IrPass for Egraph {
    fn name(&self) -> &str {
        "egraph"
    }
    fn run(&self, m: &mut sir::Module, _o: &Opts) {
        sir_egraph::optimize_module(m);
    }
}

/// Test-only switches that re-introduce fixed bugs, so checkers can show they catch them
/// (thread-local, off by default): `finish_loops_trailing_label` (the DO-loop end before an
/// emptied latch label, open question 23), `slp_no_from_s` and `slp_no_broadcast` (lane
/// pairing without the PEy read-back or the broadcast mode, which `slp_tv` must reject),
/// `slp_pool_swapped` (the invariant pool written with the lanes swapped),
/// `slpblock_no_read_back` (a straight-line region without its PEy read-backs),
/// `fstream_wrong_step` (a frame stream's last read not stepping back), `sstream_wrong_step`
/// (a struct stream's last read stepping one word too far) here, and
/// `promote_f40_store` (open question 22),
/// forwarded to `sir::opt::inject`. Register allocation: `regalloc_ignore_calls` (values live
/// across a call may get caller-saved registers), `spill_hoist_no_reload` (a spilled
/// value hoisted out of a loop without its reload and without the entry-liveness test),
/// `spill_reload_wrong_slot`, `spill_no_store`, `spill_store_before_def`,
/// `remat_wrong_constant`, `split_no_store` and `coalesce_interfering` (bugs in the spill,
/// split and coalescing rewriting), `check_ra`, which runs the allocation checker
/// (`regalloc::check_assignment`) in release builds too, and `no_spill_home`, which turns
/// off spill to home (crate::spillhome).
#[doc(hidden)]
pub mod inject {
    use std::cell::RefCell;
    thread_local! {
        pub(crate) static ON: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    }
    pub fn set(name: &str, on: bool) {
        sir::opt::inject::set(name, on);
        ON.with(|v| {
            let mut v = v.borrow_mut();
            v.retain(|x| x != name);
            if on {
                v.push(name.to_string());
            }
        });
    }
    pub fn on(name: &str) -> bool {
        ON.with(|v| v.borrow().iter().any(|x| x == name))
    }
}
