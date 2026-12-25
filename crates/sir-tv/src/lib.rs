// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! `sir-tv`: translation validation of the `sir` optimiser.
//!
//! After each pass, [`validate`] proves that the function after the pass computes the same
//! as the function before it: the same return value, the same memory contents (DM and PM,
//! except the function's own dead stack frame and words that hold a pointer into it), and
//! the same sequence of calls, volatile
//! accesses and intrinsics with the same arguments, for every argument and initial memory
//! on which the source does not reach `unreachable` (plus the source assumptions in
//! [`encode`]). The answer is one of [`Verdict`]:
//!
//! * `Proven`: for all inputs and trip counts: no loops (or loops whose bound is never
//!   reached), or an inductive relation at the loop headers ([`induct`]);
//! * `ProvenUpTo(k)`: for every input on which no loop of the source runs more than `k`
//!   times around per entry;
//! * `Counterexample`: concrete inputs, replayed in [`sir::Interp`] on both functions, that
//!   give different results;
//! * `Unknown`: timeout, solver disagreement, an unsupported construct, or a solver model
//!   the interpreter does not confirm (possible through the uninterpreted float and call
//!   models).
//!
//! The solver work is in `sir-smt` (two independent solvers must agree on `unsat`).

mod callees;
pub mod encode;
pub mod induct;
pub mod rel;
pub mod replay;

use encode::{Entry, Job, Opts, Shared};
use sir::interp::Val;
use sir::witness::Witness;
use sir::{Function, Module, Space};
use sir_smt::solver::{self, Answer, Model};
use sir_smt::{Ctx, T};

/// One side of a validation: a function and the module it lives in (for globals and
/// callees).
#[derive(Clone, Copy, Debug)]
pub struct Side<'a> {
    pub m: &'a Module,
    pub f: &'a Function,
}

/// The functions before and after a pass.
#[derive(Clone, Copy, Debug)]
pub struct Pair<'a> {
    pub before: Side<'a>,
    pub after: Side<'a>,
}

/// Validation settings.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// Loop bound of the source.
    pub k: u32,
    /// Per solver query.
    pub timeout_ms: u64,
    /// Expand calls to defined functions (needed to validate inlining).
    pub expand_calls: u32,
    pub max_nodes: usize,
}

impl Default for Config {
    // TRLC-LINKS: REQ-TC-100
    fn default() -> Config {
        Config {
            k: 4,
            timeout_ms: 30_000,
            expand_calls: 0,
            max_nodes: 4000,
        }
    }
}

/// A concrete counterexample.
#[derive(Clone, Debug)]
pub struct Cex {
    pub args: Vec<Val>,
    /// Initial memory words the run reads: (space, address, value).
    pub mem: Vec<(Space, u32, u32)>,
    /// The memory address the solver found different, if any.
    pub addr: Option<u32>,
    /// The frame pointer of the model (the interpreter's stack top in the replay).
    pub fp: Option<u32>,
    /// What differs, as observed in the interpreter.
    pub what: String,
}

#[derive(Clone, Debug)]
pub enum Verdict {
    Proven,
    ProvenUpTo(u32),
    Counterexample(Box<Cex>),
    /// The solver found a difference that the replay did not show, and why not: the pass may
    /// be wrong.
    Unconfirmed(String, Box<Cex>),
    /// Not decided: outside the model, or a limit reached. No difference was found.
    Unknown(String),
}

impl Verdict {
    // TRLC-LINKS: REQ-TC-100, REQ-TC-101
    pub fn is_cex(&self) -> bool {
        matches!(self, Verdict::Counterexample(_))
    }
    // TRLC-LINKS: REQ-TC-100
    pub fn short(&self) -> String {
        match self {
            Verdict::Proven => "PROVEN".into(),
            Verdict::ProvenUpTo(k) => format!("PROVEN-UP-TO-{}", k),
            Verdict::Counterexample(_) => "COUNTEREXAMPLE".into(),
            Verdict::Unconfirmed(..) => "UNCONFIRMED".into(),
            Verdict::Unknown(_) => "UNKNOWN".into(),
        }
    }
}

impl std::fmt::Display for Verdict {
    // TRLC-LINKS: REQ-TC-100, REQ-TC-101
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Verdict::Counterexample(c) => {
                write!(f, "COUNTEREXAMPLE: ")?;
                fmt_cex(c, f)
            }
            Verdict::Unconfirmed(why, c) => {
                write!(f, "UNCONFIRMED ({why}): ")?;
                fmt_cex(c, f)
            }
            Verdict::Unknown(w) => write!(f, "UNKNOWN ({})", w),
            v => write!(f, "{}", v.short()),
        }
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101
fn fmt_cex(c: &Cex, f: &mut std::fmt::Formatter) -> std::fmt::Result {
    write!(f, "{}; arguments", c.what)?;
    for a in &c.args {
        write!(f, " {:x?}", a)?;
    }
    if c.mem.is_empty() {
        return Ok(());
    }
    write!(f, "; initial memory")?;
    for (s, a, v) in &c.mem {
        write!(f, " {}[0x{:x}]=0x{:x}", s.name(), a, v)?;
    }
    Ok(())
}

// ENGMODEL-LINKS: IF-TC-TV-API, FLOW-TC-VALIDATE, DO-TC-TV-VERDICT, SM-TC-TV-VALIDATE, STATE-TV-CHECKING, STATE-TV-INDUCTING, STATE-TV-PROVEN, STATE-TV-UNKNOWN, TR-TV-UNSUPPORTED, TR-TV-TIMEOUT-RETRY, TR-TV-TIMEOUT-GIVE-UP, TR-TV-INDUCTION-PROVEN, TR-TV-INDUCTION-FAILED, EVT-SM-TV-UNSUPPORTED, EVT-SM-TV-TIMEOUT, EVT-SM-TV-INDUCTION-PROVEN, EVT-SM-TV-INDUCTION-FAILED
// TRLC-LINKS: REQ-TC-100
/// Proves `after` equivalent to `before` (both functions of the same signature).
pub fn validate(before: Side, after: Side, cfg: Config) -> Verdict {
    validate_with(Pair { before, after }, cfg, None)
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-107
/// [`validate`] with the pass's witness, if any (untrusted hints for the unbounded proof).
/// The unbounded proof ([`induct`]) runs first, within its own time budget; the bounded
/// check finds counterexamples and is the fallback.
pub fn validate_with(p: Pair, cfg: Config, w: Option<&Witness>) -> Verdict {
    if let Some(why) = unsupported(&p.before, &p.after) {
        return Verdict::Unknown(why);
    }
    if induct_proves(p, cfg, w) {
        return Verdict::Proven;
    }
    // A timeout at the loop bound k is retried with k = 1 (a weaker but still
    // useful PROVEN-UP-TO result); a difference at any bound is final.
    let mut k = cfg.k;
    let mut first: Option<Verdict> = None;
    loop {
        let v = validate_k(p, Config { k, ..cfg });
        match &v {
            _ if timed_out(&v) && k > 1 => {
                first.get_or_insert(v.clone());
                k = 1;
            }
            Verdict::Unknown(_) => return first.unwrap_or(v),
            _ => return v,
        }
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-150
/// Why the pair is outside what the encoding models: a changed signature, a variadic
/// function, or promises the pass added. Facts (sir::facts) are promises of the producer,
/// checked by the interpreter at that boundary; the encoding does not assume them, and a pass
/// may drop them but never add one.
fn unsupported(before: &Side, after: &Side) -> Option<String> {
    if before.f.sig != after.f.sig {
        return Some("the pass changed the signature".into());
    }
    if before.f.sig.variadic {
        return Some("variadic functions are not modelled".into());
    }
    // A native 40-bit object's word (REQ-TC-1526) is wider than the memory model's words.
    let native = |s: &Side| s.f.values.contains(&sir::Type::N40);
    if native(before) || native(after) {
        return Some("native 40-bit objects (n40) are not modelled".into());
    }
    let mut added = sir::facts::subset(before.f, after.f);
    added.extend(sir::facts::global_subset(before.m, after.m));
    (!added.is_empty()).then(|| format!("the pass added promises: {}", added.join(", ")))
}

// TRLC-LINKS: REQ-TC-100
fn timed_out(v: &Verdict) -> bool {
    matches!(v, Verdict::Unknown(w) if w.contains("timeout"))
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-107
/// The unbounded inductive proof (`induct`) succeeds (off with `SIR_TV_NO_INDUCT`).
fn induct_proves(p: Pair, cfg: Config, w: Option<&Witness>) -> bool {
    std::env::var_os("SIR_TV_NO_INDUCT").is_none() && matches!(induct::prove(p, cfg, w), Ok(true))
}

// ENGMODEL-LINKS: TR-TV-RETRY-LONGER, TR-TV-LONGER-GIVE-UP, EVT-SM-TV-AFTER-LOOPS-LONGER
// TRLC-LINKS: REQ-TC-100
fn validate_k(p: Pair, cfg: Config) -> Verdict {
    let mut ka = cfg.k;
    for _attempt in 0..3 {
        match attempt(p, cfg, ka) {
            Ok(Step::Done(v)) => return v,
            Ok(Step::AfterBound) => ka = ka * 2 + 2,
            Err(e) => return Verdict::Unknown(e),
        }
    }
    Verdict::Unknown(format!(
        "the function after the pass loops more than {} times where the source loops at most {}",
        ka, cfg.k
    ))
}

enum Step {
    Done(Verdict),
    AfterBound,
}

// TRLC-LINKS: REQ-TC-100
fn attempt(p: Pair, cfg: Config, ka: u32) -> Result<Step, String> {
    let mut at = Attempt::encode(p, cfg, ka)?;
    // Memory budget for the encoding.
    if at.c.len() > 4_000_000 {
        return Err(format!(
            "encoding larger than 4000000 terms ({})",
            at.c.len()
        ));
    }
    let pre = at.preconditions()?;
    if let Some(step) = at.bound_check(&pre) {
        return Ok(step);
    }
    Ok(at.differences(pre))
}

/// Both sides encoded in one context.
struct Attempt<'a> {
    c: Ctx,
    sh: Shared,
    p: Pair<'a>,
    cfg: Config,
    b: encode::Out,
    a: encode::Out,
}

/// What may differ: (description, condition).
type Diffs = Vec<(String, T)>;

impl<'a> Attempt<'a> {
    // TRLC-LINKS: REQ-TC-100
    fn encode(p: Pair<'a>, cfg: Config, ka: u32) -> Result<Attempt<'a>, String> {
        let mut c = Ctx::new();
        let callees = if cfg.expand_calls > 0 {
            Shared::callee_words(p.before.m).max(Shared::callee_words(p.after.m))
        } else {
            0
        };
        let sh = Shared::new(&mut c, p.before.m, &p.before.f.sig).with_frame(
            &mut c,
            &[p.before.f, p.after.f],
            callees,
        );
        let tt = c.tt();
        let ob = Opts {
            k: cfg.k,
            assume: true,
            expand: cfg.expand_calls,
            max_nodes: cfg.max_nodes,
        };
        let oa = Opts {
            k: ka,
            assume: false,
            ..ob
        };
        let params = sh.params.clone();
        let entry = Entry {
            args: &params,
            reach: tt,
            dm: sh.dm0,
            pm: sh.pm0,
            world: sh.w0,
            esc_off: sh.canon_words,
        };
        let job = |side: Side<'a>, o| Job {
            sh: &sh,
            m: side.m,
            f: side.f,
            o,
            top: true,
        };
        let b = encode::run(&mut c, job(p.before, ob), entry)?;
        let a = encode::run(&mut c, job(p.after, oa), entry)?;
        Ok(Attempt {
            c,
            sh,
            p,
            cfg,
            b,
            a,
        })
    }

    // TRLC-LINKS: REQ-TC-100
    /// The frame facts, the source assumptions, and the source neither reaching
    /// `unreachable` nor exceeding its bound (the readonly globals join each query:
    /// [`Attempt::with_globals`]).
    fn preconditions(&mut self) -> Result<Vec<T>, String> {
        self.sh.frame_check(self.frame_words())?;
        let c = &mut self.c;
        let mut pre = vec![self.b.assume];
        let nub = c.not(self.b.ub);
        let noob = c.not(self.b.oob);
        pre.push(nub);
        pre.push(noob);
        Ok(pre)
    }

    // TRLC-LINKS: REQ-TC-100
    /// Words of the dead frame: every escaping slot of either side.
    fn frame_words(&self) -> u32 {
        self.b
            .frame_words
            .max(self.a.frame_words)
            .max(self.sh.canon_words)
    }

    // TRLC-LINKS: REQ-TC-100
    /// 1. The target's bound must cover every source run inside the source bound
    ///    (skipped when the target's bound condition is the source's own).
    fn bound_check(&mut self, pre: &[T]) -> Option<Step> {
        let (a, b) = (&self.a, &self.b);
        if self.c.konst(a.oob) == Some(0) || a.oob == b.oob {
            return None;
        }
        let mut q = pre.to_vec();
        q.push(a.oob);
        self.with_globals(&mut q);
        match solver::check(&self.c, solver::Query::new(&q, &[], self.cfg.timeout_ms)) {
            Answer::Unsat => None,
            Answer::Sat(_) => Some(Step::AfterBound),
            Answer::Unknown(w) => Some(Step::Done(Verdict::Unknown(w))),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Adds to the query `q` the facts of the readonly globals its reads may hit.
    fn with_globals(&mut self, q: &mut Vec<T>) {
        let f = self.sh.facts(&mut self.c, self.p.before.m, q);
        q.extend(f);
    }

    // TRLC-LINKS: REQ-TC-100
    /// The conditions under which the results differ, and the compared address.
    fn diffs(&mut self) -> (T, Diffs) {
        let (c, b, a, sh) = (&mut self.c, &self.b, &self.a, &self.sh);
        let (cmp, outside) = encode::frame_test(c, "cmp_addr", sh);
        let mut diffs: Diffs = Vec::new();
        // Every unrolled path ends in a return, `unreachable` or the bound, so "the target
        // does not return" (within its bound) is "the target reaches unreachable"; when that
        // condition is the source's own term it is excluded by the precondition.
        let a_ub = if a.ub == b.ub { c.ff() } else { a.ub };
        diffs.push(("the result reaches unreachable".into(), a_ub));
        if let (Some(x), Some(y)) = (b.ret, a.ret) {
            let d = encode::differs_live(c, sh, (x, y));
            diffs.push(("return value".into(), d));
        }
        let (xd, yd) = (c.select(b.dm, cmp), c.select(a.dm, cmp));
        let dd = encode::differs_live(c, sh, (xd, yd));
        diffs.push(("DM contents".into(), c.and2(outside, dd)));
        let (xp, yp) = (c.select(b.pm, cmp), c.select(a.pm, cmp));
        let pd = encode::differs_live(c, sh, (xp, yp));
        diffs.push(("PM contents".into(), pd));
        diffs.push((
            "calls, volatile accesses or intrinsics".into(),
            c.ne(b.world, a.world),
        ));
        (cmp, diffs)
    }

    // ENGMODEL-LINKS: STATE-TV-PROVEN-UP-TO-K, TR-TV-PROVEN-COMPLETE, TR-TV-PROVEN-BOUNDED, TR-TV-DIFFERENCE, TR-TV-UNDECIDED, EVT-SM-TV-NO-DIFFERENCE-COMPLETE, EVT-SM-TV-NO-DIFFERENCE-BOUNDED, EVT-SM-TV-DIFFERENCE, EVT-SM-TV-UNDECIDED
    // TRLC-LINKS: REQ-TC-100
    /// 2. Differences.
    fn differences(&mut self, pre: Vec<T>) -> Step {
        let (cmp, diffs) = self.diffs();
        let c = &mut self.c;
        let any = c.or(&diffs.iter().map(|d| d.1).collect::<Vec<_>>());
        let mut q = pre;
        let na_oob = c.not(self.a.oob);
        q.push(na_oob);
        q.push(any);
        if c.konst(any) == Some(0) {
            return Step::Done(self.proven());
        }
        if std::env::var_os("SIR_TV_DEBUG").is_some() {
            debug_diffs(c, &diffs);
        }
        self.with_globals(&mut q);
        let c = &mut self.c;
        // Query values: arguments, the compared address, the difference flags, initial reads,
        // the frame pointer.
        let reads = replay::initial_reads(c, &q, (self.sh.dm0, self.sh.pm0));
        let mut query: Vec<T> = self.sh.params.clone();
        query.push(cmp);
        query.extend(diffs.iter().map(|d| d.1));
        for (_, addr, val) in &reads {
            query.push(*addr);
            query.push(*val);
        }
        query.push(self.sh.fp);
        match solver::check(c, solver::Query::new(&q, &query, self.cfg.timeout_ms)) {
            Answer::Unsat => Step::Done(self.proven()),
            Answer::Unknown(w) => Step::Done(Verdict::Unknown(w)),
            Answer::Sat(m) => {
                let cex = self.counterexample(&m, (&diffs, &reads));
                Step::Done(replay::confirm(self.p, cex))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-101
    /// The model as a counterexample to replay.
    fn counterexample(&self, m: &Model, found: (&Diffs, &[(Space, T, T)])) -> Cex {
        let (diffs, reads) = found;
        let np = self.sh.params.len();
        let args: Vec<Val> = self
            .p
            .before
            .f
            .sig
            .params
            .iter()
            .zip(&m.values[..np])
            .map(|(t, v)| sir_smt::sem::to_val(*v, *t))
            .collect();
        let flags = &m.values[np + 1..np + 1 + diffs.len()];
        let why: Vec<String> = diffs
            .iter()
            .zip(flags)
            .filter(|(_, f)| **f != 0)
            .map(|(d, _)| d.0.clone())
            .collect();
        let base = np + 1 + diffs.len();
        let mut mem: Vec<(Space, u32, u32)> = reads
            .iter()
            .enumerate()
            .map(|(k, (sp, _, _))| {
                let at = base + 2 * k;
                (*sp, m.values[at] as u32, m.values[at + 1] as u32)
            })
            .collect();
        let fp = m.values[base + 2 * reads.len()] as u32;
        mem.sort();
        mem.dedup_by(|x, y| x.0 == y.0 && x.1 == y.1);
        Cex {
            args,
            mem,
            addr: Some(m.values[np] as u32),
            fp: Some(fp),
            what: why.join(", "),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    fn proven(&self) -> Verdict {
        let c = &self.c;
        if c.konst(self.b.oob) == Some(0) && c.konst(self.a.oob) == Some(0) {
            Verdict::Proven
        } else {
            Verdict::ProvenUpTo(self.cfg.k)
        }
    }
}

// TRLC-LINKS: REQ-TC-100
/// `SIR_TV_DEBUG`: names the differences that are not syntactically false.
fn debug_diffs(c: &Ctx, diffs: &Diffs) {
    for (n, t) in diffs {
        if c.konst(*t) != Some(0) {
            eprintln!("sir-tv debug: {} not syntactically equal", n);
        }
    }
}
