// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Translation validation inside `sharc-cc`: a [`sharc_cc::hooks::PassObserver`] that
//! checks every `sir` optimisation pass with [`sir_tv::validate`].
//!
//! * Per-function passes are checked function by function; a pass that left the function
//!   unchanged is counted as `unchanged` without a solver call.
//! * `inline_calls` (module level) is checked per changed function with calls to defined
//!   functions expanded on both sides, as deep as the module's calls nest (the inliner also
//!   inlines the calls of the copies it made), at most [`EXPAND_MAX`] levels.
//! * A counterexample fails the compilation and writes a reduced test case (the module with
//!   the function before the pass, `.after.sir` with it after the pass, and the inputs)
//!   to `SIR_TV_OUT` (default
//!   `sir-tv-failures/` in the system temporary directory).
//! * `UNCONFIRMED`: a difference was found, but nothing shows that it is real. The compilation
//!   goes on with a warning that names the pass and the function; the test case is written.
//! * `UNKNOWN` (not decided, no difference found) passes silently.
//!
//! `SIR_TV_STRICT=unconfirmed` makes `UNCONFIRMED` an error, `SIR_TV_STRICT=1` both.
//!
//! Settings: `SIR_TV_K` (loop bound, default 4), `SIR_TV_TIMEOUT_MS` (per query, default
//! 30000), `SIR_TV_REPORT=<file>` (summary appended at the end), `SIR_TV_ONLY=mir|sir`.

pub mod mir;

use sharc_cc::hooks::{self, Event, PassObserver};
use sir::{Function, Module};
use sir_tv::{validate_with, Config, Pair, Side, Verdict};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::{Arc, Mutex};
use std::time::Instant;

/// What fails the compilation besides a counterexample (`SIR_TV_STRICT`), each with what the
/// one before it does.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Strict {
    #[default]
    No,
    /// `unconfirmed`: a difference that nothing confirmed.
    Unconfirmed,
    /// `1`: a step that was not decided, too.
    Unknown,
}

impl Strict {
    // TRLC-LINKS: REQ-TC-100
    /// The setting's value `v`; any other value is an error, so that no misspelt one passes.
    pub fn parse(v: &str) -> Result<Strict, String> {
        match v {
            "" | "0" => Ok(Strict::No),
            "unconfirmed" => Ok(Strict::Unconfirmed),
            "1" => Ok(Strict::Unknown),
            _ => Err(format!("SIR_TV_STRICT={v}: not 0, unconfirmed or 1")),
        }
    }
}

/// Counts per pass.
#[derive(Clone, Debug, Default)]
pub struct PassStats {
    pub unchanged: u32,
    pub proven: u32,
    pub proven_up_to: u32,
    pub cex: u32,
    pub unconfirmed: u32,
    pub unknown: u32,
    pub ms: u128,
}

#[derive(Default, Debug)]
pub struct Stats {
    pub passes: BTreeMap<String, PassStats>,
    pub unknown: Vec<String>,
    /// Each once (a function is compiled several times when variants are weighed).
    pub unconfirmed: BTreeSet<String>,
    pub cex: Vec<String>,
}

#[derive(Debug)]
pub struct Validator {
    pub cfg: Config,
    pub strict: Strict,
    pub stats: Mutex<Stats>,
    out_dir: String,
}

// TRLC-LINKS: REQ-TC-100
fn env_num<T: std::str::FromStr>(k: &str, d: T) -> T {
    std::env::var(k)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(d)
}

/// One function-level step: the pass, and the function before and after it with the
/// modules they are in.
#[derive(Clone, Copy, Debug)]
pub struct Step<'a> {
    pub pass: &'a str,
    pub mb: &'a Module,
    pub before: &'a Function,
    pub ma: &'a Module,
    pub after: &'a Function,
    /// The pass's witness (untrusted hints for the unbounded proof), if any.
    pub witness: Option<&'a sir::witness::Witness>,
}

/// A machine-IR step: the stage, the function before and after it.
type MirStep<'a> = (&'a str, &'a sharc_cc::mir::MFunc, &'a sharc_cc::mir::MFunc);

// TRLC-LINKS: REQ-TC-100
/// Counts a verdict and its time.
fn record(e: &mut PassStats, v: &Verdict, ms: u128) {
    e.ms += ms;
    match v {
        Verdict::Proven => e.proven += 1,
        Verdict::ProvenUpTo(_) => e.proven_up_to += 1,
        Verdict::Counterexample(_) => e.cex += 1,
        Verdict::Unconfirmed(..) => e.unconfirmed += 1,
        Verdict::Unknown(_) => e.unknown += 1,
    }
}

// TRLC-LINKS: REQ-TC-101
/// Whether `SIR_TV_DUMP` asks for this step's test case (`pass:function` or `all`).
fn dump_wanted(s: &Step) -> bool {
    std::env::var("SIR_TV_DUMP")
        .is_ok_and(|d| d == format!("{}:{}", s.pass, s.before.name) || d == "all")
}

// TRLC-LINKS: REQ-TC-101
/// The module with `f` in place of its function of the same name (or added).
fn with_func(m: &Module, f: &Function) -> Module {
    let mut m = m.clone();
    match m.funcs.iter_mut().find(|g| g.name == f.name) {
        Some(g) => *g = f.clone(),
        None => m.funcs.push(f.clone()),
    }
    m
}

// TRLC-LINKS: REQ-TC-100
fn mir_verbose((stage, before, after): MirStep, v: &Option<mir::MirVerdict>, ms: u128) {
    eprintln!("sir-tv: mir {} {}: {:?} ({} ms)", stage, before.name, v, ms);
    if std::env::var_os("SIR_TV_VERBOSE_MIR").is_some() {
        eprintln!("{}\n----\n{}", before.listing(), after.listing());
    }
}

impl Default for Validator {
    // TRLC-LINKS: REQ-TC-100
    fn default() -> Self {
        Validator::new()
    }
}

impl Validator {
    // TRLC-LINKS: REQ-TC-100
    pub fn new() -> Validator {
        let cfg = Config {
            k: env_num("SIR_TV_K", 4),
            timeout_ms: env_num("SIR_TV_TIMEOUT_MS", 30_000),
            ..Config::default()
        };
        Validator {
            cfg,
            strict: Strict::parse(&std::env::var("SIR_TV_STRICT").unwrap_or_default())
                .unwrap_or_else(|e| panic!("{e}")),
            stats: Mutex::new(Stats::default()),
            out_dir: std::env::var("SIR_TV_OUT").unwrap_or_else(|_| {
                std::env::temp_dir()
                    .join("sir-tv-failures")
                    .to_string_lossy()
                    .into_owned()
            }),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Validates one function-level step and records it.
    pub fn check(&self, s: &Step, cfg: Config) -> Result<(), String> {
        if self.note_unchanged(s) {
            return Ok(());
        }
        let t = Instant::now();
        let p = Pair {
            before: Side {
                m: s.mb,
                f: s.before,
            },
            after: Side {
                m: s.ma,
                f: s.after,
            },
        };
        let v = validate_with(p, cfg, s.witness);
        let ms = t.elapsed().as_millis();
        if std::env::var_os("SIR_TV_VERBOSE").is_some() {
            eprintln!("sir-tv: {} {}: {} ({} ms)", s.pass, s.before.name, v, ms);
        }
        let mut st = self.stats.lock().unwrap();
        record(st.passes.entry(s.pass.to_string()).or_default(), &v, ms);
        if dump_wanted(s) {
            let path = self.write_case(s, &v);
            eprintln!("sir-tv: wrote {}", path);
        }
        self.outcome(s, v, &mut st)
    }

    // TRLC-LINKS: REQ-TC-100
    /// Counts a step that left the function unchanged (no solver call); true if it did.
    fn note_unchanged(&self, s: &Step) -> bool {
        let mut st = self.stats.lock().unwrap();
        let e = st.passes.entry(s.pass.to_string()).or_default();
        let same = s.before == s.after;
        if same {
            e.unchanged += 1;
        }
        same
    }

    // ENGMODEL-LINKS: STATE-TV-COUNTEREXAMPLE
    // TRLC-LINKS: REQ-TC-100, REQ-TC-101
    /// The result of a validated step: a counterexample fails, the others only when strict;
    /// a difference, confirmed or not, writes its test case.
    fn outcome(&self, s: &Step, v: Verdict, st: &mut Stats) -> Result<(), String> {
        match v {
            Verdict::Counterexample(_) => {
                let path = self.write_case(s, &v);
                let msg = format!("{} ({}); test case {}", v, s.before.name, path);
                st.cex.push(format!("{}: {}", s.pass, msg));
                Err(msg)
            }
            Verdict::Unconfirmed(..) => {
                let path = self.write_case(s, &v);
                let what = format!("{} {}: {v}", s.pass, s.before.name);
                self.unconfirmed((what, &path), st)
            }
            Verdict::Unknown(w) => {
                let what = format!("{} {}: {w}", s.pass, s.before.name);
                self.unknown(what, st)
            }
            Verdict::Proven | Verdict::ProvenUpTo(_) => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Records a step that was not decided.
    fn unknown(&self, what: String, st: &mut Stats) -> Result<(), String> {
        let fails = self.strict >= Strict::Unknown;
        let r = fails.then(|| Err(format!("UNKNOWN: {what}")));
        st.unknown.push(what);
        r.unwrap_or(Ok(()))
    }

    // TRLC-LINKS: REQ-TC-100
    /// Records a difference that nothing confirmed, with its test case at `path`: an error
    /// when strict, else a warning, once for each text.
    fn unconfirmed(&self, (what, path): (String, &str), st: &mut Stats) -> Result<(), String> {
        let text = format!("{what}; the pass may be wrong; test case {path}");
        let new = st.unconfirmed.insert(what);
        if self.strict >= Strict::Unconfirmed {
            return Err(text);
        }
        if new {
            sharc_cc::driver::say(&format!("sharc-cc: warning: {text}"));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-100
    /// Validates a machine-IR layout step ([`mir::check`]).
    pub fn check_mir(
        &self,
        stage: &str,
        before: &sharc_cc::mir::MFunc,
        after: &sharc_cc::mir::MFunc,
    ) -> Result<(), String> {
        let t = Instant::now();
        let unchanged = before.insts == after.insts;
        let v = if unchanged {
            None
        } else {
            Some(mir::check(before, after, self.cfg.k))
        };
        let ms = t.elapsed().as_millis();
        if std::env::var_os("SIR_TV_VERBOSE").is_some() {
            mir_verbose((stage, before, after), &v, ms);
        }
        let mut st = self.stats.lock().unwrap();
        let e = st.passes.entry(format!("mir:{}", stage)).or_default();
        e.ms += ms;
        match v {
            None => e.unchanged += 1,
            Some(mir::MirVerdict::Proven) => e.proven += 1,
            Some(mir::MirVerdict::Unknown(w)) => {
                e.unknown += 1;
                return self.unknown(format!("mir:{stage} {}: {w}", before.name), &mut st);
            }
            Some(mir::MirVerdict::Unconfirmed(w)) => {
                e.unconfirmed += 1;
                let path = self.write_mir((stage, before, after), &w);
                let what = format!("mir:{stage} {}: UNCONFIRMED: {w}", before.name);
                return self.unconfirmed((what, &path), &mut st);
            }
            Some(mir::MirVerdict::Counterexample(w)) => {
                e.cex += 1;
                let path = self.write_mir((stage, before, after), &w);
                let msg = format!("COUNTEREXAMPLE: {w}; listing {path}");
                st.cex.push(format!("mir:{}: {}", stage, msg));
                return Err(msg);
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-101
    /// Writes the listings of a machine-IR step with the difference `w`; the file.
    fn write_mir(&self, (stage, before, after): MirStep, w: &str) -> String {
        let _ = std::fs::create_dir_all(&self.out_dir);
        let path = format!(
            "{}/{}-{}-{}.mir.txt",
            self.out_dir,
            before.name.trim_start_matches('_'),
            stage,
            std::process::id()
        );
        let _ = std::fs::write(
            &path,
            format!(
                "; {}\n; ---- before ----\n{}\n; ---- after ----\n{}\n",
                w,
                before.listing(),
                after.listing()
            ),
        );
        path
    }

    // ENGMODEL-LINKS: IF-TC-TV-API, FLOW-TC-VALIDATE, DO-TC-TV-CASE
    // TRLC-LINKS: REQ-TC-101
    fn write_case(&self, s: &Step, v: &Verdict) -> String {
        let _ = std::fs::create_dir_all(&self.out_dir);
        let mut text = String::new();
        let _ = writeln!(text, "; translation validation: a difference");
        let _ = writeln!(text, "; pass: {}", s.pass);
        let _ = writeln!(text, "; function: {}", s.before.name);
        for l in v.to_string().lines() {
            let _ = writeln!(text, "; {}", l);
        }
        let _ = writeln!(text, "; ---- before the pass ----");
        text.push_str(&with_func(s.mb, s.before).to_string());
        let _ = writeln!(text, "; ---- after the pass: the .after.sir file ----");
        let name = format!(
            "{}/{}-{}-{}.sir",
            self.out_dir,
            s.before.name.trim_start_matches('_'),
            s.pass,
            std::process::id()
        );
        let _ = std::fs::write(&name, text);
        let _ = std::fs::write(
            name.replace(".sir", ".after.sir"),
            with_func(s.ma, s.after).to_string(),
        );
        name
    }

    // TRLC-LINKS: REQ-TC-100
    /// A human-readable summary.
    pub fn summary(&self) -> String {
        let st = self.stats.lock().unwrap();
        let mut s = String::new();
        let _ = writeln!(
            s,
            "{:<22} {:>9} {:>7} {:>9} {:>4} {:>11} {:>7} {:>9}",
            "pass", "unchanged", "proven", "up-to-k", "cex", "unconfirmed", "unknown", "ms"
        );
        for (p, e) in &st.passes {
            let _ = writeln!(
                s,
                "{:<22} {:>9} {:>7} {:>9} {:>4} {:>11} {:>7} {:>9}",
                p, e.unchanged, e.proven, e.proven_up_to, e.cex, e.unconfirmed, e.unknown, e.ms
            );
        }
        for c in &st.cex {
            let _ = writeln!(s, "counterexample: {}", c);
        }
        for u in &st.unconfirmed {
            let _ = writeln!(s, "unconfirmed: {}", u);
        }
        for u in &st.unknown {
            let _ = writeln!(s, "unknown: {}", u);
        }
        s
    }

    // TRLC-LINKS: REQ-TC-100
    /// Appends the summary to `SIR_TV_REPORT`, if set.
    pub fn finish(&self) {
        if let Ok(p) = std::env::var("SIR_TV_REPORT") {
            use std::io::Write as _;
            if let Ok(mut f) = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(p)
            {
                let _ = f.write_all(self.summary().as_bytes());
            }
        }
    }
}

impl Validator {
    // TRLC-LINKS: REQ-TC-100
    /// A module-level step, checked per changed function (`inline_calls` with calls to
    /// defined functions expanded as deep as they nest).
    fn check_module(&self, pass: &str, before: &Module, after: &Module) -> Result<(), String> {
        let cfg = Config {
            expand_calls: if pass == "inline_calls" {
                call_depth(before).max(1)
            } else {
                0
            },
            ..self.cfg
        };
        for fa in &after.funcs {
            let Some(fb) = before.func(&fa.name) else {
                continue;
            };
            let s = Step {
                pass,
                mb: before,
                before: fb,
                ma: after,
                after: fa,
                witness: None,
            };
            self.check(&s, cfg)?;
        }
        Ok(())
    }
}

/// Deepest expansion of calls for `inline_calls` (nesting beyond it stays opaque: UNKNOWN,
/// never a wrong verdict).
pub const EXPAND_MAX: u32 = 6;

// TRLC-LINKS: REQ-TC-100, REQ-TC-523
/// Levels of calls between functions defined in `m` on its longest call chain (1: a
/// function calls a defined leaf), at most [`EXPAND_MAX`]; recursion counts as the bound.
pub fn call_depth(m: &Module) -> u32 {
    let mut memo: BTreeMap<&str, u32> = BTreeMap::new();
    m.funcs
        .iter()
        .map(|f| depth_of(m, f, (&mut memo, EXPAND_MAX)))
        .max()
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-523
/// Levels of defined calls below `f`, at most `left` (memoised by name).
fn depth_of<'a>(
    m: &'a Module,
    f: &'a Function,
    (memo, left): (&mut BTreeMap<&'a str, u32>, u32),
) -> u32 {
    if let Some(d) = memo.get(f.name.as_str()) {
        return *d;
    }
    if left == 0 {
        return EXPAND_MAX;
    }
    let mut d = 0;
    for g in defined_callees(m, f) {
        d = d.max(1 + depth_of(m, g, (&mut *memo, left - 1)).min(EXPAND_MAX - 1));
    }
    memo.insert(&f.name, d);
    d
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-523
/// The functions of `m` that `f` calls directly.
fn defined_callees<'a>(m: &'a Module, f: &'a Function) -> impl Iterator<Item = &'a Function> + 'a {
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|i| i.op == sir::Opcode::Call)
        .filter_map(move |i| match &i.imm {
            sir::Imm::Sym(s, _) => m.func(s),
            _ => None,
        })
}

// TRLC-LINKS: REQ-TC-100
/// SIR_TV_ONLY=mir|sir restricts the checks to one level: whether `e` is skipped.
fn skipped(e: &Event) -> bool {
    let only = std::env::var("SIR_TV_ONLY").unwrap_or_default();
    let is_mir = matches!(e, Event::Mir { .. });
    let sir_skipped = only == "mir" && !is_mir;
    sir_skipped || (only == "sir" && is_mir)
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-171, REQ-TC-463, REQ-TC-535
/// The machine-IR stages that are validated.
fn mir_stage(stage: &str) -> bool {
    let only = std::env::var("SIR_TV_STAGE").ok();
    if only.as_deref().is_some_and(|o| o != stage) {
        return false;
    }
    matches!(
        stage,
        "finish_loops"
            | "fill_delay_slots"
            | "pack"
            | "slotfill"
            | "postsched"
            | "windows"
            | "fstream"
            | "sstream"
            | "bundle_finalize"
            | "branch_layout"
            | "fill_from_target"
            | "dagdist"
            | "return_address"
    )
}

impl PassObserver for Validator {
    // ENGMODEL-LINKS: IF-TC-PASS-HOOK, FLOW-TC-VALIDATE, DO-TC-SIR-MODULE, DO-TC-MIR
    // TRLC-LINKS: REQ-TC-100
    fn observe(&self, e: &Event) -> Result<(), String> {
        if skipped(e) {
            return Ok(());
        }
        match e {
            Event::SirFunction {
                pass,
                before,
                after,
                module,
                witness,
            } => {
                let s = Step {
                    pass,
                    mb: module,
                    before,
                    ma: module,
                    after,
                    witness: *witness,
                };
                self.check(&s, self.cfg)
            }
            Event::SirModule {
                pass,
                before,
                after,
            } if *pass != "legalize" => self.check_module(pass, before, after),
            Event::Mir {
                stage,
                before: Some(b),
                after,
            } if mir_stage(stage) => self.check_mir(stage, b, after),
            _ => Ok(()),
        }
    }
}

// TRLC-LINKS: REQ-TC-100
/// Registers a validator under the driver flag `validate` and returns it.
pub fn install() -> Arc<Validator> {
    let v = Arc::new(Validator::new());
    hooks::register_observer("validate", v.clone());
    v
}
