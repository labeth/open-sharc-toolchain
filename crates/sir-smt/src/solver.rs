// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The `z3` binary as a separate process: one SMT-LIB2 script per query.
//!
//! `SIR_SMT_Z3` names the solver binary (default `z3` on the `PATH`); `SIR_SMT_DUMP=<dir>`
//! keeps every script there for inspection.

use crate::term::{Ctx, Sort, T};
use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc;

/// Values of the queried terms in a satisfying assignment (Booleans as 0/1).
#[derive(Clone, Debug, Default)]
pub struct Model {
    pub values: Vec<u128>,
}

#[derive(Clone, Debug)]
pub enum Answer {
    Sat(Model),
    Unsat,
    /// Timeout, resource limit, or no solver.
    Unknown(String),
}

/// A satisfiability query: the conjunction of `assertions` (Boolean terms), the terms whose
/// `values` a model reports, and the time limit.
#[derive(Clone, Copy, Debug)]
pub struct Query<'a> {
    pub assertions: &'a [T],
    pub values: &'a [T],
    pub timeout_ms: u64,
    /// Set when the answer is no longer needed: a running solver process is stopped and
    /// the leg answers `Unknown`.
    pub cancel: Option<&'a AtomicBool>,
}

impl<'a> Query<'a> {
    // TRLC-LINKS: REQ-TC-102
    pub fn new(assertions: &'a [T], values: &'a [T], timeout_ms: u64) -> Query<'a> {
        Query {
            assertions,
            values,
            timeout_ms,
            cancel: None,
        }
    }
}

// TRLC-LINKS: REQ-TC-102, REQ-TC-103
/// The query's assertions plus the declared variable ranges ([`Ctx::ranged_var`]), which
/// the term simplifications rely on: every solver leg asserts them.
fn with_ranges(ctx: &Ctx, q: Query) -> Vec<T> {
    let mut v = q.assertions.to_vec();
    v.extend_from_slice(ctx.range_facts());
    v
}

static SEQ: AtomicU64 = AtomicU64::new(0);

// TRLC-LINKS: REQ-TC-102
/// Keeps a solver input in `SIR_SMT_DUMP` when that is set.
fn dump(ext: &str, text: &str) {
    if let Ok(dir) = std::env::var("SIR_SMT_DUMP") {
        let k = SEQ.fetch_add(1, Ordering::Relaxed);
        let _ = std::fs::create_dir_all(&dir);
        let _ = std::fs::write(
            format!("{}/q{}-{}.{}", dir, std::process::id(), k, ext),
            text,
        );
    }
}

/// Largest CNF handed to the SAT solver.
pub const MAX_CLAUSES: usize = 8_000_000;

// TRLC-LINKS: REQ-TC-102
/// True if the solver binary can be started.
/// True if the solvers of the default legs (z3 for SAT, cvc5) can be started.
/// With `SIR_SMT_REQUIRE=1` (CI) a missing solver is an error instead of a skipped test.
pub fn available() -> bool {
    let ok = runs(&solver_path(), "-version") && runs(&cvc5_path(), "--version");
    assert!(
        ok || !std::env::var("SIR_SMT_REQUIRE").is_ok_and(|v| v == "1"),
        "SIR_SMT_REQUIRE=1 but z3 or cvc5 cannot be started"
    );
    ok
}

// TRLC-LINKS: REQ-TC-102
fn runs(bin: &str, arg: &str) -> bool {
    Command::new(bin)
        .arg(arg)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

// TRLC-LINKS: REQ-TC-102
fn cvc5_path() -> String {
    std::env::var("SIR_SMT_CVC5").unwrap_or_else(|_| "cvc5".into())
}

// TRLC-LINKS: REQ-TC-102
fn solver_path() -> String {
    std::env::var("SIR_SMT_Z3").unwrap_or_else(|_| "z3".into())
}

// ENGMODEL-LINKS: IF-TC-SMT-API, IF-TC-SMT-SOLVER, FLOW-TC-VALIDATE, FLOW-TC-PROVE-RULES, DO-TC-SMT-QUERY, SM-TC-SMT-LEGS, STATE-SMT-WAITING, DO-TC-SOLVER-ANSWER
// TRLC-LINKS: REQ-TC-102, REQ-TC-229
/// Checks the conjunction of the query's `assertions` (Boolean terms). On `sat`, the values
/// of its `values` (Boolean or bit-vector terms) are returned in order.
///
/// Two independent solvers must agree before `Unsat` is reported (project rule for proof
/// work): by default (1) the terms bit-blasted here ([`crate::blast`]) and solved by `z3`
/// as a plain SAT solver (`z3 -dimacs`), and (2) `cvc5` on the SMT-LIB2 text. The
/// word-level simplifier of some z3 builds is unsound (Fedora z3 4.15.8 mis-folds
/// `(bvneg c)` for constants of 32 or more bits with the top bit set; regression test
/// `known_bad_z3_query`), so z3 is never trusted as an SMT solver. `SIR_SMT_SOLVERS`
/// selects the legs (comma list of `sat`, `cvc5`, `z3smt`). The first leg that answers
/// `sat` wins: its model is returned (the caller replays it concretely) and the other legs
/// are stopped. Any leg that cannot decide gives `Unknown`.
pub fn check(ctx: &Ctx, q: Query) -> Answer {
    let legs = std::env::var("SIR_SMT_SOLVERS").unwrap_or_else(|_| "sat,cvc5".into());
    let legs: Vec<String> = legs.split(',').map(|x| x.trim().to_string()).collect();
    let stop = AtomicBool::new(false);
    let q = Query {
        cancel: Some(&stop),
        ..q
    };
    let answers: Vec<(String, Answer)> = std::thread::scope(|sc| {
        let (tx, rx) = mpsc::channel();
        for l in &legs {
            let tx = tx.clone();
            sc.spawn(move || {
                let _ = tx.send((l.clone(), run_leg(ctx, q, l)));
            });
        }
        drop(tx);
        collect_answers(&rx, &stop)
    });
    combine(answers)
}

// ENGMODEL-LINKS: EVT-SM-SMT-LEG-UNSAT, EVT-SM-SMT-LEG-UNKNOWN
// TRLC-LINKS: REQ-TC-102, REQ-TC-229
/// One solver leg by name.
fn run_leg(ctx: &Ctx, q: Query, leg: &str) -> Answer {
    match leg {
        "sat" => check_sat(ctx, q),
        "cvc5" => check_smtlib(ctx, q, Smt::Cvc5),
        "z3smt" => check_smtlib(ctx, q, Smt::Z3),
        o => Answer::Unknown(format!("unknown solver leg {}", o)),
    }
}

// ENGMODEL-LINKS: TR-SMT-SAT, EVT-SM-SMT-LEG-SAT, STATE-SMT-SAT, TR-SMT-UNSAT-LEG, TR-SMT-UNKNOWN-LEG
// TRLC-LINKS: REQ-TC-102, REQ-TC-229
/// The legs' answers as they arrive. The first `sat` decides (the caller replays its model
/// concretely, so a wrong `sat` can only end in `Unknown`): the other legs are stopped and
/// their answers dropped, since `Unsat` needs every leg.
fn collect_answers(
    rx: &mpsc::Receiver<(String, Answer)>,
    stop: &AtomicBool,
) -> Vec<(String, Answer)> {
    let mut answers = Vec::new();
    for a in rx.iter() {
        if matches!(a.1, Answer::Sat(_)) {
            stop.store(true, Ordering::Relaxed);
            return vec![a];
        }
        answers.push(a);
    }
    answers
}

// ENGMODEL-LINKS: TR-SMT-ALL-UNSAT, TR-SMT-UNDECIDED, STATE-SMT-UNSAT, STATE-SMT-UNKNOWN, EVT-SM-SMT-ALL-ANSWERED
// TRLC-LINKS: REQ-TC-102, REQ-TC-229
fn combine(answers: Vec<(String, Answer)>) -> Answer {
    let sat: Vec<&(String, Answer)> = answers
        .iter()
        .filter(|a| matches!(a.1, Answer::Sat(_)))
        .collect();
    let unsat: Vec<&String> = answers
        .iter()
        .filter(|a| matches!(a.1, Answer::Unsat))
        .map(|a| &a.0)
        .collect();
    if !sat.is_empty() && !unsat.is_empty() {
        return Answer::Unknown(format!(
            "solvers disagree: {} sat, {} unsat",
            sat.iter()
                .map(|a| a.0.as_str())
                .collect::<Vec<_>>()
                .join("+"),
            unsat
                .iter()
                .map(|a| a.as_str())
                .collect::<Vec<_>>()
                .join("+")
        ));
    }
    if let Some(a) = sat.first() {
        return a.1.clone();
    }
    if !answers.is_empty() && unsat.len() == answers.len() {
        return Answer::Unsat;
    }
    let why: Vec<String> = answers
        .iter()
        .filter_map(|(l, a)| match a {
            Answer::Unknown(w) => Some(format!("{}: {}", l, w)),
            _ => None,
        })
        .collect();
    Answer::Unknown(why.join("; "))
}

/// SMT solvers that read SMT-LIB2 text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Smt {
    Z3,
    Cvc5,
}

// TRLC-LINKS: REQ-TC-102
/// Bit-blasts and runs the SAT solver.
pub fn check_sat(ctx: &Ctx, q: Query) -> Answer {
    let asserted = with_ranges(ctx, q);
    let q = Query {
        assertions: &asserted,
        ..q
    };
    let mut b = crate::blast::Blaster::new(ctx);
    let Some(units) = assertion_units(&mut b, q.assertions) else {
        return Answer::Unsat;
    };
    let qbits: Vec<Vec<crate::blast::Lit>> = q.values.iter().map(|t| b.bits(*t)).collect();
    // Memory budget: a formula this large is UNKNOWN rather than a process that grows.
    if b.cnf.clauses.len() > MAX_CLAUSES {
        return Answer::Unknown(format!("more than {} clauses", MAX_CLAUSES));
    }
    let start = std::time::Instant::now();
    // Lazy congruence: solve, add the congruence constraints the model violates, repeat.
    for _round in 0..64 {
        let left = q
            .timeout_ms
            .saturating_sub(start.elapsed().as_millis() as u64);
        if left == 0 {
            return Answer::Unknown("SAT solver: timeout".into());
        }
        let model = match sat_round(&b, &units, (left, q.cancel)) {
            Ok(m) => m,
            Err(a) => return a,
        };
        if b.refine(&model) == 0 {
            return Answer::Sat(Model {
                values: qbits
                    .iter()
                    .map(|q| crate::blast::value(q, &model))
                    .collect(),
            });
        }
    }
    Answer::Unknown("congruence refinement did not converge".into())
}

// TRLC-LINKS: REQ-TC-102
/// The literals of the assertions, or `None` when one is the constant false.
fn assertion_units(b: &mut crate::blast::Blaster, assertions: &[T]) -> Option<Vec<i32>> {
    let mut units = Vec::new();
    for a in assertions {
        let l = b.bits(*a)[0];
        if l == -1 {
            return None;
        }
        units.push(l);
    }
    Some(units)
}

// TRLC-LINKS: REQ-TC-102
/// One SAT run on the clauses so far: a model that satisfies them, or the final answer.
fn sat_round(
    b: &crate::blast::Blaster,
    units: &[i32],
    (left, cancel): (u64, Option<&AtomicBool>),
) -> Result<Vec<bool>, Answer> {
    let text = b.dimacs(units);
    let model = match run_sat(&text, (left, cancel), b.cnf.nvars as usize) {
        Ok(Some(m)) => m,
        Ok(None) => return Err(Answer::Unsat),
        Err(e) => return Err(Answer::Unknown(e)),
    };
    if !satisfies(&b.cnf.clauses, units, &model) {
        return Err(Answer::Unknown(
            "SAT model does not satisfy the clauses".into(),
        ));
    }
    Ok(model)
}

// TRLC-LINKS: REQ-TC-102
/// Whether `model` satisfies every clause and every unit.
fn satisfies(clauses: &[Vec<i32>], units: &[i32], model: &[bool]) -> bool {
    let holds = |l: &i32| model[l.unsigned_abs() as usize] == (*l > 0);
    clauses.iter().all(|cl| cl.iter().any(holds)) && units.iter().all(holds)
}

// TRLC-LINKS: REQ-TC-102, REQ-TC-895
/// Runs the SAT solver (`z3 -dimacs`) on a DIMACS CNF `text` of `nvars` variables within
/// `timeout_ms`: `Ok(Some(model))` (indexed by variable, entry 0 unused), `Ok(None)` for
/// unsatisfiable, `Err` on a timeout or no solver. For callers with their own encoding
/// (sharc-ksyn's exact modulo schedule); the model is the solver's, so the caller checks it.
pub fn solve_dimacs(
    text: &str,
    timeout_ms: u64,
    nvars: usize,
) -> Result<Option<Vec<bool>>, String> {
    run_sat(text, (timeout_ms, None), nvars)
}

// TRLC-LINKS: REQ-TC-102
/// One SAT solver run: `Ok(Some(model))`, `Ok(None)` for unsatisfiable.
fn run_sat(
    text: &str,
    (timeout_ms, cancel): (u64, Option<&AtomicBool>),
    nvars: usize,
) -> Result<Option<Vec<bool>>, String> {
    dump("cnf", text);
    let hard = timeout_ms.div_ceil(1000).max(1);
    let mut cmd = Command::new(solver_path());
    cmd.arg("-dimacs").arg("-in").arg(format!("-T:{}", hard));
    let out = run_smt(cmd, text.to_string(), cancel)
        .map_err(|e| format!("cannot start {}: {}", solver_path(), e))?
        .map_err(|e| format!("solver: {}", e))?;
    if out.status.code().is_none() && cancel.is_some_and(|c| c.load(Ordering::Relaxed)) {
        return Err("stopped: another solver answered sat".into());
    }
    parse_dimacs(&String::from_utf8_lossy(&out.stdout), nvars)
}

// TRLC-LINKS: REQ-TC-102
/// Sends SMT-LIB2 text to `z3 -in` or `cvc5`.
pub fn check_smtlib(ctx: &Ctx, q: Query, which: Smt) -> Answer {
    let asserted = with_ranges(ctx, q);
    let q = Query {
        assertions: &asserted,
        ..q
    };
    let s = smtlib_script(ctx, q);
    dump("smt2", &s);
    let out = match run_smt(solver_command(which, q.timeout_ms), s, q.cancel) {
        Ok(o) => o,
        Err(e) => return Answer::Unknown(format!("cannot start {:?}: {}", which, e)),
    };
    let out = match out {
        Ok(o) => o,
        Err(e) => return Answer::Unknown(format!("solver: {}", e)),
    };
    read_answer(&out, q.values.len())
}

// TRLC-LINKS: REQ-TC-102
/// The SMT-LIB2 script of a query: definitions, assertions, `check-sat` and `get-value`.
fn smtlib_script(ctx: &Ctx, q: Query) -> String {
    let mut roots = q.assertions.to_vec();
    roots.extend_from_slice(q.values);
    let (defs, names) = ctx.emit(&roots);
    let mut s = String::new();
    s.push_str("(set-logic ALL)\n(set-option :produce-models true)\n");
    s.push_str(&defs);
    for n in &names[..q.assertions.len()] {
        s.push_str(&format!("(assert {})\n", n));
    }
    s.push_str("(check-sat)\n");
    let qn = &names[q.assertions.len()..];
    if !qn.is_empty() {
        s.push_str(&format!("(get-value ({}))\n", qn.join(" ")));
    }
    s
}

// TRLC-LINKS: REQ-TC-102
fn solver_command(which: Smt, timeout_ms: u64) -> Command {
    match which {
        Smt::Z3 => {
            let mut c = Command::new(solver_path());
            c.arg("-in")
                .arg("-smt2")
                .arg(format!("-t:{}", timeout_ms.max(1)))
                .arg(format!("-T:{}", timeout_ms / 1000 + 5));
            c
        }
        Smt::Cvc5 => {
            let mut c = Command::new(cvc5_path());
            // Constant arrays (the zeroed local memory) need the extended array solver.
            c.arg("--lang=smt2")
                .arg("--arrays-exp")
                .arg(format!("--tlimit={}", timeout_ms.max(1)));
            c
        }
    }
}

// TRLC-LINKS: REQ-TC-102
/// Runs the solver on the script: `Err` when it cannot start, else its output (or the
/// error of waiting for it). The process is killed once `cancel` is set.
fn run_smt(
    mut cmd: Command,
    s: String,
    cancel: Option<&AtomicBool>,
) -> std::io::Result<std::io::Result<std::process::Output>> {
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut stdin = child.stdin.take().expect("stdin");
    // Feed the input from a thread so a solver that stops early cannot block us.
    let feeder = std::thread::spawn(move || {
        let _ = stdin.write_all(s.as_bytes());
    });
    let out = match cancel {
        Some(c) => wait_or_cancel(child, c),
        None => child.wait_with_output(),
    };
    let _ = feeder.join();
    Ok(out)
}

// TRLC-LINKS: REQ-TC-102
/// Waits for the child (reading its output on threads), killing it once `cancel` is set.
fn wait_or_cancel(
    mut child: std::process::Child,
    cancel: &AtomicBool,
) -> std::io::Result<std::process::Output> {
    let out = drain(child.stdout.take());
    let err = drain(child.stderr.take());
    let status = loop {
        if let Some(st) = child.try_wait()? {
            break st;
        }
        if cancel.load(Ordering::Relaxed) {
            let _ = child.kill();
            break child.wait()?;
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    };
    Ok(std::process::Output {
        status,
        stdout: out.join().unwrap_or_default(),
        stderr: err.join().unwrap_or_default(),
    })
}

// TRLC-LINKS: REQ-TC-102
/// Reads a child's pipe to the end on a thread.
fn drain<R: std::io::Read + Send + 'static>(r: Option<R>) -> std::thread::JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut v = Vec::new();
        if let Some(mut r) = r {
            let _ = r.read_to_end(&mut v);
        }
        v
    })
}

// TRLC-LINKS: REQ-TC-102
/// The answer in an SMT solver's output, with `n` queried values on `sat`.
fn read_answer(out: &std::process::Output, n: usize) -> Answer {
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    let mut lines = text.splitn(2, '\n');
    let first = lines.next().unwrap_or("").trim();
    match first {
        "unsat" => Answer::Unsat,
        "sat" => {
            let rest = lines.next().unwrap_or("");
            match parse_values(rest, n) {
                Some(values) => Answer::Sat(Model { values }),
                None => Answer::Unknown(format!("cannot read the model: {}", rest.trim())),
            }
        }
        "unknown" | "timeout" => Answer::Unknown("solver timeout or incomplete".into()),
        _ => Answer::Unknown(format!(
            "solver output: {} {}",
            text.trim(),
            String::from_utf8_lossy(&out.stderr).trim()
        )),
    }
}

// TRLC-LINKS: REQ-TC-102
/// Reads a DIMACS SAT solver answer ("s ..." and "v ..." lines): `Ok(Some(model))`,
/// `Ok(None)` for unsatisfiable, `Err` otherwise. Literals outside `1..=nvars` are ignored.
pub fn parse_dimacs(out: &str, nvars: usize) -> Result<Option<Vec<bool>>, String> {
    let mut model = vec![false; nvars + 1];
    let mut status = None;
    for line in out.lines() {
        let line = line.trim();
        if let Some(s) = line.strip_prefix("s ") {
            status = Some(s.trim().to_string());
        } else if let Some(v) = line.strip_prefix("v ") {
            read_model_line(v, &mut model);
        }
    }
    match status.as_deref() {
        Some("UNSATISFIABLE") => Ok(None),
        Some("SATISFIABLE") => Ok(Some(model)),
        _ => Err(format!(
            "SAT solver: {}",
            out.lines().next().unwrap_or("no answer (timeout)")
        )),
    }
}

// TRLC-LINKS: REQ-TC-102
/// Sets the true variables of one "v ..." line of a DIMACS model.
fn read_model_line(v: &str, model: &mut [bool]) {
    for x in v.split_whitespace() {
        let Ok(l) = x.parse::<i64>() else {
            continue;
        };
        if l > 0 && (l as u64) < model.len() as u64 {
            model[l as usize] = true;
        }
    }
}

/// A minimal s-expression.
#[derive(Debug, Clone, PartialEq)]
enum Sx {
    Atom(String),
    List(Vec<Sx>),
}

/// The state of [`parse_sx`]: the open lists and the atom being read.
struct SxParser {
    stack: Vec<Vec<Sx>>,
    cur: String,
    in_bar: bool,
}

impl SxParser {
    // TRLC-LINKS: REQ-TC-102
    fn flush(&mut self) {
        if !self.cur.is_empty() {
            self.stack
                .last_mut()
                .unwrap()
                .push(Sx::Atom(std::mem::take(&mut self.cur)));
        }
    }

    // TRLC-LINKS: REQ-TC-102
    /// Reads one character; `None` on an unbalanced `)`.
    fn push(&mut self, c: char) -> Option<()> {
        if self.in_bar {
            self.cur.push(c);
            self.in_bar = c != '|';
            return Some(());
        }
        match c {
            '(' => {
                self.flush();
                self.stack.push(Vec::new());
            }
            ')' => {
                self.flush();
                let l = self.stack.pop()?;
                self.stack.last_mut()?.push(Sx::List(l));
            }
            '|' => {
                self.cur.push(c);
                self.in_bar = true;
            }
            c if c.is_whitespace() => self.flush(),
            c => self.cur.push(c),
        }
        Some(())
    }
}

// TRLC-LINKS: REQ-TC-102
fn parse_sx(s: &str) -> Option<Vec<Sx>> {
    let mut p = SxParser {
        stack: vec![Vec::new()],
        cur: String::new(),
        in_bar: false,
    };
    for c in s.chars() {
        p.push(c)?;
    }
    p.flush();
    if p.stack.len() != 1 {
        return None;
    }
    p.stack.pop()
}

// TRLC-LINKS: REQ-TC-102
fn value_of(x: &Sx) -> Option<u128> {
    match x {
        Sx::Atom(a) => atom_value(a),
        Sx::List(l) => indexed_value(l),
    }
}

// TRLC-LINKS: REQ-TC-102
/// `true`, `false`, `#x..` or `#b..`.
fn atom_value(a: &str) -> Option<u128> {
    match a {
        "true" => Some(1),
        "false" => Some(0),
        _ if a.starts_with("#x") => u128::from_str_radix(&a[2..], 16).ok(),
        _ if a.starts_with("#b") => u128::from_str_radix(&a[2..], 2).ok(),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-102
/// `(_ bvN w)`.
fn indexed_value(l: &[Sx]) -> Option<u128> {
    if l.len() != 3 || l[0] != Sx::Atom("_".into()) {
        return None;
    }
    match (&l[1], &l[2]) {
        (Sx::Atom(v), Sx::Atom(_)) if v.starts_with("bv") => v[2..].parse().ok(),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-102
/// Reads the answer to `(get-value (t1 .. tn))`: the n values (Booleans as 0/1), or
/// `None` if the text is not such an answer.
pub fn parse_values(s: &str, n: usize) -> Option<Vec<u128>> {
    if n == 0 {
        return Some(Vec::new());
    }
    let top = parse_sx(s)?;
    let Sx::List(pairs) = top.first()? else {
        return None;
    };
    if pairs.len() != n {
        return None;
    }
    pairs
        .iter()
        .map(|p| match p {
            Sx::List(kv) if kv.len() == 2 => value_of(&kv[1]),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-102
/// Convenience: is `t` (Boolean) valid, i.e. is its negation unsatisfiable?
pub fn prove(ctx: &mut Ctx, t: T, timeout_ms: u64) -> Answer {
    assert_eq!(ctx.sort(t), Sort::Bool);
    let n = ctx.not(t);
    check(ctx, Query::new(&[n], &[], timeout_ms))
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-102
    #[test]
    fn values() {
        assert_eq!(
            parse_values("((t1 #x0000002a) (x true) (|a b| (_ bv7 32)))", 3),
            Some(vec![42, 1, 7])
        );
    }

    // TRLC-LINKS: REQ-TC-102, REQ-TC-229
    /// The query the Fedora z3 4.15.8 SMT front end answers `unsat` (wrongly): every leg used
    /// for proofs must answer `sat`.
    #[test]
    fn known_bad_z3_query() {
        if !available() {
            eprintln!("solvers not found; skipped");
            return;
        }
        let mut c = Ctx::new();
        let a = c.var("a", Sort::Bv(32));
        let k40 = c.bv(0x40, 32);
        let e1 = c.eq(a, k40);
        let m = c.bv(0xFFFF_FFE0, 32);
        // Built as a node so the builder does not fold it away: (= (bvadd a #xffffffe0) #x20).
        let s = c.add(a, m);
        let k20 = c.bv(0x20, 32);
        let e2 = c.eq(s, k20);
        for leg in [
            check_sat(&c, Query::new(&[e1, e2], &[a], 10_000)),
            check_smtlib(&c, Query::new(&[e1, e2], &[a], 10_000), Smt::Cvc5),
            check(&c, Query::new(&[e1, e2], &[a], 10_000)),
        ] {
            match leg {
                Answer::Sat(m) => assert_eq!(m.values[0], 0x40),
                a => panic!("expected sat, got {:?}", a),
            }
        }
        // And the negated identity is unsat on both legs.
        let ne = c.ne(s, k20);
        // The own bit-blaster + `z3 -dimacs` leg alone (z3 sees only CNF clauses).
        assert!(matches!(
            check_sat(&c, Query::new(&[e1, ne], &[], 10_000)),
            Answer::Unsat
        ));
        assert!(matches!(
            check_smtlib(&c, Query::new(&[e1, ne], &[], 10_000), Smt::Cvc5),
            Answer::Unsat
        ));
        assert!(matches!(
            check(&c, Query::new(&[e1, ne], &[], 10_000)),
            Answer::Unsat
        ));
        // For the record (not asserted): what z3's own SMT front end says.
        eprintln!(
            "z3 smt front end on the known-bad query: {:?}",
            check_smtlib(&c, Query::new(&[e1, e2], &[], 10_000), Smt::Z3)
        );
    }

    // TRLC-LINKS: REQ-TC-102
    /// Constant memories, stores and selects on both legs.
    #[test]
    fn constant_memories() {
        if !available() {
            return;
        }
        let mut c = Ctx::new();
        let a = c.var("a", Sort::Bv(32));
        let z = c.bv(0, 32);
        let m = c.mem_const(z);
        let one = c.bv(1, 32);
        let m2 = c.store(m, a, one);
        let five = c.bv(5, 32);
        let r = c.select(m2, five);
        let ne5 = c.ne(a, five);
        let bad = c.ne(r, z);
        assert!(matches!(
            check(&c, Query::new(&[ne5, bad], &[], 10_000)),
            Answer::Unsat
        ));
        let e5 = c.eq(a, five);
        assert!(matches!(
            check(&c, Query::new(&[e5, bad], &[a], 10_000)),
            Answer::Sat(_)
        ));
    }

    // TRLC-LINKS: REQ-TC-102
    #[test]
    fn solve_small() {
        if !available() {
            eprintln!("z3 not found; skipped");
            return;
        }
        let mut c = Ctx::new();
        let x = c.var("x", Sort::Bv(32));
        let k = c.bv(7, 32);
        let p = c.mul(x, k);
        let v = c.bv(21, 32);
        let e = c.eq(p, v);
        match check(&c, Query::new(&[e], &[x], 10_000)) {
            Answer::Sat(m) => assert_eq!(m.values[0] as u32 * 7, 21),
            a => panic!("{:?}", a),
        }
        // x * 2 == x + x is valid.
        let two = c.bv(2, 32);
        let a = c.mul(x, two);
        let b = c.add(x, x);
        let e = c.eq(a, b);
        assert!(matches!(prove(&mut c, e, 10_000), Answer::Unsat));
    }

    // TRLC-LINKS: REQ-TC-102, REQ-TC-229
    /// The first `sat` decides and stops the other legs; `unsat` alone never does.
    #[test]
    fn first_sat_stops_the_rest() {
        let stop = AtomicBool::new(false);
        let (tx, rx) = mpsc::channel();
        tx.send(("cvc5".to_string(), Answer::Unsat)).unwrap();
        tx.send(("sat".to_string(), Answer::Sat(Model::default())))
            .unwrap();
        drop(tx);
        let a = collect_answers(&rx, &stop);
        assert!(stop.load(Ordering::Relaxed));
        assert!(matches!(combine(a), Answer::Sat(_)));
        let stop = AtomicBool::new(false);
        let (tx, rx) = mpsc::channel();
        tx.send(("cvc5".to_string(), Answer::Unsat)).unwrap();
        tx.send(("sat".to_string(), Answer::Unknown("timeout".into())))
            .unwrap();
        drop(tx);
        let a = collect_answers(&rx, &stop);
        assert!(!stop.load(Ordering::Relaxed));
        assert!(matches!(combine(a), Answer::Unknown(_)));
    }

    // TRLC-LINKS: REQ-TC-102
    /// A cancelled solver process is killed instead of running to its time limit.
    #[test]
    fn cancel_kills_the_process() {
        let stop = AtomicBool::new(true);
        let t = std::time::Instant::now();
        let mut cmd = Command::new("sleep");
        cmd.arg("30");
        let out = run_smt(cmd, String::new(), Some(&stop)).unwrap().unwrap();
        assert!(!out.status.success());
        assert!(t.elapsed() < std::time::Duration::from_secs(10));
    }
}
