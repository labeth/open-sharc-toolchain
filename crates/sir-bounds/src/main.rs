// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! `sir-bounds` command line.
//!
//! ```text
//! sir-bounds CONFIG [--baseline FILE] [--write-baseline FILE DATE] [--update-baseline FILE] [--all] [--asm FILE.s ...]
//! ```
//!
//! Prints the report (counts per directory, every POSSIBLE-OUT-OF-BOUNDS access with its call
//! path, the assumptions with the accesses that need them). With `--baseline`, fails (exit
//! status 1) on any difference from the accepted list (assumption uses and the POSSIBLE-OUT-OF-BOUNDS
//! accesses whose fixes are pending): a new entry, an entry no longer needed (the list only
//! shrinks), or an entry dated after the list's frozen date.
//! `--all` lists every access with its verdict. `--asm` prints the assembly inventory and
//! the contract (from the configuration) of each C-visible function.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::ExitCode;

use sir_bounds::analyze::{Access, Verdict};
use sir_bounds::config::{AsmAccess, Config};
use sir_bounds::{asmscan, report, run_config};

const USAGE: &str = "usage: sir-bounds CONFIG [--baseline FILE] [--write-baseline FILE DATE] [--update-baseline FILE] [--all] [--asm FILE.s ...]";

const HEADER: &str = "# Accepted findings of sir-bounds: DATE COUNT function | kind | assumption or OOB\n\
                      # reason (no line numbers: moved code keeps its keys). CI fails on a new key,\n\
                      # a count above the listed one, or an entry dated after the frozen date;\n\
                      # counts may only fall (sir-bounds --update-baseline lowers them).\n";

// TRLC-LINKS: REQ-TC-120
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("sir-bounds: {}", e);
            ExitCode::from(2)
        }
    }
}

/// The command line.
#[derive(Default)]
struct Args {
    cfg: Option<String>,
    baseline: Option<String>,
    write: Option<(String, String)>,
    update: Option<String>,
    all: bool,
    asm: Vec<String>,
}

// TRLC-LINKS: REQ-TC-120
/// The argument at `i`, or the error `msg`.
fn arg_at(args: &[String], i: usize, msg: &str) -> Result<String, String> {
    args.get(i).cloned().ok_or_else(|| msg.to_string())
}

impl Args {
    // TRLC-LINKS: REQ-TC-120
    /// Parses the command line; `None` for `--help` (the usage is printed).
    fn parse(args: &[String]) -> Result<Option<Args>, String> {
        let mut a = Args::default();
        let mut i = 0;
        while i < args.len() {
            match a.take(args, i)? {
                Some(next) => i = next,
                None => {
                    println!("{}", USAGE);
                    return Ok(None);
                }
            }
        }
        Ok(Some(a))
    }

    // TRLC-LINKS: REQ-TC-120
    /// Takes the argument at `i` (and its values); the index of the next, `None` for help.
    fn take(&mut self, args: &[String], i: usize) -> Result<Option<usize>, String> {
        match args[i].as_str() {
            "--baseline" | "--write-baseline" | "--update-baseline" => {
                self.take_list(args, i).map(Some)
            }
            "--all" => {
                self.all = true;
                Ok(Some(i + 1))
            }
            "--asm" => {
                let n = args[i + 1..]
                    .iter()
                    .take_while(|a| !a.starts_with("--"))
                    .count();
                self.asm.extend_from_slice(&args[i + 1..i + 1 + n]);
                Ok(Some(i + 1 + n))
            }
            "-h" | "--help" => Ok(None),
            s if self.cfg.is_none() => {
                self.cfg = Some(s.to_string());
                Ok(Some(i + 1))
            }
            s => Err(format!("unexpected argument {}", s)),
        }
    }

    // TRLC-LINKS: REQ-TC-122
    /// The options naming an accepted list.
    fn take_list(&mut self, args: &[String], i: usize) -> Result<usize, String> {
        match args[i].as_str() {
            "--baseline" => {
                self.baseline = Some(arg_at(args, i + 1, "--baseline needs a file")?);
                Ok(i + 2)
            }
            "--write-baseline" => {
                let f = arg_at(args, i + 1, "--write-baseline needs FILE DATE")?;
                let d = arg_at(args, i + 2, "--write-baseline needs FILE DATE")?;
                self.write = Some((f, d));
                Ok(i + 3)
            }
            _ => {
                self.update = Some(arg_at(args, i + 1, "--update-baseline needs a file")?);
                Ok(i + 2)
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-120
fn verdict_text(v: &Verdict) -> String {
    match v {
        Verdict::Proven => "PROVEN-IN-BOUNDS".to_string(),
        Verdict::Needs(s) => format!(
            "NEEDS-ASSUMPTION {}",
            s.iter().cloned().collect::<Vec<_>>().join("; ")
        ),
        Verdict::Oob(w, _) => format!("POSSIBLE-OUT-OF-BOUNDS {}", w),
    }
}

// TRLC-LINKS: REQ-TC-120
fn print_all(results: &[Access]) {
    println!("\n== every access ==");
    for a in results {
        println!(
            "{} {} {:?} {}w: {} [{}]",
            a.loc,
            a.func,
            a.kind,
            a.words,
            verdict_text(&a.verdict),
            a.detail
        );
    }
}

// TRLC-LINKS: REQ-TC-121
/// The contract of an assembly function, as text.
fn contract_text(c: Option<&[AsmAccess]>) -> String {
    match c {
        None => "NO CONTRACT".to_string(),
        Some([]) => "contract: no memory".to_string(),
        Some(v) => format!(
            "contract: {}",
            v.iter()
                .map(|a| format!(
                    "{} a{} [{:?}, {:?}]",
                    if a.write { "writes" } else { "reads" },
                    a.arg,
                    a.lo,
                    a.hi
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

// TRLC-LINKS: REQ-TC-121
/// The inventory of hand-written assembly files with the contract of each function.
fn print_asm(files: &[String], cfg: &Config) -> Result<(), String> {
    println!("\n== hand-written assembly ==");
    for f in files {
        let t = std::fs::read_to_string(f).map_err(|e| format!("{}: {}", f, e))?;
        let name = Path::new(f)
            .file_name()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_default();
        for af in asmscan::scan(&name, &t) {
            println!(
                "{} {}: {} lines, {} DAG accesses ({} post-modify), symbols {:?}, circular {:?}, IOP {:?}, calls {:?}; {}",
                af.file,
                af.name,
                af.lines,
                af.dag,
                af.post_modify,
                af.symbols,
                af.circular,
                af.iop,
                af.calls,
                contract_text(cfg.asm_contract(&af.name))
            );
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-120
fn print_assumptions(cfg: &Config) {
    if cfg.assumptions.is_empty() {
        return;
    }
    println!("\n== accepted assumptions of the configuration ==");
    for x in &cfg.assumptions {
        println!("{} ({}): {}", x.id, x.date, x.text);
    }
}

// TRLC-LINKS: REQ-TC-120
fn print_summary(results: &[Access]) {
    let c = report::counts(results);
    println!(
        "\nsummary: {} accesses, {} PROVEN-IN-BOUNDS ({} of them in unreachable code), {} NEEDS-ASSUMPTION, {} POSSIBLE-OUT-OF-BOUNDS",
        results.len(),
        c.proven,
        c.unreachable,
        c.needs,
        c.oob
    );
}

// TRLC-LINKS: REQ-TC-122
fn write_baseline((f, d): &(String, String), used: &BTreeMap<String, usize>) -> Result<(), String> {
    let mut s = format!("{}frozen {}\n", HEADER, d);
    for (k, n) in used {
        s.push_str(&format!("{} {} {}\n", d, n, k));
    }
    std::fs::write(f, s).map_err(|e| format!("{}: {}", f, e))
}

// TRLC-LINKS: REQ-TC-122
fn update_baseline(f: &str, used: &BTreeMap<String, usize>) -> Result<(), String> {
    let list = std::fs::read_to_string(f).map_err(|e| format!("{}: {}", f, e))?;
    std::fs::write(f, report::lower_baseline(used, &list, HEADER))
        .map_err(|e| format!("{}: {}", f, e))
}

// ENGMODEL-LINKS: STATE-BOUNDS-FAILED, TR-BOUNDS-NEW-USE, TR-BOUNDS-ACCEPTED, TR-BOUNDS-REJECTED, EVT-SM-BOUNDS-USE-NEW, EVT-SM-BOUNDS-COMPARED
// TRLC-LINKS: REQ-TC-122
/// Checks the uses against the accepted list `b`; true when nothing failed.
fn check_baseline(
    b: &str,
    used: &BTreeMap<String, usize>,
    converged: bool,
) -> Result<bool, String> {
    let list = std::fs::read_to_string(b).map_err(|e| format!("{}: {}", b, e))?;
    let (errs, notes) = report::check_baseline(used, &list);
    for e in &errs {
        println!("baseline: FAIL {}", e);
    }
    for n in &notes {
        println!("baseline: notice {}", n);
    }
    if !converged {
        println!("baseline: FAIL the analysis did not converge");
    }
    if errs.is_empty() {
        println!(
            "baseline: ok ({} keys, {} findings; {} notices)",
            used.len(),
            used.values().sum::<usize>(),
            notes.len()
        );
    }
    Ok(errs.is_empty() && converged)
}

// TRLC-LINKS: REQ-TC-122, REQ-TC-1600
/// Writes the lists the command asks for; a check that gave up has nothing to list.
fn write_lists(a: &Args, used: &BTreeMap<String, usize>, converged: bool) -> Result<(), String> {
    let gave_up = "the check gave up at its limit of steps: no list is written";
    let done = || converged.then_some(()).ok_or(gave_up);
    if let Some(w) = &a.write {
        done()?;
        write_baseline(w, used)?;
    }
    if let Some(f) = &a.update {
        done()?;
        update_baseline(f, used)?;
    }
    Ok(())
}

// ENGMODEL-LINKS: IF-TC-BOUNDS-CLI, FLOW-TC-BOUNDS, DO-TC-BOUNDS-BASELINE, DO-TC-BOUNDS-REPORT, SM-TC-BOUNDS-RUN, STATE-BOUNDS-BASELINE, STATE-BOUNDS-PASSED, TR-BOUNDS-UNGATED, EVT-SM-BOUNDS-NO-BASELINE
// TRLC-LINKS: REQ-TC-120, REQ-TC-122
fn run(args: &[String]) -> Result<bool, String> {
    let Some(a) = Args::parse(args)? else {
        return Ok(true);
    };
    let cfg = a.cfg.as_ref().ok_or("no configuration given")?;
    let out = run_config(Path::new(cfg))?;
    print!("{}", report::text(&out.results, &out.notes, &out.header));
    print_assumptions(&out.cfg);
    if a.all {
        print_all(&out.results);
    }
    if !a.asm.is_empty() {
        print_asm(&a.asm, &out.cfg)?;
    }
    print_summary(&out.results);
    let used = report::keys(&out.results);
    write_lists(&a, &used, out.converged)?;
    match &a.baseline {
        Some(b) => check_baseline(b, &used, out.converged),
        None => Ok(true),
    }
}
