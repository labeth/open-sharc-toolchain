// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Differential test of sharc-cc on Faust programs (`sharc-faust difftest`, docs/faust.md): the
//! simulator against x86 builds.
//!
//! For each Faust program the C is generated once (`faust -lang c -single`, made self-contained
//! as by the generator) and a test harness is appended. The harness feeds deterministic signals
//! to every input channel, one after another, each from a cleared DSP state: an impulse, a
//! logarithmic sine sweep (20 Hz to 20 kHz), uniform noise and a Karplus-Strong pluck (110 Hz),
//! under N parameter settings (the defaults, then N-1 drawn uniformly from each slider's range
//! by a fixed generator). Buttons and check boxes are pressed for the first half of each
//! signal. The output of every channel lands in `out[]`.
//!
//! Each program then runs in the simulator, compiled by sharc-cc in each flag set (`sharc-bench
//! FILE --json --host-words`), against sharc-bench's x86 oracle (the same C, binary32 SSE, no
//! contraction, FTZ/DAZ, this toolchain's libm built for x86): `O2` and `Os` must equal it bit
//! for bit. x86 builds against glibc's libm (strict, fast math with reciprocal division, and
//! Faust's binary64 output) measure the program's sensitivity to rounding, which `fast` is
//! judged against. `--via sir` runs the SIR backend's module instead, `--via both` both paths
//! and their word comparison (`sir_vs_c`); `--cpus` adds SHARC+ (`vs_cpu`).

pub mod compare;
pub mod proc;
pub mod program;
mod run;

use crate::json::{self, Value};
use compare::fmt_err;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Mutex};
use std::time::Duration;

/// The class name of every test program.
pub const NAME: &str = "fd";
/// The input signals of the harness.
pub const SIGNALS: usize = 4;
/// The processors, by their short name.
pub const CPUS: &[(&str, &str)] = &[("2146x", "adsp-2146x"), ("2156x", "adsp-2156x")];

/// Compile paths of the test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Via {
    C,
    Sir,
    Both,
}

/// The command line.
#[derive(Clone, Debug)]
pub struct Args {
    pub dsp: Vec<String>,
    pub work: PathBuf,
    pub sets: Vec<String>,
    pub frames: u32,
    pub settings: u32,
    pub jobs: usize,
    pub timeout: Duration,
    pub max_steps: u64,
    pub faust: PathBuf,
    pub faust_sir: PathBuf,
    pub via: Via,
    pub cpus: Vec<String>,
    pub sharc_bench: PathBuf,
    pub wav: Option<PathBuf>,
    pub json: Option<PathBuf>,
    pub resume: Option<PathBuf>,
}

pub const USAGE: &str =
    "usage: sharc-faust difftest DSP... --work DIR [--sets O2,Os,fast] [--frames L]
        [--settings N] [--jobs 2] [--timeout S] [--max-steps N] [--wav DIR] [--json FILE]
        [--resume FILE.jsonl] [--via c|sir|both] [--faust FAUST] [--faust-sir FAUST_SIR]
        [--cpus 2146x,2156x] [--sharc-bench BIN]";

// TRLC-LINKS: REQ-TC-070
fn num<T: std::str::FromStr>(v: Option<String>, opt: &str) -> Result<T, String> {
    v.and_then(|x| x.parse().ok())
        .ok_or_else(|| format!("{opt} needs a number"))
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-525
/// The processors of `--cpus` (`2146x`, `adsp-2156x`, ...): distinct, known.
fn parse_cpus(list: &str) -> Result<Vec<String>, String> {
    let mut out: Vec<String> = Vec::new();
    for c in list.split(',') {
        let short = c.strip_prefix("adsp-").unwrap_or(c);
        let full = CPUS.iter().find(|(s, _)| *s == short).map(|(_, f)| *f);
        match full {
            Some(f) if !out.iter().any(|x| x == f) => out.push(f.to_string()),
            _ => return Err("--cpus: a list of distinct processors out of 2146x, 2156x".into()),
        }
    }
    Ok(out)
}

/// An option of the test and how its value sets the arguments.
type Opt = (&'static str, fn(&mut Args, String) -> Result<(), String>);

// TRLC-LINKS: REQ-TC-070
fn path(v: String) -> Option<PathBuf> {
    Some(PathBuf::from(v))
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-151
fn parse_via(v: String) -> Result<Via, String> {
    match v.as_str() {
        "c" => Ok(Via::C),
        "sir" => Ok(Via::Sir),
        "both" => Ok(Via::Both),
        _ => Err(format!("--via: c, sir or both, not {v}")),
    }
}

/// The options of the test.
const OPTS: &[Opt] = &[
    ("--work", |a, v| {
        a.work = PathBuf::from(v);
        Ok(())
    }),
    ("--sets", |a, v| {
        a.sets = v.split(',').map(str::to_string).collect();
        Ok(())
    }),
    ("--frames", |a, v| {
        a.frames = num(Some(v), "--frames")?;
        Ok(())
    }),
    ("--settings", |a, v| {
        a.settings = num(Some(v), "--settings")?;
        Ok(())
    }),
    ("--jobs", |a, v| {
        a.jobs = num::<usize>(Some(v), "--jobs")?.max(1);
        Ok(())
    }),
    ("--timeout", |a, v| {
        a.timeout = Duration::from_secs(num(Some(v), "--timeout")?);
        Ok(())
    }),
    ("--max-steps", |a, v| {
        a.max_steps = num(Some(v), "--max-steps")?;
        Ok(())
    }),
    ("--faust", |a, v| {
        a.faust = PathBuf::from(v);
        Ok(())
    }),
    ("--faust-sir", |a, v| {
        a.faust_sir = PathBuf::from(v);
        Ok(())
    }),
    ("--sharc-bench", |a, v| {
        a.sharc_bench = PathBuf::from(v);
        Ok(())
    }),
    ("--wav", |a, v| {
        a.wav = path(v);
        Ok(())
    }),
    ("--json", |a, v| {
        a.json = path(v);
        Ok(())
    }),
    ("--resume", |a, v| {
        a.resume = path(v);
        Ok(())
    }),
    ("--cpus", |a, v| {
        a.cpus = parse_cpus(&v)?;
        Ok(())
    }),
    ("--via", |a, v| {
        a.via = parse_via(v)?;
        Ok(())
    }),
];

impl Args {
    // TRLC-LINKS: REQ-TC-070
    /// The defaults.
    fn new() -> Args {
        Args {
            dsp: Vec::new(),
            work: PathBuf::new(),
            sets: vec!["O2".into(), "Os".into(), "fast".into()],
            frames: 1024,
            settings: 3,
            jobs: 2,
            timeout: Duration::from_secs(3600),
            max_steps: 2_000_000_000,
            faust: crate::find_tool(None, "FAUST", "faust"),
            faust_sir: crate::find_tool(None, "FAUST_SIR", "faust-sir"),
            via: Via::C,
            cpus: vec!["adsp-2146x".into()],
            sharc_bench: sibling("sharc-bench"),
            wav: None,
            json: None,
            resume: None,
        }
    }

    // TRLC-LINKS: REQ-TC-070
    /// The command line after `difftest` (Err: the message; `--help` gives the usage).
    pub fn parse(args: Vec<String>) -> Result<Args, String> {
        let mut a = Args::new();
        let mut it = args.into_iter();
        while let Some(x) = it.next() {
            if let Some((_, set)) = OPTS.iter().find(|(n, _)| *n == x) {
                set(
                    &mut a,
                    it.next().ok_or_else(|| format!("{x} needs a value"))?,
                )?;
            } else if x.starts_with('-') {
                return Err(format!("unknown option {x}\n{USAGE}"));
            } else {
                a.dsp.push(x);
            }
        }
        a.check()
    }

    // TRLC-LINKS: REQ-TC-070
    /// The arguments after the checks of the whole command line.
    fn check(mut self) -> Result<Args, String> {
        if self.work.as_os_str().is_empty() {
            return Err(format!("--work is required\n{USAGE}"));
        }
        self.work = std::path::absolute(&self.work).map_err(|e| e.to_string())?;
        if !self.frames.is_multiple_of(32) || self.frames == 0 {
            return Err("--frames must be a multiple of 32".into());
        }
        if self.dsp.is_empty() {
            return Err(USAGE.into());
        }
        Ok(self)
    }
}

// TRLC-LINKS: REQ-TC-070
/// The program `file` next to this one (the same cargo target directory), else on PATH.
fn sibling(file: &str) -> PathBuf {
    std::env::current_exe()
        .ok()
        .map(|me| me.with_file_name(file))
        .filter(|p| p.exists())
        .unwrap_or_else(|| PathBuf::from(file))
}

// TRLC-LINKS: REQ-TC-070
/// A unique name per program: `<directory>_<file>`, then `_2`, `_3`... for repeats.
pub fn program_names(dsps: &[String]) -> BTreeMap<String, String> {
    let mut names = BTreeMap::new();
    let mut seen = std::collections::HashSet::new();
    for dsp in dsps {
        let abs = std::path::absolute(dsp).unwrap_or_else(|_| PathBuf::from(dsp));
        let parent = abs
            .parent()
            .and_then(Path::file_name)
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        let stem = abs
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        let stem = match stem.rfind('.') {
            Some(k) if k > 0 => stem[..k].to_string(),
            _ => stem,
        };
        let base: String = format!("{parent}_{stem}")
            .chars()
            .map(|c| {
                if c.is_alphanumeric() || c == '_' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        let mut name = base.clone();
        let mut k = 1;
        while seen.contains(&name) {
            k += 1;
            name = format!("{base}_{k}");
        }
        seen.insert(name.clone());
        names.insert(dsp.clone(), name);
    }
    names
}

// TRLC-LINKS: REQ-TC-070
fn str_of<'a>(v: &'a Value, k: &str) -> &'a str {
    v.get(k).and_then(Value::as_str).unwrap_or("")
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-525
/// The report's result columns: (header, processor, flag set), the first processor's sets
/// under their own names, the others' as `set@cpu`.
fn columns(a: &Args) -> Vec<(String, String, String)> {
    let mut cols = Vec::new();
    for (k, cpu) in a.cpus.iter().enumerate() {
        let suffix = if k == 0 {
            String::new()
        } else {
            format!("@{}", cpu.strip_prefix("adsp-").unwrap_or(cpu))
        };
        for s in &a.sets {
            cols.push((format!("{s}{suffix}"), cpu.clone(), s.clone()));
        }
    }
    cols
}

// TRLC-LINKS: REQ-TC-525
/// The result of flag set `set` on processor `cpu` (Null if not run).
fn set_result<'a>(r: &'a Value, (cpu, set): (&str, &str), a: &Args) -> &'a Value {
    let sets = if cpu == a.cpus[0] {
        r.get("sets")
    } else {
        r.get("targets").and_then(|t| t.get(cpu))
    };
    sets.and_then(|s| s.get(set)).unwrap_or(&Value::Null)
}

// TRLC-LINKS: REQ-TC-070
fn set_cell(x: &Value) -> String {
    let mut v = x
        .get("verdict")
        .and_then(Value::as_str)
        .unwrap_or("?")
        .to_string();
    let detail = match v.as_str() {
        "close" | "differs" | "MISMATCH" => x.get("vs_x86"),
        "SIR-DIFFERS" => x.get("sir_vs_c"),
        "TARGET-DIFFERS" => x.get("vs_cpu"),
        _ => None,
    };
    if let Some(c) = detail {
        v += &format!(" {}", fmt_err(c));
    }
    let cycles = x.get("cycles").and_then(Value::as_f64).unwrap_or(0.0);
    if let Some(cc) = x.get("c_cycles").and_then(Value::as_f64) {
        if cycles != 0.0 {
            v += &format!(" ({:.3} of C)", cycles / cc);
        }
    }
    v
}

// TRLC-LINKS: REQ-TC-070
fn glibc_cell(r: &Value, sets: &[String]) -> String {
    let g = r
        .get("sets")
        .and_then(|s| s.get(&sets[0]))
        .and_then(|s| s.get("glibc_vs_x86"));
    let Some(g) = g.filter(|g| g.get("diff").is_some()) else {
        let e = r.get("glibc_error").and_then(Value::as_str).unwrap_or("-");
        return format!("{} | - | -", e.chars().take(40).collect::<String>());
    };
    let cells: Vec<String> = ["x86_fast_vs_strict", "float_vs_double"]
        .iter()
        .map(|k| match r.get(k).filter(|c| c.get("diff").is_some()) {
            Some(c) => fmt_err(c),
            None => "-".into(),
        })
        .collect();
    format!("{} | {}", fmt_err(g), cells.join(" | "))
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-525
/// The Markdown report of the results.
pub fn report(results: &[Value], a: &Args) -> String {
    let cols = columns(a);
    let heads: Vec<&str> = cols.iter().map(|c| c.0.as_str()).collect();
    let mut s = format!(
        "| program | in/out | {} | glibc libm vs ours | x86 fast math vs strict | binary32 vs binary64 |\n|{}\n",
        heads.join(" | "),
        "---|".repeat(5 + cols.len())
    );
    for r in results {
        let program = str_of(r, "program");
        if let Some(skip) = r.get("skip").and_then(Value::as_str) {
            s += &format!("| {program} | - | skipped: {skip} |\n");
            continue;
        }
        let cells: Vec<String> = cols
            .iter()
            .map(|(_, cpu, set)| set_cell(set_result(r, (cpu, set), a)))
            .collect();
        let n = |k| r.get(k).and_then(Value::as_f64).unwrap_or(0.0);
        s += &format!(
            "| {program} | {}/{} | {} | {} |\n",
            n("nin"),
            n("nout"),
            cells.join(" | "),
            glibc_cell(r, &a.sets)
        );
    }
    s
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-525
/// One program's progress line: its verdicts per processor and set, or why it was skipped.
fn progress(r: &Value, a: &Args) -> String {
    let program = str_of(r, "program");
    if let Some(skip) = r.get("skip").and_then(Value::as_str) {
        return format!("{program:<28} {skip}");
    }
    let v: Vec<String> = columns(a)
        .iter()
        .map(|(h, cpu, set)| {
            let x = set_result(r, (cpu, set), a);
            let verdict = x.get("verdict").and_then(Value::as_str).unwrap_or("?");
            format!("{h}:{verdict}")
        })
        .collect();
    format!("{program:<28} {}", v.join(" "))
}

// TRLC-LINKS: REQ-TC-070
/// Results already in a `--resume` file, by .dsp path.
fn done_programs(path: Option<&Path>) -> Result<BTreeMap<String, Value>, String> {
    let mut done = BTreeMap::new();
    let Some(text) = path.and_then(|p| std::fs::read_to_string(p).ok()) else {
        return Ok(done);
    };
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let r = json::parse(line)?;
        done.insert(str_of(&r, "dsp").to_string(), r);
    }
    Ok(done)
}

// TRLC-LINKS: REQ-TC-070
/// A program whose test failed in the harness itself: skipped with the error.
fn harness_error(dsp: &str, program: &str, e: &str) -> Value {
    Value::Obj(vec![
        ("program".into(), Value::Str(program.into())),
        ("dsp".into(), Value::Str(dsp.into())),
        ("sets".into(), Value::Obj(Vec::new())),
        (
            "skip".into(),
            Value::Str(format!(
                "harness error: {}",
                e.chars().take(200).collect::<String>()
            )),
        ),
    ])
}

// TRLC-LINKS: REQ-TC-070
/// Appends `r` to the `--resume` file.
fn append(path: &Path, r: &Value) -> Result<(), String> {
    use std::io::Write as _;
    let mut f = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    writeln!(f, "{}", r.to_json()).map_err(|e| e.to_string())
}

/// The programs left to test.
type Queue<'a> = Mutex<std::vec::IntoIter<&'a String>>;

// TRLC-LINKS: REQ-TC-070
/// Tests programs from `queue` until it is empty, sending each result.
fn worker(queue: &Queue, (names, a): (&BTreeMap<String, String>, &Args), tx: &mpsc::Sender<Value>) {
    while let Some(dsp) = queue.lock().ok().and_then(|mut q| q.next()) {
        let name = &names[dsp];
        let r = run::test_program(dsp, name, a).unwrap_or_else(|e| harness_error(dsp, name, &e));
        if tx.send(r).is_err() {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-070
/// One finished program: its progress line, its `--resume` line, its place in `done`.
fn record(r: Value, a: &Args, done: &mut BTreeMap<String, Value>) -> Result<(), String> {
    eprintln!("{}", progress(&r, a));
    if let Some(p) = &a.resume {
        append(p, &r)?;
    }
    done.insert(str_of(&r, "dsp").to_string(), r);
    Ok(())
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-525, REQ-TC-526
/// Runs the test over every program (`--jobs` at once) and returns the report; the progress
/// goes to standard error.
pub fn main(a: &Args) -> Result<String, String> {
    let names = program_names(&a.dsp);
    let mut done = done_programs(a.resume.as_deref())?;
    let todo: Vec<&String> = a.dsp.iter().filter(|d| !done.contains_key(*d)).collect();
    let queue = Mutex::new(todo.into_iter());
    let (tx, rx) = mpsc::channel();
    std::thread::scope(|s| -> Result<(), String> {
        for _ in 0..a.jobs {
            let (tx, queue, names) = (tx.clone(), &queue, &names);
            s.spawn(move || worker(queue, (names, a), &tx));
        }
        drop(tx);
        for r in rx {
            record(r, a, &mut done)?;
        }
        Ok(())
    })?;
    let results: Vec<Value> = a.dsp.iter().filter_map(|d| done.get(d).cloned()).collect();
    if let Some(p) = &a.json {
        std::fs::write(p, Value::Arr(results.clone()).to_json() + "\n")
            .map_err(|e| format!("{}: {e}", p.display()))?;
    }
    Ok(report(&results, a))
}
