// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! `sharc-bench`: measure C kernels in the simulator (README.md).
//!
//! ```text
//! sharc-bench FILE.c [--fast | --os] [--out N] [--hot N] [--asm] [--host] [--json]
//!             [--host-words] [--sim A.c,B.sir [--check-facts]] [--cpu adsp-2156x]
//!             [--clock-profile-out FILE | --clock-profile-use FILE | --no-clock-profile]
//! sharc-bench --all [--set O2,fast,Os] [--json] [--cpu adsp-2156x]
//! sharc-bench --update-budgets
//! ```
//!
//! A single file is compiled, run and reported (cycles of `bench_run()`, stack accesses, the
//! first `--out` words of `out[]`); `--host` also compares `out[..N]` with the x86 build, and
//! `--host-words` (with `--json`) reports the x86 build's words instead of judging them, in
//! every set (sharc-faust difftest measures the differences itself). `--sim` runs other
//! sources in the simulator (a harness and a `.sir` module, `sharc-faust difftest --via sir`) while
//! the x86 build stays FILE.c; `--check-facts` also runs them in the sir interpreter with the
//! modules' promises checked and requires the simulator's words. `--cpu adsp-2156x` compiles
//! for SHARC+ (`-mcpu=adsp-2156x`) and runs on the simulator's SHARC+ core (the x86 build is
//! unchanged). A single file is measured with a clocking profile of the same run by
//! default (docs/design/clocking.md 4.30, 4.35): when the program built for a profile run
//! (`-fclock-profile-generate`) binds a clocked loop, it runs as a profile run
//! (`sim::profile_sources`) and the sources are compiled and measured with the profile it
//! measured; each source with a clocked loop gets its lines in `SOURCE.clockprof` beside it
//! (the lines of other code there are kept), which `sharc-cc` and `sharc-build` then use. A
//! program without one is measured as it was built, nothing written. `--clock-profile-out
//! FILE` writes the whole profile to FILE instead; `--clock-profile-use FILE` measures with
//! a profile written before (no profile run); `--no-clock-profile` measures without one.
//! `--all` and `--update-budgets` measure without a profile. A file
//! named like a harness kernel uses that kernel's oracles and budget. `--all` checks every
//! kernel against every oracle and its budget (`SHARC_BENCH_ONLY=a.c,b.c`: only these). With
//! `--cpu` it compiles for and runs on that processor; the budgets hold the default
//! processor's runs, so there only the oracles judge. `--update-budgets` measures every kernel
//! in every set on the default processor, rewrites `budgets.toml` and the docs/perf.md table.

use sharc_bench::{budget, check_on, host, kernel, parallel, sim, threads, Set, KERNELS};
use std::process::ExitCode;

const USAGE: &str = "usage: sharc-bench FILE.c [--fast | --os] [--out N] [--hot N] [--asm] \
                     [--host] [--json] [--host-words] [--sim A.c,B.sir [--check-facts]] \
                     [--cpu adsp-2156x] [--clock-profile-out FILE | --clock-profile-use FILE \
                     | --no-clock-profile]\n       \
                     sharc-bench --all [--set O2,fast,Os] [--json] [--cpu adsp-2156x]\n       \
                     sharc-bench --update-budgets";

struct Args {
    file: Option<String>,
    sim: Vec<String>,
    check_facts: bool,
    cpu: sharc_isa::target::Cpu,
    /// `--clock-profile-out FILE`, `--clock-profile-use FILE`, `--no-clock-profile`.
    clock_out: Option<String>,
    clock_use: Option<String>,
    no_clock: bool,
    set: Set,
    sets: Vec<Set>,
    out: u32,
    hot: usize,
    asm: bool,
    host: bool,
    host_words: bool,
    json: bool,
    all: bool,
    update: bool,
}

// TRLC-LINKS: REQ-TC-071
fn number(v: Option<String>, f: &str) -> Result<u64, String> {
    v.and_then(|x| x.parse().ok())
        .ok_or_else(|| format!("{} needs a number", f))
}

// TRLC-LINKS: REQ-TC-071
/// The options without a value (false: `x` is none of them).
fn flag(a: &mut Args, x: &str) -> bool {
    match x {
        "--fast" => a.set = Set::Fast,
        "--os" => a.set = Set::Os,
        _ => return other_flag(a, x),
    }
    true
}

// TRLC-LINKS: REQ-TC-071
fn other_flag(a: &mut Args, x: &str) -> bool {
    match x {
        "--asm" => a.asm = true,
        "--host" => a.host = true,
        "--host-words" => a.host_words = true,
        "--json" => a.json = true,
        "--all" => a.all = true,
        "--update-budgets" => a.update = true,
        _ => return sim_flag(a, x),
    }
    true
}

// TRLC-LINKS: REQ-TC-150, REQ-TC-1090
/// The flags of `--sim` runs (`--check-facts`) and of the clocking profile
/// (`--no-clock-profile`).
fn sim_flag(a: &mut Args, x: &str) -> bool {
    a.check_facts |= x == "--check-facts";
    a.no_clock |= x == "--no-clock-profile";
    matches!(x, "--check-facts" | "--no-clock-profile")
}

// TRLC-LINKS: REQ-TC-071
/// `--set O2,fast,Os`.
fn parse_sets(v: &str) -> Result<Vec<Set>, String> {
    v.split(',')
        .map(|s| Set::parse(s).ok_or_else(|| format!("unknown set {}", s)))
        .collect()
}

// TRLC-LINKS: REQ-TC-071
/// The options with a value (false: `x` is none of them).
fn valued(a: &mut Args, x: &str, it: &mut impl Iterator<Item = String>) -> Result<bool, String> {
    match x {
        "--out" => a.out = u32::try_from(number(it.next(), "--out")?).map_err(|e| e.to_string())?,
        "--hot" => {
            a.hot = usize::try_from(number(it.next(), "--hot")?).map_err(|e| e.to_string())?
        }
        "--set" => a.sets = parse_sets(&it.next().ok_or("--set needs a list")?)?,
        "--sim" => {
            let v = it.next().ok_or("--sim needs a list of files")?;
            a.sim = v.split(',').map(String::from).collect();
        }
        "--cpu" => a.cpu = parse_cpu(it.next())?,
        _ => return Ok(false),
    }
    Ok(true)
}

// TRLC-LINKS: REQ-TC-1024, REQ-TC-1025
/// `--clock-profile-out FILE`, `--clock-profile-use FILE` (false: `x` is neither).
fn clock_arg(a: &mut Args, x: &str, it: &mut impl Iterator<Item = String>) -> Result<bool, String> {
    let slot = match x {
        "--clock-profile-out" => &mut a.clock_out,
        "--clock-profile-use" => &mut a.clock_use,
        _ => return Ok(false),
    };
    *slot = Some(it.next().ok_or_else(|| format!("{x} needs a file"))?);
    Ok(true)
}

// TRLC-LINKS: REQ-TC-525
/// `--cpu NAME`: a processor `-mcpu` accepts.
fn parse_cpu(v: Option<String>) -> Result<sharc_isa::target::Cpu, String> {
    let v = v.ok_or("--cpu needs a processor")?;
    sharc_isa::target::Cpu::parse(&v).ok_or_else(|| format!("unknown processor {}", v))
}

// TRLC-LINKS: REQ-TC-151
/// `--sim`: runs the listed sources (a harness and a `.sir` module) in the simulator; with
/// `--check-facts` also in the sir interpreter with the promises checked, and in a bit-exact
/// set the two must agree.
fn run_sim_sources(
    a: &Args,
    o: &sharc_cc::driver::Opts,
    built: Option<&[(String, sharc_obj::Object)]>,
) -> Result<sim::Run, String> {
    let srcs = read_sources(&a.sim)?;
    let refs: Vec<(&str, &str)> = srcs.iter().map(|(s, n)| (s.as_str(), n.as_str())).collect();
    let r = match built {
        Some(objs) => sim::run_objects(objs, (a.out, a.hot), (o, &|_, x| x))?,
        None => sim::run_sources(&refs, (a.out, a.hot), (o, &|_, x| x))?,
    };
    if !a.check_facts {
        return Ok(r);
    }
    let w = sharc_bench::interp_checked(&refs, a.out, a.set == Set::Fast)?;
    match sharc_bench::first_diff(&w, &r.out).filter(|_| a.set.bit_exact()) {
        Some(d) => Err(format!("interpreter vs simulator: {}", d)),
        None => Ok(r),
    }
}

// TRLC-LINKS: REQ-TC-151
/// The text and file name of each path.
fn read_sources(paths: &[String]) -> Result<Vec<(String, String)>, String> {
    paths
        .iter()
        .map(|p| {
            let s = std::fs::read_to_string(p).map_err(|e| format!("{}: {}", p, e))?;
            let n = std::path::Path::new(p)
                .file_name()
                .and_then(|n| n.to_str())
                .ok_or("bad file name")?;
            Ok((s, n.to_string()))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-071
fn parse() -> Result<Args, String> {
    let mut a = Args {
        file: None,
        sim: Vec::new(),
        check_facts: false,
        cpu: sharc_isa::target::Cpu::Adsp2146x,
        clock_out: None,
        clock_use: None,
        no_clock: false,
        set: Set::O2,
        sets: vec![Set::O2],
        out: 4,
        hot: 0,
        asm: false,
        host: false,
        host_words: false,
        json: false,
        all: false,
        update: false,
    };
    let mut it = std::env::args().skip(1);
    while let Some(x) = it.next() {
        arg(&mut a, &x, &mut it)?;
    }
    let what = a.file.is_some() || a.all || a.update;
    if !what {
        return Err(USAGE.into());
    }
    Ok(a)
}

// TRLC-LINKS: REQ-TC-071
/// One argument.
fn arg(a: &mut Args, x: &str, it: &mut impl Iterator<Item = String>) -> Result<(), String> {
    if flag(a, x) || valued(a, x, it)? || clock_arg(a, x, it)? {
        return Ok(());
    }
    match x {
        "-h" | "--help" => Err(USAGE.into()),
        f if !f.starts_with('-') && a.file.is_none() => {
            a.file = Some(f.into());
            Ok(())
        }
        f => Err(format!("unknown argument {}\n{}", f, USAGE)),
    }
}

// TRLC-LINKS: REQ-TC-071
fn json_str(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

// TRLC-LINKS: REQ-TC-071
fn root() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).to_path_buf()
}

// TRLC-LINKS: REQ-TC-071
fn budgets_path() -> std::path::PathBuf {
    root().join("budgets.toml")
}

// TRLC-LINKS: REQ-TC-071
fn perf_md_path() -> std::path::PathBuf {
    root().join("../../docs/perf.md")
}

// TRLC-LINKS: REQ-TC-071
/// `--asm`: the assembly of the kernel written next to it.
fn write_asm((src, name): (&str, &str), o: &sharc_cc::driver::Opts) -> Result<(), String> {
    let asm = sharc_cc::driver::to_asm(src, name, o)?;
    let p = format!("{}.s", name);
    std::fs::write(&p, asm).map_err(|e| e.to_string())?;
    eprintln!("wrote {}", p);
    Ok(())
}

// TRLC-LINKS: REQ-TC-071
/// `--host`: the x86 build gives the same words (empty status without it).
fn host_status(a: &Args, (src, name): (&str, &str), r: &sim::Run) -> Result<String, String> {
    if !(a.host && a.set.bit_exact()) {
        return Ok(String::new());
    }
    let x = host::run(src, name, a.out)?;
    match sharc_bench::first_diff(&x, &r.out) {
        Some(d) => Err(format!("x86 vs simulator: {}", d)),
        None => Ok(format!("x86 equal ({} words)", a.out)),
    }
}

// TRLC-LINKS: REQ-TC-071
/// The status of a run: the x86 comparison (`--host`), then the budget of a harness kernel.
fn status(a: &Args, (src, name): (&str, &str), r: &sim::Run) -> Result<String, String> {
    let status = host_status(a, (src, name), r)?;
    let Some(k) = kernel(name).filter(|k| k.src == src) else {
        return Ok(status);
    };
    let budgets = load_budgets()?;
    Ok(match budgets.get(a.set, k.file) {
        Some(acc) => match budget::judge(acc, r.measured()) {
            Ok(n) => n.unwrap_or_else(|| "within budget".into()),
            Err(e) => format!("OVER BUDGET: {}", e),
        },
        None => status,
    })
}

// TRLC-LINKS: REQ-TC-071
/// Words as a JSON array of 8-digit hexadecimal strings.
fn json_words(w: &[u32]) -> String {
    let v: Vec<String> = w.iter().map(|w| format!("\"{:08x}\"", w)).collect();
    format!("[{}]", v.join(","))
}

// TRLC-LINKS: REQ-TC-071
/// `--host-words`: the x86 build's `out[..N]` as a JSON field (empty without it).
fn host_words(a: &Args, (src, name): (&str, &str)) -> Result<String, String> {
    if !a.host_words {
        return Ok(String::new());
    }
    Ok(format!(
        ",\"host\":{}",
        json_words(&host::run(src, name, a.out)?)
    ))
}

// TRLC-LINKS: REQ-TC-071
fn print_json(a: &Args, (name, status, host): (&str, &str, &str), r: &sim::Run) {
    let hot: Vec<String> = r
        .hot
        .iter()
        .map(|h| {
            format!(
                "{{\"pc\":{},\"func\":{},\"count\":{},\"cycles\":{},\"text\":{}}}",
                h.pc,
                json_str(&h.func),
                h.count,
                h.cycles,
                json_str(&h.text)
            )
        })
        .collect();
    println!(
        "{{\"file\":{},\"set\":\"{}\",\"cpu\":\"{}\",\"cycles\":{},\"stack\":{},\"out\":{},\"hot\":[{}],\"status\":{}{}}}",
        json_str(name),
        a.set.name(),
        a.cpu.name(),
        r.cycles,
        r.stack,
        json_words(&r.out),
        hot.join(","),
        json_str(status),
        host
    );
}

// TRLC-LINKS: REQ-TC-071
fn print_text(a: &Args, (name, status): (&str, &str), r: &sim::Run) {
    println!(
        "{} [{}] cycles {} stack accesses {}",
        name,
        a.set.name(),
        r.cycles,
        r.stack
    );
    let v: Vec<String> = r
        .out
        .iter()
        .map(|w| format!("{:.7e}", f32::from_bits(*w)))
        .collect();
    println!("out {}", v.join(" "));
    for h in &r.hot {
        println!(
            "hot {:#07x} {:<18} {:>9} {:>9} {}",
            h.pc, h.func, h.count, h.cycles, h.text
        );
    }
    if !status.is_empty() {
        println!("{}", status);
    }
}

// TRLC-LINKS: REQ-TC-1024, REQ-TC-1025, REQ-TC-1090
/// The clocking profile of the measurement: `--clock-profile-use FILE` read; none with
/// `--no-clock-profile`; else measured by a profile run of the program (the `--sim` sources
/// when given, else the file `path`) and written to `--clock-profile-out FILE`, or by
/// default each source's lines beside it ([`sim::profile_written`]). A program whose
/// profile run's build binds no loop is measured without a profile, from that build's
/// objects.
fn clock_profile(
    a: &Args,
    path: &str,
    (src, name): (&str, &str),
) -> Result<sim::Profiling, String> {
    let parse = |t: &str, f: &str| {
        sharc_cc::clockprof::Profile::parse(t).map_err(|e| format!("{}: {}", f, e))
    };
    let given = [a.clock_out.is_some(), a.clock_use.is_some(), a.no_clock];
    if given.iter().filter(|g| **g).count() > 1 {
        return Err(
            "--clock-profile-out, --clock-profile-use and --no-clock-profile exclude each other"
                .into(),
        );
    }
    if let Some(f) = &a.clock_use {
        let t = std::fs::read_to_string(f).map_err(|e| format!("{}: {}", f, e))?;
        return Ok((Some(parse(&t, f)?), None));
    }
    if a.no_clock {
        return Ok((None, None));
    }
    let (paths, srcs) = if a.sim.is_empty() {
        (
            vec![path.to_string()],
            vec![(src.to_string(), name.to_string())],
        )
    } else {
        (a.sim.clone(), read_sources(&a.sim)?)
    };
    let refs: Vec<(&str, &str)> = srcs.iter().map(|(s, n)| (s.as_str(), n.as_str())).collect();
    let o = sharc_cc::driver::Opts {
        cpu: a.cpu,
        ..a.set.opts()
    };
    let paths: Vec<&str> = paths.iter().map(String::as_str).collect();
    sim::profile_written((&refs, &paths), &o, a.clock_out.as_deref())
}

// TRLC-LINKS: REQ-TC-071, REQ-TC-1090
fn one(a: &Args, path: &str) -> Result<(), String> {
    let src = std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path, e))?;
    let name = std::path::Path::new(path)
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or("bad file name")?
        .to_string();
    let (profile, built) = clock_profile(a, path, (&src, &name))?;
    let o = sharc_cc::driver::Opts {
        cpu: a.cpu,
        clock_profile: profile,
        ..a.set.opts()
    };
    if a.asm {
        write_asm((&src, &name), &o)?;
    }
    let r = match (a.sim.is_empty(), &built) {
        (true, Some(objs)) => sim::run_objects(objs, (a.out, a.hot), (&o, &|_, x| x))?,
        (true, None) => sim::run((&src, &name), (a.out, a.hot), &o)?,
        (false, b) => run_sim_sources(a, &o, b.as_deref())?,
    };
    let status = status(a, (&src, &name), &r)?;
    if a.json {
        print_json(a, (&name, &status, &host_words(a, (&src, &name))?), &r);
    } else {
        print_text(a, (&name, &status), &r);
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-071
fn load_budgets() -> Result<budget::Budgets, String> {
    let t = std::fs::read_to_string(budgets_path()).map_err(|e| e.to_string())?;
    budget::Budgets::parse(&t)
}

// TRLC-LINKS: REQ-TC-071
/// Every kernel in every set of `sets`: (set, file, result).
fn measure_all(
    (kernels, sets): (&[&'static sharc_bench::Kernel], &[Set]),
    cpu: sharc_isa::target::Cpu,
) -> Vec<(Set, &'static str, Result<sharc_bench::Measured, String>)> {
    let jobs: Vec<(Set, &sharc_bench::Kernel)> = sets
        .iter()
        .flat_map(|s| kernels.iter().map(move |k| (*s, *k)))
        .collect();
    let res = parallel(&jobs, threads(), |(s, k)| check_on(k, *s, cpu));
    jobs.iter()
        .zip(res)
        .map(|((s, k), r)| (*s, k.file, r))
        .collect()
}

// TRLC-LINKS: REQ-TC-071
/// The budget verdict of a measurement; true if it fails.
fn verdict(
    budgets: &budget::Budgets,
    (set, file): (Set, &str),
    m: &sharc_bench::Measured,
) -> (String, bool) {
    match budgets.get(set, file) {
        None => ("NO BUDGET".to_string(), true),
        Some(acc) => match budget::judge(acc, *m) {
            Ok(n) => (n.unwrap_or_else(|| "ok".into()), false),
            Err(e) => (format!("OVER BUDGET: {}", e), true),
        },
    }
}

// TRLC-LINKS: REQ-TC-071
/// The report line of one measurement; true if it fails.
fn measured_line(
    a: &Args,
    (set, file): (Set, &str),
    (m, budgets): (&sharc_bench::Measured, &budget::Budgets),
) -> (String, bool) {
    let (v, failed) = if a.cpu == sharc_isa::target::Cpu::default() {
        verdict(budgets, (set, file), m)
    } else {
        // budgets.toml holds the default processor's runs; on another one the oracles
        // still decide.
        (format!("no budget on {}", a.cpu.name()), false)
    };
    let line = if a.json {
        format!(
            "{{\"set\":\"{}\",\"file\":{},\"cycles\":{},\"stack\":{},\"status\":{}}}",
            set.name(),
            json_str(file),
            m.cycles,
            m.stack,
            json_str(&v)
        )
    } else {
        format!(
            "{:<5} {:<20} {:>10} {:>7}  {}",
            set.name(),
            file,
            m.cycles,
            m.stack,
            v
        )
    };
    (line, failed)
}

// TRLC-LINKS: REQ-TC-071
/// The report line of a failed run.
fn failed_line(a: &Args, (set, file): (Set, &str), e: &str) -> String {
    if a.json {
        format!(
            "{{\"set\":\"{}\",\"file\":{},\"error\":{}}}",
            set.name(),
            json_str(file),
            json_str(e)
        )
    } else {
        format!("{:<5} {:<20} FAILED: {}", set.name(), file, e)
    }
}

// TRLC-LINKS: REQ-TC-071
fn all(a: &Args) -> Result<(), String> {
    let budgets = load_budgets()?;
    let mut fails = 0;
    let kernels = sharc_bench::selected();
    for (set, file, r) in measure_all((&kernels, &a.sets), a.cpu) {
        let (line, failed) = match r {
            Ok(m) => measured_line(a, (set, file), (&m, &budgets)),
            Err(e) => (failed_line(a, (set, file), &e), true),
        };
        fails += failed as usize;
        println!("{}", line);
    }
    if fails > 0 {
        return Err(format!("{} kernel runs failed", fails));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-071
fn update() -> Result<(), String> {
    let mut b = budget::Budgets::default();
    let mut errs = Vec::new();
    let kernels: Vec<_> = KERNELS.iter().collect();
    let cpu = sharc_isa::target::Cpu::default();
    for (set, file, r) in measure_all((&kernels, &Set::ALL), cpu) {
        match r {
            Ok(m) => {
                eprintln!(
                    "{:<5} {:<20} {:>10} {:>7}",
                    set.name(),
                    file,
                    m.cycles,
                    m.stack
                );
                b.0.insert(
                    (set, file.to_string()),
                    budget::Accepted {
                        cycles: m.cycles,
                        stack: m.stack,
                        code: m.code,
                    },
                );
            }
            Err(e) => errs.push(format!("{} {}: {}", set.name(), file, e)),
        }
    }
    if !errs.is_empty() {
        return Err(format!("not updated, oracles failed:\n{}", errs.join("\n")));
    }
    std::fs::write(budgets_path(), b.format(KERNELS)).map_err(|e| e.to_string())?;
    let md = std::fs::read_to_string(perf_md_path()).map_err(|e| e.to_string())?;
    let md = budget::splice(&md, &b.perf_table(KERNELS))?;
    std::fs::write(perf_md_path(), md).map_err(|e| e.to_string())?;
    eprintln!("wrote budgets.toml and the docs/perf.md table");
    Ok(())
}

// ENGMODEL-LINKS: IF-TC-BENCH-CLI, FLOW-TC-BENCH, DO-TC-BUDGETS
// TRLC-LINKS: REQ-TC-071
fn main() -> ExitCode {
    let r = parse().and_then(|a| {
        if a.update {
            update()
        } else if a.all {
            all(&a)
        } else {
            one(&a, a.file.as_deref().unwrap_or_default())
        }
    });
    match r {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{}", e);
            ExitCode::FAILURE
        }
    }
}
