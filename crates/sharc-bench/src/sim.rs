// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Compile, link and run a kernel in the `sharc` simulator (ADSP-21469 memory map, crt0 and
//! libsharc-rt as the driver links them; SHARC+ runs: the ADSP-21569 map and the SHARC+
//! run-time library, [`run_on_sharc_plus`]).

use sharc::{NullBus, Sharc};
use sharc_obj::{Object, Width};
use std::collections::{BTreeMap, HashMap};

const MAIN_INIT: &str = "void bench_init(void);\nint main(void) { bench_init(); return 7; }\n";
const MAIN_RUN: &str = "void bench_init(void);\nvoid bench_run(void);\n\
                        int main(void) { bench_init(); bench_run(); return 7; }\n";

/// Instructions executed before a run counts as hung.
const MAX_STEPS: u64 = 200_000_000;

// TRLC-LINKS: REQ-TC-071
/// [`MAX_STEPS`], or `SHARC_BENCH_MAX_STEPS` for programs that run longer
/// (sharc-faust difftest).
fn max_steps() -> u64 {
    std::env::var("SHARC_BENCH_MAX_STEPS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(MAX_STEPS)
}

/// One executed instruction address in a [`Run`] profile.
#[derive(Clone, Debug)]
pub struct Hot {
    pub pc: u32,
    /// The nearest symbol at or below `pc`.
    pub func: String,
    pub count: u64,
    pub cycles: u64,
    pub text: String,
}

/// A simulator measurement of `bench_run()`.
#[derive(Clone, Debug)]
pub struct Run {
    pub out: Vec<u32>,
    pub cycles: u64,
    pub stack: u64,
    /// The identity of the two programs measured ([`program_id`]).
    pub code: u64,
    /// The most expensive instructions (by cycles), in address order, when asked for.
    pub hot: Vec<Hot>,
}

impl Run {
    // TRLC-LINKS: REQ-TC-071
    /// The cycles, stack accesses and program identity, as a budget judges them.
    pub fn measured(&self) -> crate::Measured {
        crate::Measured {
            cycles: self.cycles,
            stack: self.stack,
            code: self.code,
        }
    }
}

/// An edit of the compiler's assembly output for one source (by file name), applied before
/// assembling: how the tests inject a miscompile.
pub type AsmEdit<'a> = &'a dyn Fn(&str, String) -> String;

// ENGMODEL-LINKS: IF-TC-CC-DRIVER, FLOW-TC-BENCH, DO-TC-C-SOURCE, DO-TC-EXECUTABLE
/// Compiles the sources with `o`, links them and returns the executable.
// TRLC-LINKS: REQ-TC-071
pub fn build(sources: &[(&str, &str)], o: &sharc_cc::driver::Opts) -> Result<Object, String> {
    build_edited(sources, o, &|_, a| a)
}

// TRLC-LINKS: REQ-TC-071
/// [`build`] with `edit` applied to each source's assembly.
pub fn build_edited(
    sources: &[(&str, &str)],
    o: &sharc_cc::driver::Opts,
    edit: AsmEdit,
) -> Result<Object, String> {
    let mut objs = Vec::new();
    for (name, src) in sources {
        objs.push((name.to_string(), compile_edited((name, src), o, edit)?));
    }
    Ok(sharc_cc::driver::link(objs, o)?.exe)
}

struct Exec {
    code: u32,
    cycles: u64,
    sim: Sharc,
    hist: Hist,
}

// TRLC-LINKS: REQ-TC-071, REQ-TC-527
/// Runs a program from `_start` until the core idles: a fetch outside the program's code is
/// a crash (`crash:`, [`crate::crash::report`]), a simulator stop `stopped:`, more than
/// [`max_steps`] instructions `timeout at pc`.
fn exec(exe: &Object) -> Result<Exec, String> {
    let mut s = crate::simrun::load(exe)?;
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).map(|x| x.value);
    s.core.pc = sym("_start").ok_or("no _start")?;
    let (cycles, hist) = step_program(exe, &mut s)?;
    let code = s
        .read_dm32(sym("__sharc_exit_code").ok_or("no exit code symbol")?)
        .ok_or("exit code unreadable")?;
    Ok(Exec {
        code,
        cycles,
        sim: s,
        hist,
    })
}

/// Per address: (executions, cycles).
type Hist = HashMap<u32, (u64, u64)>;

// TRLC-LINKS: REQ-TC-071, REQ-TC-527
/// Steps the loaded program until the core idles: (cycles, profile), or the crash, stop or
/// timeout of [`exec`].
fn step_program(exe: &Object, s: &mut Sharc) -> Result<(u64, Hist), String> {
    let code = crate::crash::CodeMap::of(exe);
    let mut trail = crate::crash::Trail::default();
    let mut bus = NullBus;
    let (mut steps, mut cycles, limit) = (0u64, 0u64, max_steps());
    let mut hist = Hist::new();
    while !s.core.idle {
        steps += 1;
        let pc = s.core.pc;
        trail.push(pc);
        if !code.contains(pc) {
            return Err(crate::crash::report(exe, &trail, pc));
        }
        if steps > limit {
            return Err(format!("timeout at pc {:#x}", pc));
        }
        let c = u64::from(s.step(&mut bus).map_err(|e| {
            let why = format!("{:?} at {:#x}", e, s.core.pc);
            crate::crash::stopped(exe, &trail, &why)
        })?);
        cycles += c;
        let e = hist.entry(pc).or_insert((0, 0));
        e.0 += 1;
        e.1 += c;
    }
    Ok((cycles, hist))
}

// TRLC-LINKS: REQ-TC-071
fn text_words(exe: &Object) -> BTreeMap<u32, u64> {
    let code = exe
        .sections
        .iter()
        .filter(|s| s.width == Width::W48 && s.flags.alloc && !s.flags.nobits);
    code.flat_map(|sec| {
        sec.data
            .iter()
            .enumerate()
            .map(move |(k, w)| (sec.addr + k as u32, *w))
    })
    .collect()
}

// TRLC-LINKS: REQ-TC-071
/// A 64-bit FNV-1a hash of the loaded contents of `exes` (every allocated section with
/// contents: its address, width and words), in order: equal for the same programs, so a
/// budget row can name the code it was measured on (crate::budget).
pub fn program_id(exes: &[&Object]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut eat = |x: u64| {
        for b in x.to_le_bytes() {
            h = (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3);
        }
    };
    for exe in exes {
        let loaded = exe
            .sections
            .iter()
            .filter(|s| s.flags.alloc && !s.flags.nobits);
        for sec in loaded {
            eat(u64::from(sec.addr));
            eat(u64::from(sec.width == Width::W48));
            eat(sec.data.len() as u64);
            sec.data.iter().for_each(|w| eat(*w));
        }
    }
    h
}

// TRLC-LINKS: REQ-TC-071
fn disasm(words: &BTreeMap<u32, u64>, pc: u32) -> Option<String> {
    words
        .get(&pc)
        .and_then(|w| sharc_isa::decode(*w, sharc_isa::Space::Isa).ok())
        .map(|i| i.to_string())
}

// TRLC-LINKS: REQ-TC-071
/// True if a disassembled instruction has a `DM(..)`/`PM(..)` access through I6 or I7 (the
/// frame and stack pointers, docs/abi.md): spills, reloads, locals in memory, saves, restores.
pub fn stack_access(t: &str) -> bool {
    ["DM(", "PM("].iter().any(|sp| {
        t.match_indices(sp).any(|(k, _)| {
            let rest = &t[k + 3..];
            let inner = &rest[..rest.find(')').unwrap_or(rest.len())];
            inner
                .split(|c: char| !c.is_ascii_alphanumeric())
                .any(|tok| tok == "I6" || tok == "I7")
        })
    })
}

// TRLC-LINKS: REQ-TC-071
/// Executed stack accesses and the `hot` most expensive instructions of a profile.
fn profile(exe: &Object, hist: &HashMap<u32, (u64, u64)>, hot: usize) -> (u64, Vec<Hot>) {
    let words = text_words(exe);
    let stack = hist
        .iter()
        .filter(|(pc, _)| disasm(&words, **pc).is_some_and(|t| stack_access(&t)))
        .map(|(_, (n, _))| n)
        .sum();
    let mut v: Vec<(u32, (u64, u64))> = hist.iter().map(|(a, c)| (*a, *c)).collect();
    v.sort_by_key(|x| (std::cmp::Reverse(x.1 .1), x.0));
    v.truncate(hot);
    v.sort();
    let mut fsyms: Vec<(u32, &str)> = exe
        .symbols
        .iter()
        .filter(|s| s.name.starts_with('_'))
        .map(|s| (s.value, s.name.as_str()))
        .collect();
    fsyms.sort();
    let hot = v
        .into_iter()
        .map(|(pc, (count, cycles))| Hot {
            pc,
            func: fsyms
                .iter()
                .rev()
                .find(|x| x.0 <= pc)
                .map_or(String::new(), |x| x.1.to_string()),
            count,
            cycles,
            text: disasm(&words, pc).unwrap_or_else(|| "?".into()),
        })
        .collect();
    (stack, hot)
}

/// Runs a kernel source: `out[..words]` and the cycles and stack accesses of `bench_run()`
/// (both programs' counts minus the `bench_init()`-only program's), and the `hot` most
/// expensive instructions of the full run.
// TRLC-LINKS: REQ-TC-071, REQ-TC-070
pub fn run(
    (src, name): (&str, &str),
    (words, hot): (u32, usize),
    o: &sharc_cc::driver::Opts,
) -> Result<Run, String> {
    run_edited((src, name), (words, hot), (o, &|_, a| a))
}

// TRLC-LINKS: REQ-TC-071
/// [`run`] with `edit` applied to the assembly of every source.
pub fn run_edited(
    (src, name): (&str, &str),
    (words, hot): (u32, usize),
    (o, edit): (&sharc_cc::driver::Opts, AsmEdit),
) -> Result<Run, String> {
    run_sources(&[(src, name)], (words, hot), (o, edit))
}

// TRLC-LINKS: REQ-TC-071, REQ-TC-151
/// [`run`] of a kernel made of several sources (C and `.sir`, by name), linked together.
pub fn run_sources(
    sources: &[(&str, &str)],
    (words, hot): (u32, usize),
    (o, edit): (&sharc_cc::driver::Opts, AsmEdit),
) -> Result<Run, String> {
    // The kernel is compiled once and linked into both programs: a large kernel (Faust
    // output) takes longer to compile than to run.
    let mut kernel = Vec::new();
    for (src, name) in sources {
        kernel.push((name.to_string(), compile_edited((name, src), o, edit)?));
    }
    run_objects(&kernel, (words, hot), (o, edit))
}

// TRLC-LINKS: REQ-TC-071, REQ-TC-1090
/// [`run_sources`] of sources already compiled (`kernel`, objects by name).
pub fn run_objects(
    kernel: &[(String, Object)],
    (words, hot): (u32, usize),
    (o, edit): (&sharc_cc::driver::Opts, AsmEdit),
) -> Result<Run, String> {
    let with_main = |main: &str| -> Result<Object, String> {
        let m = compile_edited(("main.c", main), o, edit)?;
        let mut objs = kernel.to_vec();
        objs.push(("main.c".to_string(), m));
        Ok(sharc_cc::driver::link(objs, o)?.exe)
    };
    measure((&with_main(MAIN_INIT)?, &with_main(MAIN_RUN)?), words, hot)
}

/// What a clocking profile run of several sources measured ([`profile_sources`]).
#[derive(Debug, Default)]
pub struct Profiled {
    /// The profile of every loop.
    pub profile: sharc_cc::clockprof::Profile,
    /// The lines of each source's loops, in the sources' order.
    pub by_source: Vec<sharc_cc::clockprof::Profile>,
    /// When the profile run's build bound no loop: its objects (by name), which are the
    /// build without a profile, so a measurement need not compile them again.
    pub unbound: Option<Vec<(String, Object)>>,
}

// TRLC-LINKS: REQ-TC-1024
/// A clocking profile run (sharc_cc::clockprof, docs/design/clocking.md 4.30) of the
/// sources with `bench_run()`: the program built with `-fclock-profile-generate` (every
/// clocked loop keeps its kernel) and without the pass, both run whole. For each loop the
/// gain decision weighed: its fires, the entries to its guard's routine, its calls, the
/// entries to its kernel, and the cycles of the routine and the exact iteration, in the
/// first; its samples, the iterations of its function's one hardware loop, and the cycles of
/// that loop's body, in the second (the loop whose cost an iteration is the decision's `T`).
/// A loop whose function has no single hardware loop in the plain program is left out, with
/// a note. The code under test is not changed: the simulator counts executions and cycles
/// by address.
pub fn clock_profile(
    sources: &[(&str, &str)],
    o: &sharc_cc::driver::Opts,
) -> Result<sharc_cc::clockprof::Profile, String> {
    Ok(profile_sources(sources, o)?.profile)
}

// TRLC-LINKS: REQ-TC-1024, REQ-TC-1090
/// [`clock_profile`] with each source's lines apart. When the profile run's build binds no
/// loop (no clocked loop the decision weighs), nothing is run: the profile is empty and the
/// build's objects are returned ([`Profiled::unbound`]).
pub fn profile_sources(
    sources: &[(&str, &str)],
    o: &sharc_cc::driver::Opts,
) -> Result<Profiled, String> {
    let generate = sharc_cc::driver::Opts {
        clock_profile_generate: true,
        clock_profile: None,
        ..o.clone()
    };
    let (mut objs, owner) = generated(sources, &generate)?;
    let mut out = Profiled {
        by_source: vec![Default::default(); sources.len()],
        ..Profiled::default()
    };
    if sharc_cc::clockprof::take_kept() == 0 {
        out.unbound = Some(objs);
        return Ok(out);
    }
    let main = compile_edited(("main.c", MAIN_RUN), &generate, &|_, a| a)?;
    objs.push(("main.c".to_string(), main));
    let clocked = sharc_cc::driver::link(objs, &generate)?.exe;
    let plain = sir::clock::settings::with("SIR_CLOCK", "0", || build_run(sources, &generate))?;
    let (k, p) = (exec(&clocked)?, exec(&plain)?);
    if (k.code, p.code) != (7, 7) {
        return Err(format!("crash: exit codes {} {}", k.code, p.code));
    }
    for (l, at) in &owner {
        let Some(e) = measured(l, ((&clocked, &k), (&plain, &p)), o.cpu)? else {
            continue;
        };
        out.profile.add(&l.func, l.key, e);
        out.by_source[*at].add(&l.func, l.key, e);
    }
    Ok(out)
}

/// A profile run's objects of `sources` (built with options `generate`), and the loops
/// the gain decision weighed in them, each with the index of its source.
type Generated = (
    Vec<(String, Object)>,
    Vec<(sharc_cc::clockprof::Loop, usize)>,
);

// TRLC-LINKS: REQ-TC-1024, REQ-TC-1090
/// The objects of `sources` built with `generate` (a profile run's options), and each
/// loop the gain decision weighed with the source it is in; the count of kept kernels
/// ([`sharc_cc::clockprof::take_kept`]) is the build's.
fn generated(
    sources: &[(&str, &str)],
    generate: &sharc_cc::driver::Opts,
) -> Result<Generated, String> {
    sharc_cc::clockprof::take_loops();
    sharc_cc::clockprof::take_kept();
    let mut objs = Vec::new();
    let mut owner = Vec::new();
    for (k, (src, name)) in sources.iter().enumerate() {
        objs.push((
            name.to_string(),
            compile_edited((name, src), generate, &|_, a| a)?,
        ));
        owner.extend(
            sharc_cc::clockprof::take_loops()
                .into_iter()
                .map(|l| (l, k)),
        );
    }
    Ok((objs, owner))
}

// TRLC-LINKS: REQ-TC-1024
/// What the runs measured of loop `l`: `clocked` (the profile run's program, run as `k`)
/// and `plain` (without the pass, run as `p`) on processor `cpu`. None, with a note, when
/// its function has no single hardware loop in the plain program.
fn measured(
    l: &sharc_cc::clockprof::Loop,
    ((clocked, k), (plain, p)): ((&Object, &Exec), (&Object, &Exec)),
    cpu: sharc_isa::target::Cpu,
) -> Result<Option<sharc_cc::clockprof::Entry>, String> {
    let entries = |s: &str| {
        let a = symbol(clocked, s).ok_or_else(|| format!("no symbol {s}"))?;
        Ok::<u64, String>(k.hist.get(&a).map_or(0, |c| c.0))
    };
    let (samples, plain_cycles) = match iterations((plain, cpu), &p.hist, &l.func) {
        Ok(n) => n,
        Err(e) => {
            eprintln!(
                "sharc-bench: note: clock profile: {} left out ({e})",
                l.func
            );
            return Ok(None);
        }
    };
    let fire_cycles = [&l.routine, &l.exact]
        .iter()
        .map(|f| function(clocked, f).map(|r| cycles(&k.hist, r)))
        .sum::<Result<u64, String>>()?;
    Ok(Some(sharc_cc::clockprof::Entry {
        samples,
        fires: entries(&l.routine)?,
        calls: entries(&l.kernel)?,
        plain_cycles,
        fire_cycles,
    }))
}

/// The clocking profile a measurement is compiled with, and the objects of the sources when
/// the profile run built them as the measurement would (no loop bound, no profile).
pub type Profiling = (
    Option<sharc_cc::clockprof::Profile>,
    Option<Vec<(String, Object)>>,
);

// TRLC-LINKS: REQ-TC-1090
/// sharc-bench's profile run of `sources` (read from `paths`) before a measurement
/// (docs/design/clocking.md 4.35): the profile to compile with, written to `out` when given
/// ([`clock_profile`]'s whole profile), else each source's lines to `PATH.clockprof` beside
/// it over the lines of the same code already there (the lines of other code, another
/// processor's or other options', are kept), with a note. When the profile run's build binds
/// no loop: no profile, nothing written beside the sources, and that build's objects.
pub fn profile_written(
    (sources, paths): (&[(&str, &str)], &[&str]),
    o: &sharc_cc::driver::Opts,
    out: Option<&str>,
) -> Result<Profiling, String> {
    let p = profile_sources(sources, o)?;
    if let Some(f) = out {
        std::fs::write(f, p.profile.text()).map_err(|e| format!("{}: {}", f, e))?;
    }
    if let Some(objs) = p.unbound {
        return Ok((None, Some(objs)));
    }
    if out.is_none() {
        write_beside(paths, &p.by_source)?;
    }
    Ok((Some(p.profile), None))
}

// TRLC-LINKS: REQ-TC-1090
/// Writes each source's profile lines (`by_source`, in the order of `paths`) to
/// `PATH.clockprof` over the lines of the same code already there; a note for each.
fn write_beside(paths: &[&str], by_source: &[sharc_cc::clockprof::Profile]) -> Result<(), String> {
    for (path, lines) in paths.iter().zip(by_source) {
        if lines.is_empty() {
            continue;
        }
        let f = format!("{path}.clockprof");
        let old = match std::fs::read_to_string(&f) {
            Ok(t) => sharc_cc::clockprof::Profile::parse(&t).map_err(|e| format!("{f}: {e}"))?,
            Err(_) => Default::default(),
        };
        std::fs::write(&f, old.updated(lines).text()).map_err(|e| format!("{f}: {e}"))?;
        eprintln!("sharc-bench: note: clock profile written to {f}");
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-1024
/// The sources and the harness's `main` (`bench_init(); bench_run();`) compiled with `o`,
/// linked.
fn build_run(sources: &[(&str, &str)], o: &sharc_cc::driver::Opts) -> Result<Object, String> {
    let mut objs = Vec::new();
    for (src, name) in sources.iter().chain([&(MAIN_RUN, "main.c")]) {
        objs.push((name.to_string(), compile_edited((name, src), o, &|_, a| a)?));
    }
    Ok(sharc_cc::driver::link(objs, o)?.exe)
}

// TRLC-LINKS: REQ-TC-1024
/// The address of symbol `name` of `exe`.
fn symbol(exe: &Object, name: &str) -> Option<u32> {
    exe.symbols.iter().find(|s| s.name == name).map(|s| s.value)
}

// TRLC-LINKS: REQ-TC-1024
/// The code addresses of function `func` of `exe`: from its symbol to the next code symbol.
fn function(exe: &Object, func: &str) -> Result<std::ops::Range<u32>, String> {
    let words = text_words(exe);
    let start = symbol(exe, func).ok_or_else(|| format!("no symbol {func}"))?;
    let next = exe
        .symbols
        .iter()
        .map(|s| s.value)
        .filter(|&v| v > start && words.contains_key(&v))
        .min()
        .unwrap_or(u32::MAX);
    Ok(start..next)
}

// TRLC-LINKS: REQ-TC-1024
/// The cycles `hist` counts at the addresses of `r`.
fn cycles(hist: &Hist, r: std::ops::Range<u32>) -> u64 {
    hist.iter()
        .filter(|(pc, _)| r.contains(pc))
        .map(|(_, c)| c.1)
        .sum()
}

// TRLC-LINKS: REQ-TC-1024
/// The iterations the one hardware loop of function `func` of `exe` ran (the executions of
/// its last instruction in `hist`) and the cycles of its body, its code decoded for `cpu`
/// (a SHARC+ `DO`'s offset has 23 bits and the loop mode above them); `Err` when the
/// function's code has no `DO` or more than one.
fn iterations(
    (exe, cpu): (&Object, sharc_isa::target::Cpu),
    hist: &Hist,
    func: &str,
) -> Result<(u64, u64), String> {
    let words = text_words(exe);
    let loops: Vec<(u32, u32)> = words
        .range(function(exe, func)?)
        .filter_map(|(&pc, &w)| {
            let i = sharc_isa::target::decode(w, sharc_isa::Space::Isa, cpu).ok()?;
            i.insn.loop_end(pc).map(|e| (pc + 1, e))
        })
        .collect();
    match loops.as_slice() {
        [(first, end)] => Ok((
            hist.get(end).map_or(0, |c| c.0),
            cycles(hist, *first..end + 1),
        )),
        e => Err(format!("{} hardware loops in its plain code", e.len())),
    }
}

// TRLC-LINKS: REQ-TC-071
/// One source compiled with `o` and `edit` applied to its assembly, assembled.
fn compile_edited(
    (name, src): (&str, &str),
    o: &sharc_cc::driver::Opts,
    edit: AsmEdit,
) -> Result<Object, String> {
    let asm = edit(name, sharc_cc::driver::to_asm(src, name, o)?);
    keep_asm(name, &asm);
    sharc_cc::driver::assemble(&asm, name, o)
}

// TRLC-LINKS: REQ-TC-071
/// With `SHARC_BENCH_ASM_DIR` set, writes `asm` there as `<name>.s` (to compare the code two
/// compiler builds emit for a benchmark). A write failure is reported, not fatal.
fn keep_asm(name: &str, asm: &str) {
    let Some(dir) = std::env::var_os("SHARC_BENCH_ASM_DIR") else {
        return;
    };
    let path = std::path::Path::new(&dir).join(format!("{name}.s"));
    if let Err(e) = std::fs::write(&path, asm) {
        eprintln!("{}: {e}", path.display());
    }
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-092
/// Runs a kernel on the simulator's SHARC+ core: compiled with `codegen` (its `-mcpu` sets the
/// schedule), assembled for SHARC+ (the assembler's SHARC+ loop rules and F1-active loops,
/// `codegen.no_f1_loops`) and linked as a SHARC+ program: the ADSP-21569 memory map
/// (sharc-ld/mem/adsp21569.mem) and the SHARC+ run-time library, as `-mcpu=adsp-2156x` links.
/// The ELF flags then select the SHARC+ core in [`crate::simrun::load`].
pub fn run_on_sharc_plus(
    (src, name): (&str, &str),
    words: u32,
    codegen: &sharc_cc::driver::Opts,
) -> Result<Run, String> {
    let exe0 = build_for_plus_core(&[(name, src), ("main.c", MAIN_INIT)], codegen)?;
    let exe1 = build_for_plus_core(&[(name, src), ("main.c", MAIN_RUN)], codegen)?;
    measure((&exe0, &exe1), words, 0)
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-131, REQ-TC-092
/// The sources compiled with `codegen`, assembled and linked for SHARC+ (whatever schedule
/// `codegen.cpu` asks for: the SHARC+ instruction set is a superset of the 2146x one).
pub fn build_for_plus_core(
    sources: &[(&str, &str)],
    codegen: &sharc_cc::driver::Opts,
) -> Result<Object, String> {
    let plus = sharc_cc::driver::Opts {
        cpu: sharc_isa::target::Cpu::Adsp2156x,
        ..codegen.clone()
    };
    let mut objs = Vec::new();
    for (name, src) in sources {
        let asm = sharc_cc::driver::to_asm(src, name, codegen)?;
        objs.push((
            name.to_string(),
            sharc_cc::driver::assemble(&asm, name, &plus)?,
        ));
    }
    Ok(sharc_cc::driver::link(objs, &plus)?.exe)
}

// TRLC-LINKS: REQ-TC-071
/// `bench_run()`'s output, cycles and stack accesses: the run program's counts minus the
/// init-only program's.
fn measure((exe0, exe1): (&Object, &Object), words: u32, hot: usize) -> Result<Run, String> {
    let r0 = exec(exe0)?;
    let mut r1 = exec(exe1)?;
    if (r0.code, r1.code) != (7, 7) {
        return Err(format!("crash: exit codes {} {}", r0.code, r1.code));
    }
    let (st0, _) = profile(exe0, &r0.hist, 0);
    let (st1, hot) = profile(exe1, &r1.hist, hot);
    let a = exe1
        .symbols
        .iter()
        .find(|s| s.name == "_out")
        .ok_or("no _out")?
        .value;
    let out = (0..words)
        .map(|i| crate::simrun::read_dm32(&mut r1.sim, a + i).ok_or("out[] unreadable"))
        .collect::<Result<Vec<u32>, _>>()?;
    Ok(Run {
        out,
        cycles: r1.cycles - r0.cycles,
        stack: st1.saturating_sub(st0),
        code: program_id(&[exe0, exe1]),
        hot,
    })
}

#[cfg(test)]
mod tests {
    use super::stack_access;

    // TRLC-LINKS: REQ-TC-071
    #[test]
    fn stack_accesses() {
        assert!(stack_access("R4 = DM(-3, I6)"));
        assert!(stack_access("DM(I7, M7) = R2"));
        assert!(!stack_access("R4 = DM(I4, M6)"));
        assert!(!stack_access("F8 = F8 + F12"));
    }
}
