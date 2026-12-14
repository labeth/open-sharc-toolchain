// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Kernels for clocked loops (`sharc_cc::clockk`, REQ-TC-833, REQ-TC-834, REQ-TC-836): a
//! clocked loop bound to an engine kernel, with the exact iteration compiled by the
//! backend and called through the shim, leaves the same state and output words in the
//! simulator as the original loop in the interpreter: with the guard as proved and with
//! the guard firing on every sample, for block sizes 1, 2, 3 and 64 and events at the
//! first, a middle and the last sample of a block, on the ADSP-2146x and the ADSP-2156x.

mod clockk_bands;
mod simrun;
use clockk_bands::{cross_module, want_of, wide_got, wide_module, wide_want};
use clockk_bands::{got, module, pair_got, pair_module, pair_want, want, BANDS, BLOCK, EVENTS};
use clockk_bands::{pm_module, resident_want_of};
use clockk_bands::{resident_got, resident_module, resident_want, RESERVE};
use sharc_isa::target::Cpu;
use sir::interp::Val;

/// The processors every program of these tests is compiled for and run on.
const CPUS: [Cpu; 2] = [Cpu::Adsp2146x, Cpu::Adsp2156x];

// TRLC-LINKS: REQ-TC-833
/// The FNV-1a hash of `words` (for the record of a run).
fn hash(words: &[u32]) -> u32 {
    let bytes = words.iter().flat_map(|w| w.to_le_bytes());
    bytes.fold(0x811c_9dc5u32, |h, b| {
        (h ^ u32::from(b)).wrapping_mul(0x0100_0193)
    })
}

/// How the program is compiled.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Build {
    /// As it is: today's code for the loop.
    Loop,
    /// The loop bound to its kernel: the guard is a call after the hot stores, the
    /// routine runs the rest of the exact iteration.
    Kernel,
    /// The same with the guard firing on every sample.
    Fired,
    /// The loop bound to its kernel with the guard as an exit before the hot stores: the
    /// routine runs the whole exact iteration.
    Exit,
    /// The same with the guard firing on every sample.
    ExitFired,
    /// As `Kernel`, with the rows of an active mode forced instead of tested: the guard
    /// fires on every sample of such a mode.
    Forced,
    /// As `Kernel` and `Exit`, with the instance words of the hot path a record the
    /// engine lays out in the kernel's instance (where that is in the program's reserve).
    Record,
    ExitRecord,
    /// As `Record` and `ExitRecord`, with the record and the tables on the PM bus: in the
    /// kernel's part in program memory where the program's reserve has one.
    RecordPm,
    ExitRecordPm,
    /// As `Record`, with the values that change at edges only computed there and the
    /// words the call guard keeps taken from the tests' loads (REQ-TC-933, REQ-TC-936).
    RecordHoist,
    /// As `RecordHoist`, with the counters' flip tests as one deadline test (REQ-TC-935).
    RecordDeadline,
}

/// Every build.
const BUILDS: [Build; 6] = [
    Build::Loop,
    Build::Kernel,
    Build::Fired,
    Build::Exit,
    Build::ExitFired,
    Build::Forced,
];

// TRLC-LINKS: REQ-TC-833, REQ-TC-834
/// The linked program for `b`.
fn linked(b: Build, cpu: Cpu) -> simrun::Linked {
    linked_of(module("pm"), (b, cpu), "f")
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-834
/// Module `m` compiled for `b` on `cpu` and linked for calls of `entry`.
fn linked_of(m: sir::Module, (b, cpu): (Build, Cpu), entry: &str) -> simrun::Linked {
    let asm = asm_of(m, b, cpu);
    simrun::build_for(&asm, entry, cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"))
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-834, REQ-TC-837
/// The assembly of module `m` compiled for `b`: nothing of the binding is a static block.
fn asm_of(mut m: sir::Module, b: Build, cpu: Cpu) -> String {
    if b != Build::Loop {
        let how = sir::clock::Guard {
            fire: matches!(b, Build::Fired | Build::ExitFired),
            exit: matches!(
                b,
                Build::Exit | Build::ExitFired | Build::ExitRecord | Build::ExitRecordPm
            ),
            force: Some(b == Build::Forced),
            freeze: Some(false),
            record: Some(matches!(
                b,
                Build::Record
                    | Build::ExitRecord
                    | Build::RecordPm
                    | Build::ExitRecordPm
                    | Build::RecordHoist
                    | Build::RecordDeadline
            )),
            pm: Some(matches!(b, Build::RecordPm | Build::ExitRecordPm)),
            hoist: Some(matches!(b, Build::RecordHoist | Build::RecordDeadline)),
            deadline: Some(b == Build::RecordDeadline),
            fast_fire: None,
        };
        let bound = sharc_cc::clockk::bind_module(&mut m, cpu, how);
        assert_eq!(bound, 1, "the loop is bound\n{m}");
        sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    }
    let o = sharc_cc::driver::Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::compile_opts(&m, &o).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    let stat = asm.lines().any(|l| l.contains("_env") || l.contains("_sv"));
    assert!(!stat, "no static block of the binding\n{asm}");
    asm
}

// TRLC-LINKS: REQ-TC-834
/// Not a check: prints, per build of the band program, the core cycles a sample costs on
/// the quiet input (the difference of two block lengths) and the statements of the
/// assembly. `Fired` and `ExitFired` are the always-fire cost.
/// `cargo test --release -p sharc-cc --test clockk_sim -- --ignored --nocapture measure`
#[test]
#[ignore = "a measurement"]
fn measure_bands() {
    CPUS.into_iter().for_each(measure_bands_on);
}

// TRLC-LINKS: REQ-TC-834, REQ-TC-866
/// [`measure_bands`] on `cpu`.
fn measure_bands_on(cpu: Cpu) {
    let cycles = |l: &simrun::Linked, n: usize| {
        let m = module("dm");
        let tys = m.func("f").unwrap().sig.params.clone();
        let (d, x, y) = (l.sym("d"), l.sym("x"), l.sym("y"));
        let args = [Val::W(d), Val::i32(n as i32), Val::W(x), Val::W(y)];
        let (words, nstack) = simrun::layout(&args, &tys, 4);
        simrun::run(l, &words, nstack).unwrap().2
    };
    for b in BUILDS {
        let asm = asm_of(module("pm"), b, cpu);
        let code = asm.lines().filter(|l| l.trim_end().ends_with(';')).count();
        let l = simrun::build_for(&asm, "f", cpu).unwrap();
        let (short, long) = (cycles(&l, BLOCK / 2), cycles(&l, BLOCK));
        let each = (long - short) as f64 / (BLOCK / 2) as f64;
        let what = format!("{cpu:?} {b:?}: {each:.2} cycles a sample");
        eprintln!("{what}, block of {BLOCK}: {long}, statements {code}");
    }
}

// TRLC-LINKS: REQ-TC-833
/// One block of `n` samples of pattern `p` (event at `e`) on every build.
fn case(builds: &[(Build, simrun::Linked)], n: usize, (p, e): (usize, Option<usize>)) {
    let w = want("pm", n, p);
    let latched = w[4 * BANDS..5 * BANDS].iter().any(|x| *x != 0);
    assert_eq!(latched, e.is_some(), "an event latches: n {n} event {e:?}");
    eprintln!("n {n:2} event {e:?}: hash {:08x}", hash(&w));
    for (b, l) in builds {
        assert_eq!(got(l, n, p), w, "{b:?}: n = {n}, event at {e:?}");
    }
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-834, REQ-TC-836
#[test]
fn bound_bands_match_the_interpreter() {
    CPUS.into_iter()
        .for_each(bound_bands_match_the_interpreter_on);
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-866
/// [`bound_bands_match_the_interpreter`] on `cpu`.
fn bound_bands_match_the_interpreter_on(cpu: Cpu) {
    let builds = BUILDS.map(|b| (b, linked(b, cpu)));
    // An event at the first, a middle or the last sample of the block, or none.
    let placed = |n: usize, e: &Option<usize>| e.is_none_or(|k| k == 0 || k == n / 2 || k + 1 == n);
    for n in [1, 2, 3, BLOCK] {
        let events = EVENTS.iter().enumerate().filter(|(_, e)| placed(n, e));
        events.for_each(|(p, e)| case(&builds, n, (p, *e)));
    }
    let quiet = builds.iter().map(|(_, l)| got(l, 0, 0));
    assert!(
        quiet.into_iter().all(|w| w == want("pm", 0, 0)),
        "no sample"
    );
}

// TRLC-LINKS: REQ-TC-837
/// Two instances with their own outside value (the clear threshold, an argument of each
/// call), a block of each in turn: the exact iteration reads the value of its own call.
#[test]
fn two_instances_take_turns() {
    CPUS.into_iter().for_each(two_instances_take_turns_on);
}

// TRLC-LINKS: REQ-TC-837, REQ-TC-866
/// [`two_instances_take_turns`] on `cpu`.
fn two_instances_take_turns_on(cpu: Cpu) {
    let builds = BUILDS;
    let builds = builds.map(|b| (b, linked_of(pair_module(), (b, cpu), "g")));
    for n in [1, 2, 3, BLOCK / 2] {
        let w = pair_want(n);
        let (d, d2) = (&w[..5 * BANDS], &w[5 * BANDS..10 * BANDS]);
        assert_ne!(d, d2, "the instances differ");
        eprintln!("pair n {n:2}: hash {:08x}", hash(&w));
        for (b, l) in &builds {
            assert_eq!(pair_got(l, n), w, "{b:?}: n = {n}");
        }
    }
}

// TRLC-LINKS: REQ-TC-869, REQ-TC-900, REQ-TC-933, REQ-TC-935, REQ-TC-936
/// The kernel's instance in the reserve of the program's instance: two instances in turn,
/// an `init` function between calls of one of them (new coefficients, which the kernel
/// keeps as table words) and a call of one sample that takes the loop (with the event at
/// that sample for `n = 2`, a mode change the kernel's table words depend on). The
/// assembly makes no block of the call for the kernel's instance. The record builds keep
/// the hot words in the kernel's instance during a call (REQ-TC-900); one of them hoists
/// (REQ-TC-933, REQ-TC-936), one also tests a counter deadline (REQ-TC-935).
#[test]
fn resident_instances_match_the_interpreter() {
    CPUS.into_iter()
        .for_each(resident_instances_match_the_interpreter_on);
}

// TRLC-LINKS: REQ-TC-869
/// [`resident_instances_match_the_interpreter`] on `cpu`.
fn resident_instances_match_the_interpreter_on(cpu: Cpu) {
    let records = [
        Build::Record,
        Build::ExitRecord,
        Build::RecordHoist,
        Build::RecordDeadline,
    ];
    let builds = BUILDS.into_iter().chain(records);
    let builds: Vec<_> = builds
        .map(|b| (b, linked_of(resident_module(), (b, cpu), "h")))
        .collect();
    // The kernel's instance is no block of the call: `f` makes no stack block.
    let stack = |mut m: sir::Module| {
        let how = sir::clock::Guard {
            force: Some(false),
            freeze: Some(false),
            ..Default::default()
        };
        let bound = sharc_cc::clockk::bind_module(&mut m, cpu, how);
        assert_eq!(bound, 1, "the loop is bound\n{m}");
        let f = m.func("f").unwrap();
        let insts = f.blocks.iter().flat_map(|b| &b.insts);
        insts.filter(|i| i.op == sir::Opcode::Stack).count()
    };
    assert!(RESERVE > 0 && stack(resident_module()) == 0);
    assert_ne!(
        stack(pair_module()),
        0,
        "without a reserve the block is in the frame"
    );
    for n in [1, 2, 3, BLOCK / 2 - 1] {
        let w = resident_want(n);
        eprintln!("resident n {n:2}: hash {:08x}", hash(&w));
        for (b, l) in &builds {
            assert_eq!(resident_got(l, n), w, "{b:?}: n = {n}");
        }
    }
}

// TRLC-LINKS: REQ-TC-930, REQ-TC-931
/// The kernel's instance with a part in program memory (docs/design/clocking.md 4.18): the
/// resident program whose reserve has a part in program memory, each instance's own block
/// there, run as [`resident_instances_match_the_interpreter`] runs it. The record builds
/// let the engine choose the bus of the record and the tables; the PM builds put both on
/// the PM bus, so the kernel's instance has a part in program memory: the bound function
/// reads its address from the instance, the bound block fills its table words and copies
/// the record there, and the exact iteration reads and writes the record there.
#[test]
fn pm_parts_match_the_interpreter() {
    CPUS.into_iter().for_each(pm_parts_match_the_interpreter_on);
}

// TRLC-LINKS: REQ-TC-930, REQ-TC-931
/// [`pm_parts_match_the_interpreter`] on `cpu`.
fn pm_parts_match_the_interpreter_on(cpu: Cpu) {
    let all = [Build::Loop, Build::Kernel, Build::Exit, Build::ExitFired];
    let records = [
        Build::Record,
        Build::ExitRecord,
        Build::RecordPm,
        Build::ExitRecordPm,
    ];
    let builds: Vec<_> = all
        .into_iter()
        .chain(records)
        .map(|b| (b, linked_of(pm_module(), (b, cpu), "h")))
        .collect();
    // With the PM builds the bound function loads the address of the part in program
    // memory (and stores it in word 0 of the kernel's instance).
    for exit in [false, true] {
        let mut m = pm_module();
        let how = sir::clock::Guard {
            exit,
            force: Some(false),
            freeze: Some(false),
            record: Some(true),
            pm: Some(true),
            ..Default::default()
        };
        assert_eq!(sharc_cc::clockk::bind_module(&mut m, cpu, how), 1);
        let f = m.func("f").unwrap();
        let mut insts = f.blocks.iter().flat_map(|b| &b.insts);
        let pm = sir::Type::Ptr(sir::Space::Pm);
        let part = insts.any(|i| i.op == sir::Opcode::Load && i.ty == Some(pm));
        assert!(
            part,
            "the kernel's instance has a part in program memory\n{m}"
        );
    }
    let m = pm_module();
    for n in [1, 2, 3, BLOCK / 2 - 1] {
        let w = resident_want_of(&m, n);
        assert_eq!(
            w,
            resident_want(n),
            "the part in program memory is not the program's"
        );
        eprintln!("pm part n {n:2}: hash {:08x}", hash(&w));
        for (b, l) in &builds {
            assert_eq!(resident_got(l, n), w, "{b:?}: n = {n}");
        }
    }
}

// TRLC-LINKS: REQ-TC-862
/// The guard of a call description lists what the routine's function touches. In the
/// pair program a set event clears envelopes the hot iteration has stored: the routine
/// writes instance objects besides the table words, reads hot results back from the
/// instance, and reads no table word and no input sample (the hot values it needs are in
/// the instance). An exit guard has no such lists.
#[test]
fn the_guard_lists_what_the_routine_touches() {
    let guard = |exit: bool| {
        let how = sir::clock::Guard {
            exit,
            ..Default::default()
        };
        let descs = sharc_cc::clockk::descriptions(&pair_module(), how);
        assert_eq!(descs.len(), 1, "one clocked loop");
        let line = descs[0].lines().find(|l| l.starts_with("guard "));
        line.expect("a guard").to_string()
    };
    let call = guard(false);
    let (head, reads) = call.split_once(" reads ").expect("a reads clause");
    let (_, writes) = head.split_once(" writes ").expect("a writes clause");
    let inst = |list: &str| list.split(',').filter(|o| o.starts_with("INST@")).count();
    assert!(0 < inst(writes) && inst(writes) < inst(reads), "{call}");
    let hot_only = !reads.contains("TAB.") && !reads.contains("S0@0");
    assert!(hot_only && writes.contains("TAB."), "{call}");
    assert!(!guard(true).contains(" reads "));
}

// TRLC-LINKS: REQ-TC-838
/// A kernel of four pointers (the instance, the input and two output blocks) with an
/// outside value: the fourth pointer and the count are stack arguments of the kernel, the
/// fourth and fifth argument of the exact iteration stack arguments of the routine's call.
#[test]
fn four_pointers_bind() {
    CPUS.into_iter().for_each(four_pointers_bind_on);
}

// TRLC-LINKS: REQ-TC-838, REQ-TC-866
/// [`four_pointers_bind`] on `cpu`.
fn four_pointers_bind_on(cpu: Cpu) {
    let builds = BUILDS;
    let builds = builds.map(|b| (b, linked_of(wide_module(), (b, cpu), "f")));
    let placed = |n: usize, e: &Option<usize>| e.is_none_or(|k| k < n);
    let runs = [1, 2, 3, BLOCK].into_iter().flat_map(|n| {
        let pats = EVENTS.iter().enumerate().filter(move |(_, e)| placed(n, e));
        pats.map(move |(p, _)| (n, p))
    });
    for (n, p) in runs {
        let w = wide_want(n, p);
        eprintln!("wide n {n:2} pattern {p}: hash {:08x}", hash(&w));
        let same = |(b, l): &(Build, simrun::Linked)| (wide_got(l, n, p) == w).then_some(*b);
        let ok: Vec<Build> = builds.iter().filter_map(same).collect();
        assert_eq!(ok.len(), builds.len(), "n = {n}, pattern {p}: only {ok:?}");
    }
}

// TRLC-LINKS: REQ-TC-865
/// A test that reads a word the hot iteration stores: the clear event of this program is a
/// rising crossing (the filter above zero, its state of the sample before not), so the
/// guard's test needs the state as the iteration found it although its call stands after
/// the stores. Every build leaves the interpreter's words. (The statement order itself is
/// checked on a description: sir-smt `a_test_loads_before_the_stores`.)
#[test]
fn a_test_reads_the_word_as_the_iteration_found_it() {
    CPUS.into_iter()
        .for_each(a_test_reads_the_word_as_the_iteration_found_it_on);
}

// TRLC-LINKS: REQ-TC-865, REQ-TC-866
/// [`a_test_reads_the_word_as_the_iteration_found_it`] on `cpu`.
fn a_test_reads_the_word_as_the_iteration_found_it_on(cpu: Cpu) {
    let m = cross_module();
    let builds = BUILDS.map(|b| (b, linked_of(cross_module(), (b, cpu), "f")));
    for (p, e) in EVENTS.iter().enumerate() {
        let w = want_of(&m, BLOCK, p);
        for (b, l) in &builds {
            assert_eq!(got(l, BLOCK, p), w, "{b:?}: pattern {p}, event at {e:?}");
        }
    }
}

// TRLC-LINKS: REQ-TC-951, REQ-TC-956
/// Compiles `m` with guard `how` on `cpu` (through `bind_module` + `compile_opts`),
/// verifying SIR validity and no static binding blocks.
fn asm_with_guard(mut m: sir::Module, how: sir::clock::Guard, cpu: Cpu) -> String {
    let bound = sharc_cc::clockk::bind_module(&mut m, cpu, how);
    assert_eq!(bound, 1, "the loop is bound\n{m}");
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    let o = sharc_cc::driver::Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::compile_opts(&m, &o).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    let stat = asm.lines().any(|l| l.contains("_env") || l.contains("_sv"));
    assert!(!stat, "no static block of the binding\n{asm}");
    asm
}

// TRLC-LINKS: REQ-TC-956
/// Whether trimmed assembly line `t` terminates the current function body.
fn is_func_end(t: &str) -> bool {
    t.starts_with(".section") || (t.ends_with(':') && !t.starts_with(".L"))
}

// TRLC-LINKS: REQ-TC-956
/// Whether trimmed assembly line `t` is an executable instruction line.
fn is_asm_inst(t: &str) -> bool {
    !t.is_empty() && !t.starts_with('.') && !t.ends_with(':')
}

// TRLC-LINKS: REQ-TC-956
/// Instruction lines in assembly `asm` for function symbol `sym` (up to the next label
/// outside the function or `.section`).
fn func_insts(asm: &str, sym: &str) -> Vec<String> {
    let header = format!("{sym}:");
    asm.lines()
        .map(str::trim)
        .skip_while(|t| *t != header)
        .skip(1)
        .take_while(|t| !is_func_end(t))
        .filter(|t| is_asm_inst(t))
        .map(str::to_string)
        .collect()
}

// TRLC-LINKS: REQ-TC-951
/// Builds a [`sir::clock::Guard`] for fast-fire tests with forcing/freezing off.
fn ff_guard(
    (exit, fire): (bool, bool),
    (record, pm): (bool, bool),
    fast_fire: Option<bool>,
) -> sir::clock::Guard {
    sir::clock::Guard {
        fire,
        exit,
        force: Some(false),
        freeze: Some(false),
        record: Some(record),
        pm: Some(pm),
        hoist: Some(false),
        deadline: Some(false),
        fast_fire,
    }
}

// TRLC-LINKS: REQ-TC-951, REQ-TC-952, REQ-TC-954, REQ-TC-956
/// Verifies off-by-default identity, lean shim shrinkage, and exit-guard non-resident
/// bit-exactness on `cpu`.
fn check_fast_fire_exit_and_shim(cpu: Cpu) {
    let asm_default = asm_with_guard(
        module("pm"),
        ff_guard((true, true), (false, false), None),
        cpu,
    );
    if cpu == Cpu::Adsp2146x {
        let asm_off = asm_with_guard(
            module("pm"),
            ff_guard((true, true), (false, false), Some(false)),
            cpu,
        );
        assert_eq!(asm_default, asm_off, "default output changed when off");
    }
    let asm_on = asm_with_guard(
        module("pm"),
        ff_guard((true, true), (false, false), Some(true)),
        cpu,
    );
    let shim_off = func_insts(&asm_default, "_ckf_1_cold");
    let shim_on = func_insts(&asm_on, "_ckf_1_cold");
    assert!(
        !shim_on.is_empty() && shim_on.len() < shim_off.len(),
        "fast-fire shim must be shorter ({} vs {})\n{asm_on}",
        shim_on.len(),
        shim_off.len()
    );
    let linked = simrun::build_for(&asm_on, "f", cpu).unwrap_or_else(|e| panic!("{e}\n{asm_on}"));
    for p in [0, 1, 4] {
        assert_eq!(
            got(&linked, BLOCK, p),
            want("pm", BLOCK, p),
            "pm exit fire pattern={p} on {cpu:?}"
        );
    }
}

// TRLC-LINKS: REQ-TC-951, REQ-TC-952, REQ-TC-954, REQ-TC-955, REQ-TC-956
/// Verifies resident + record + PM-part + env fast-fire bit-exactness on `cpu` for an
/// exit (`exit = true`) or call (`exit = false`) guard.
fn check_fast_fire_resident_pm(cpu: Cpu, exit: bool) {
    let asm = asm_with_guard(
        pm_module(),
        ff_guard((exit, true), (true, true), Some(true)),
        cpu,
    );
    let linked = simrun::build_for(&asm, "h", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
    for n in [2, BLOCK / 2 - 1] {
        assert_eq!(
            resident_got(&linked, n),
            resident_want(n),
            "pm exit={exit} record=true pm=true n={n} on {cpu:?}"
        );
    }
}

// TRLC-LINKS: REQ-TC-951, REQ-TC-952, REQ-TC-954, REQ-TC-955, REQ-TC-956
/// Fast-fire mode (`Guard::fast_fire = Some(true)`) matches the interpreter bit-for-bit
/// across exit, call, resident, record and PM-part kernels on both CPUs, keeps default
/// output byte-identical when off, and emits a shorter lean shim (fails when off).
#[test]
fn fast_fire_matches_the_interpreter() {
    for cpu in CPUS {
        check_fast_fire_exit_and_shim(cpu);
        check_fast_fire_resident_pm(cpu, true);
        check_fast_fire_resident_pm(cpu, false);
    }
}

/// Shared constants emitted into the entry block of [`fast_fire_bench_module`].
struct BenchConsts {
    c0: sir::Value,
    c1: sir::Value,
    f0: sir::Value,
    fdecay: sir::Value,
    fhalf: sir::Value,
    fone5: sir::Value,
    fmin: sir::Value,
    fmax: sir::Value,
    fthr: sir::Value,
    fp1: sir::Value,
}

/// Per-band hot-path outputs passed to the guarded crossing blocks.
struct BandOut {
    z: sir::Value,
    z_old: sir::Value,
    e: sir::Value,
    cross: sir::Value,
}

/// Small SIR builder for [`fast_fire_bench_module`].
struct BenchBuilder {
    f: sir::Function,
    p_inst: sir::Value,
    p_in: sir::Value,
    p_out: sir::Value,
    p_n: sir::Value,
}

// TRLC-LINKS: REQ-TC-952
/// Builds function attributes (reserve and mode word range facts) for `@run`.
fn bench_run_attrs() -> sir::FuncAttrs {
    use sir::{FuncAttrs, ObjRef, Region, RegionKind, Reserve};
    FuncAttrs {
        export: true,
        noalias: vec![(0, 160)],
        reserve: Some(Reserve {
            param: 0,
            off: 32,
            words: 128,
            pm: None,
        }),
        regions: [8u32, 9, 10, 11]
            .into_iter()
            .map(|off| Region {
                obj: ObjRef::Param(0),
                off,
                words: 1,
                kind: RegionKind::Range { lo: 0, hi: 1 },
            })
            .collect(),
        ..Default::default()
    }
}

impl BenchBuilder {
    // TRLC-LINKS: REQ-TC-952
    /// Initializes `@run(ptr.dm, ptr.pm, ptr.dm, i32)` with reserve and mode range facts.
    fn new() -> Self {
        use sir::{Function, Sig, Space, Type};
        let mut f = Function {
            name: "run".into(),
            sig: Sig {
                params: vec![
                    Type::Ptr(Space::Dm),
                    Type::Ptr(Space::Pm),
                    Type::Ptr(Space::Dm),
                    Type::I32,
                ],
                ret: None,
                variadic: false,
            },
            attrs: bench_run_attrs(),
            values: Vec::new(),
            blocks: Vec::new(),
        };
        f.add_block();
        let p_inst = f.new_value(Type::Ptr(Space::Dm));
        let p_in = f.new_value(Type::Ptr(Space::Pm));
        let p_out = f.new_value(Type::Ptr(Space::Dm));
        let p_n = f.new_value(Type::I32);
        f.blocks[0].params = vec![p_inst, p_in, p_out, p_n];
        Self {
            f,
            p_inst,
            p_in,
            p_out,
            p_n,
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends a value-producing instruction to block `b`.
    fn emit(
        &mut self,
        b: sir::Block,
        (op, ty): (sir::Opcode, sir::Type),
        (imm, args): (sir::Imm, Vec<sir::Value>),
    ) -> sir::Value {
        let r = self.f.new_value(ty);
        self.f.block_mut(b).insts.push(sir::Inst {
            result: Some(r),
            ty: Some(ty),
            op,
            flags: sir::Flags::default(),
            imm,
            args,
        });
        r
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends a store instruction to block `b`.
    fn store(&mut self, b: sir::Block, addr: sir::Value, val: sir::Value) {
        self.f.block_mut(b).insts.push(sir::Inst {
            result: None,
            ty: None,
            op: sir::Opcode::Store,
            flags: sir::Flags::default(),
            imm: sir::Imm::None,
            args: vec![addr, val],
        });
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends `ptradd p_inst, off` in block `b`.
    fn waddr(&mut self, b: sir::Block, off: i64) -> sir::Value {
        let c = self.emit(
            b,
            (sir::Opcode::Const, sir::Type::I32),
            (sir::Imm::Int(off), vec![]),
        );
        self.emit(
            b,
            (sir::Opcode::PtrAdd, sir::Type::Ptr(sir::Space::Dm)),
            (sir::Imm::None, vec![self.p_inst, c]),
        )
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends a load of instance word `off` of type `ty` in block `b`.
    fn wload(&mut self, b: sir::Block, off: i64, ty: sir::Type) -> sir::Value {
        let a = self.waddr(b, off);
        self.emit(b, (sir::Opcode::Load, ty), (sir::Imm::None, vec![a]))
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends a store of `val` to instance word `off` in block `b`.
    fn wstore(&mut self, b: sir::Block, off: i64, val: sir::Value) {
        let a = self.waddr(b, off);
        self.store(b, a, val);
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits an `f32` constant with IEEE bits of `x` into block `b`.
    fn fconst(&mut self, b: sir::Block, x: f32) -> sir::Value {
        let bits = sir::Imm::Int(i64::from(x.to_bits()));
        self.emit(b, (sir::Opcode::Const, sir::Type::F32), (bits, vec![]))
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits all loop-invariant constants into entry block `b0`.
    fn emit_consts(&mut self, b0: sir::Block) -> BenchConsts {
        let ci = |this: &mut Self, n| {
            this.emit(
                b0,
                (sir::Opcode::Const, sir::Type::I32),
                (sir::Imm::Int(n), vec![]),
            )
        };
        BenchConsts {
            c0: ci(self, 0),
            c1: ci(self, 1),
            f0: self.fconst(b0, 0.0),
            fdecay: self.emit(
                b0,
                (sir::Opcode::Const, sir::Type::F32),
                (sir::Imm::Int(1065185444), vec![]),
            ),
            fhalf: self.fconst(b0, 0.5),
            fone5: self.fconst(b0, 1.5),
            fmin: self.fconst(b0, 1.0),
            fmax: self.fconst(b0, 40.0),
            fthr: self.fconst(b0, 1.0),
            fp1: self.fconst(b0, 0.01),
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends a binary instruction without immediate operands to block `b`.
    fn bin(
        &mut self,
        b: sir::Block,
        head: (sir::Opcode, sir::Type),
        (lhs, rhs): (sir::Value, sir::Value),
    ) -> sir::Value {
        self.emit(b, head, (sir::Imm::None, vec![lhs, rhs]))
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends a comparison instruction returning `i1` to block `b`.
    fn cmp(
        &mut self,
        b: sir::Block,
        cond: sir::Cond,
        (lhs, rhs): (sir::Value, sir::Value),
    ) -> sir::Value {
        self.emit(
            b,
            (sir::Opcode::Cmp, sir::Type::I1),
            (sir::Imm::Cond(cond), vec![lhs, rhs]),
        )
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends a `Select` instruction of type `ty` to block `b`.
    fn sel(
        &mut self,
        (b, ty): (sir::Block, sir::Type),
        cond: sir::Value,
        (t, e): (sir::Value, sir::Value),
    ) -> sir::Value {
        self.emit(
            b,
            (sir::Opcode::Select, ty),
            (sir::Imm::None, vec![cond, t, e]),
        )
    }

    // TRLC-LINKS: REQ-TC-952
    /// Sets an unconditional branch terminator on block `from` targeting `to`.
    fn br(&mut self, from: sir::Block, to: sir::Block, args: Vec<sir::Value>) {
        self.f.block_mut(from).term = sir::Term::Br(sir::Target { block: to, args });
    }

    // TRLC-LINKS: REQ-TC-952
    /// Sets a conditional branch terminator on block `from` with empty target arguments.
    fn cbr(&mut self, from: sir::Block, cond: sir::Value, (t, e): (sir::Block, sir::Block)) {
        self.f.block_mut(from).term = sir::Term::CondBr(
            cond,
            sir::Target {
                block: t,
                args: vec![],
            },
            sir::Target {
                block: e,
                args: vec![],
            },
        );
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits one band's one-pole filter, shadow stores, and envelope follower.
    fn add_band_filter(
        &mut self,
        (b, band): (sir::Block, i64),
        (x, ax): (sir::Value, sir::Value),
        fdecay: sir::Value,
    ) -> (sir::Value, sir::Value, sir::Value) {
        use sir::{Opcode, Type};
        let a = self.wload(b, band, Type::F32);
        let z_old = self.wload(b, 2 + band, Type::F32);
        let zm = self.bin(b, (Opcode::Mul, Type::F32), (a, z_old));
        let z = self.bin(b, (Opcode::Add, Type::F32), (zm, x));
        self.wstore(b, 20 + band, z);
        self.wstore(b, 2 + band, z);
        let e_old = self.wload(b, 4 + band, Type::F32);
        let ed = self.bin(b, (Opcode::Mul, Type::F32), (fdecay, e_old));
        let e = self.bin(b, (Opcode::Max, Type::F32), (ax, ed));
        self.wstore(b, 22 + band, e);
        self.wstore(b, 4 + band, e);
        (z, z_old, e)
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits one band's hysteresis arm/cross state machine and returns the `cross` word.
    fn add_band_arm(
        &mut self,
        (b, band): (sir::Block, i64),
        (z, e): (sir::Value, sir::Value),
        k: &BenchConsts,
    ) -> sir::Value {
        use sir::{Cond, Imm, Opcode, Type};
        let arm = self.wload(b, 8 + band, Type::I32);
        let arm0 = self.cmp(b, Cond::Eq, (arm, k.c0));
        let arm1 = self.cmp(b, Cond::Ne, (arm, k.c0));
        let he = self.bin(b, (Opcode::Mul, Type::F32), (k.fhalf, e));
        let lt = self.cmp(b, Cond::Lt, (z, he));
        let set = self.bin(b, (Opcode::And, Type::I1), (arm0, lt));
        let gt = self.cmp(b, Cond::Gt, (z, k.f0));
        let cb = self.bin(b, (Opcode::And, Type::I1), (arm1, gt));
        let cross = self.emit(b, (Opcode::Conv, Type::I32), (Imm::None, vec![cb]));
        let a1 = self.sel((b, Type::I32), set, (k.c1, arm));
        let an = self.sel((b, Type::I32), cb, (k.c0, a1));
        self.wstore(b, 8 + band, an);
        cross
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits one band's hot filter, shadow stores, envelope, and hysteresis arm/cross logic.
    fn add_band_hot(
        &mut self,
        (b, band): (sir::Block, i64),
        (x, ax): (sir::Value, sir::Value),
        k: &BenchConsts,
    ) -> BandOut {
        let (z, z_old, e) = self.add_band_filter((b, band), (x, ax), k.fdecay);
        let cross = self.add_band_arm((b, band), (z, e), k);
        BandOut { z, z_old, e, cross }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits one band's guarded crossing block with held words and a product-guarded latch.
    fn add_band_cross(
        &mut self,
        (band, bo): (i64, &BandOut),
        (src, cb, dst): (sir::Block, sir::Block, sir::Block),
        k: &BenchConsts,
    ) {
        use sir::{Cond, Imm, Opcode, Type};
        let ne = self.cmp(src, Cond::Ne, (bo.cross, k.c0));
        self.cbr(src, ne, (cb, dst));
        let dz = self.bin(cb, (Opcode::Sub, Type::F32), (bo.z, bo.z_old));
        let dz2 = self.bin(cb, (Opcode::Mul, Type::F32), (dz, dz));
        let scaled = self.bin(cb, (Opcode::Mul, Type::F32), (dz2, k.fp1));
        let raw = self.bin(cb, (Opcode::Add, Type::F32), (bo.z, scaled));
        self.wstore(cb, 12 + band, raw);
        let oka = self.cmp(cb, Cond::Gt, (raw, k.fmin));
        let okb = self.cmp(cb, Cond::Lt, (raw, k.fmax));
        let ok1 = self.bin(cb, (Opcode::And, Type::I1), (oka, okb));
        let ok = self.emit(cb, (Opcode::Conv, Type::I32), (Imm::None, vec![ok1]));
        self.wstore(cb, 10 + band, ok);
        let s15 = self.bin(cb, (Opcode::Mul, Type::F32), (k.fone5, raw));
        self.wstore(cb, 14 + band, s15);
        let gm = self.bin(cb, (Opcode::Mul, Type::I32), (bo.cross, ok));
        let gne = self.cmp(cb, Cond::Ne, (gm, k.c0));
        let vp_old = self.wload(cb, 16 + band, Type::F32);
        let vp_n = self.sel((cb, Type::F32), gne, (raw, vp_old));
        self.wstore(cb, 16 + band, vp_n);
        self.br(cb, dst, vec![]);
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-953
    /// Emits stage-2 mode-gated OR-product latch, frozen-level output sum `ax + out_n`, and
    /// loop back-edge to `b_hdr`.
    fn add_stage2(
        &mut self,
        (b_m1, b_hdr): (sir::Block, sir::Block),
        (ind, ax, es): (sir::Value, sir::Value, [sir::Value; 2]),
        k: &BenchConsts,
    ) {
        use sir::{Cond, Imm, Opcode, Space, Type};
        let mut acts = [k.c0; 2];
        for band in 0..2i64 {
            let v = self.wload(b_m1, 10 + band, Type::I32);
            let eok = self.cmp(b_m1, Cond::Gt, (es[band as usize], k.fthr));
            let ei = self.emit(b_m1, (Opcode::Conv, Type::I32), (Imm::None, vec![eok]));
            acts[band as usize] = self.bin(b_m1, (Opcode::Mul, Type::I32), (v, ei));
        }
        let any = self.bin(b_m1, (Opcode::Or, Type::I32), (acts[0], acts[1]));
        let any_b = self.cmp(b_m1, Cond::Ne, (any, k.c0));
        let b0_b = self.cmp(b_m1, Cond::Ne, (acts[0], k.c0));
        let vp0 = self.wload(b_m1, 16, Type::F32);
        let vp1 = self.wload(b_m1, 17, Type::F32);
        let pick = self.sel((b_m1, Type::F32), b0_b, (vp0, vp1));
        let out_old = self.wload(b_m1, 18, Type::F32);
        let out_n = self.sel((b_m1, Type::F32), any_b, (pick, out_old));
        self.wstore(b_m1, 18, out_n);
        let out_a = self.bin(
            b_m1,
            (Opcode::PtrAdd, Type::Ptr(Space::Dm)),
            (self.p_out, ind),
        );
        let y = self.bin(b_m1, (Opcode::Add, Type::F32), (ax, out_n));
        self.store(b_m1, out_a, y);
        let ni = self.bin(b_m1, (Opcode::Add, Type::I32), (ind, k.c1));
        self.br(b_m1, b_hdr, vec![ni]);
    }
}

// TRLC-LINKS: REQ-TC-952
/// Builds the `@harness()` entry calling `@run(@inst, @in, @out, 64)`.
fn fast_fire_bench_harness() -> sir::Function {
    use sir::{Flags, FuncAttrs, Function, Imm, Inst, Opcode, Sig, Space, Term, Type};
    let mut h = Function {
        name: "harness".into(),
        sig: Sig {
            params: vec![],
            ret: None,
            variadic: false,
        },
        attrs: FuncAttrs {
            export: true,
            ..Default::default()
        },
        values: Vec::new(),
        blocks: Vec::new(),
    };
    let hb = h.add_block();
    let mut push = |op, ty, imm| {
        let r = h.new_value(ty);
        h.block_mut(hb).insts.push(Inst {
            result: Some(r),
            ty: Some(ty),
            op,
            flags: Flags::default(),
            imm,
            args: vec![],
        });
        r
    };
    let gi = push(
        Opcode::Addr,
        Type::Ptr(Space::Dm),
        Imm::Sym("inst".into(), 0),
    );
    let gx = push(Opcode::Addr, Type::Ptr(Space::Pm), Imm::Sym("in".into(), 0));
    let gy = push(
        Opcode::Addr,
        Type::Ptr(Space::Dm),
        Imm::Sym("out".into(), 0),
    );
    let gn = push(Opcode::Const, Type::I32, Imm::Int(64));
    h.block_mut(hb).insts.push(Inst {
        result: None,
        ty: None,
        op: Opcode::Call,
        flags: Flags::default(),
        imm: Imm::Sym("run".into(), 0),
        args: vec![gi, gx, gy, gn],
    });
    h.block_mut(hb).term = Term::Ret(None);
    h
}

// TRLC-LINKS: REQ-TC-952
/// Builds one mutable non-exported [`sir::Global`] for [`fast_fire_bench_module`].
fn bench_global(
    name: &str,
    (space, words): (sir::Space, u32),
    init: Option<Vec<sir::InitWord>>,
) -> sir::Global {
    sir::Global {
        name: name.into(),
        space,
        words,
        init,
        readonly: false,
        export: false,
        section: None,
        facts: sir::GlobalFacts::default(),
    }
}

// TRLC-LINKS: REQ-TC-952
/// Builds the 64-sample input waveform words for [`fast_fire_bench_module`].
fn bench_input_words() -> Vec<sir::InitWord> {
    let mut xs = vec![1.0f32; 64];
    for (idx, val) in [
        (6, -8.0),
        (10, 8.0),
        (18, -8.0),
        (24, 9.0),
        (35, -8.0),
        (42, 10.0),
        (52, -8.0),
    ] {
        xs[idx] = val;
    }
    xs.into_iter()
        .map(|x| sir::InitWord::Word(x.to_bits()))
        .collect()
}

// TRLC-LINKS: REQ-TC-952
/// Builds the `@inst`, `@in`, and `@out` globals for [`fast_fire_bench_module`].
fn fast_fire_bench_globals() -> Vec<sir::Global> {
    use sir::{InitWord, Space};
    let mut init_words = vec![InitWord::Word(0); 160];
    let seeds = [
        (0, 0.5f32),
        (1, 0.25),
        (12, 4.0),
        (13, 4.0),
        (14, 6.0),
        (15, 6.0),
        (16, 4.0),
        (17, 4.0),
    ];
    for (at, val) in seeds {
        init_words[at] = InitWord::Word(val.to_bits());
    }
    vec![
        bench_global("inst", (Space::Dm, 160), Some(init_words)),
        bench_global("in", (Space::Pm, 64), Some(bench_input_words())),
        bench_global("out", (Space::Dm, 64), None),
    ]
}

// TRLC-LINKS: REQ-TC-952, REQ-TC-953, REQ-TC-954
/// A two-band event-driven DSP module exercising shadow delay lines, per-band guarded
/// blocks with product-guarded latches, a stage-2 mode-gated OR-product latch, and frozen
/// level selects with flip tests, structured as paired SIMD lanes so it binds under the
/// default search settings.
fn fast_fire_bench_module() -> sir::Module {
    use sir::{Block, Cond, Imm, Module, Opcode, Space, Term, Type};
    let mut b = BenchBuilder::new();
    let k = b.emit_consts(Block(0));
    let (b_hdr, b_body, b_exit) = (b.f.add_block(), b.f.add_block(), b.f.add_block());
    let (b_c0, b_m0, b_c1, b_m1) = (
        b.f.add_block(),
        b.f.add_block(),
        b.f.add_block(),
        b.f.add_block(),
    );
    let ind = b.f.new_value(Type::I32);
    b.f.block_mut(b_hdr).params.push(ind);
    b.br(Block(0), b_hdr, vec![k.c0]);
    let go = b.cmp(b_hdr, Cond::Lt, (ind, b.p_n));
    b.cbr(b_hdr, go, (b_body, b_exit));
    b.f.block_mut(b_exit).term = Term::Ret(None);
    let in_a = b.bin(
        b_body,
        (Opcode::PtrAdd, Type::Ptr(Space::Pm)),
        (b.p_in, ind),
    );
    let x = b.emit(b_body, (Opcode::Load, Type::F32), (Imm::None, vec![in_a]));
    let ax = b.emit(b_body, (Opcode::Abs, Type::F32), (Imm::None, vec![x]));
    let b0_out = b.add_band_hot((b_body, 0), (x, ax), &k);
    let b1_out = b.add_band_hot((b_body, 1), (x, ax), &k);
    b.add_band_cross((0, &b0_out), (b_body, b_c0, b_m0), &k);
    b.add_band_cross((1, &b1_out), (b_m0, b_c1, b_m1), &k);
    b.add_stage2((b_m1, b_hdr), (ind, ax, [b0_out.e, b1_out.e]), &k);
    let m = Module {
        globals: fast_fire_bench_globals(),
        funcs: vec![b.f, fast_fire_bench_harness()],
        externs: vec![],
        asm: vec![],
    };
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    m
}

// TRLC-LINKS: REQ-TC-952
/// Runs [`fast_fire_bench_module`] in the SIR interpreter and returns `out[0..64] ++ inst[0..24]`.
fn bench_interp_want(base: &sir::Module) -> Vec<u32> {
    let mut it = sir::Interp::new(base);
    it.call("harness", &[]).unwrap();
    let mut words = it.read_global("out", 64).unwrap();
    words.extend(it.read_global("inst", 24).unwrap());
    words
}

// TRLC-LINKS: REQ-TC-951, REQ-TC-952, REQ-TC-953, REQ-TC-954, REQ-TC-956
/// Binds and compiles [`fast_fire_bench_module`] for `cpu` with `fast_fire` and `fire`.
fn build_fast_fire_bench(cpu: Cpu, fast_fire: bool, fire: bool) -> (sir::Module, String) {
    let mut m = fast_fire_bench_module();
    let how = sir::clock::Guard {
        fire,
        exit: true,
        force: Some(true),
        freeze: Some(true),
        record: Some(false),
        pm: Some(false),
        hoist: Some(false),
        deadline: Some(false),
        fast_fire: Some(fast_fire),
    };
    let bound = sharc_cc::clockk::bind_module(&mut m, cpu, how);
    assert_eq!(bound, 1, "fast-fire bench loop must bind\n{m}");
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    let o = sharc_cc::driver::Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::compile_opts(&m, &o).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    (m, asm)
}

// TRLC-LINKS: REQ-TC-952
/// Collects constant offsets of `PtrAdd(inst_param, Const(off))` addresses in `func`.
fn inst_ptr_offsets(
    func: &sir::Function,
    inst_param: sir::Value,
) -> std::collections::BTreeMap<sir::Value, i64> {
    let mut consts = std::collections::BTreeMap::new();
    let mut ptrs = std::collections::BTreeMap::new();
    for inst in func.blocks.iter().flat_map(|b| &b.insts) {
        if let (sir::Opcode::Const, Some(r), sir::Imm::Int(n)) = (inst.op, inst.result, &inst.imm) {
            consts.insert(r, *n);
        }
    }
    let ptradds = func
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|i| i.op == sir::Opcode::PtrAdd && i.args[0] == inst_param);
    for inst in ptradds {
        let pair = inst.result.zip(consts.get(&inst.args[1]).copied());
        ptrs.extend(pair);
    }
    ptrs
}

// TRLC-LINKS: REQ-TC-952
/// Asserts that shadow words `20..=23` are never stored inside `_ckrun_1_exact`.
fn assert_no_shadow_stores(m: &sir::Module) {
    let exact_sir = m.func("_ckrun_1_exact").expect("exact iteration function");
    let ptrs = inst_ptr_offsets(exact_sir, exact_sir.params()[0]);
    let stores = exact_sir
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|i| i.op == sir::Opcode::Store);
    for inst in stores {
        if let Some(&off) = ptrs.get(&inst.args[0]) {
            assert!(
                ![20, 21, 22, 23].contains(&off),
                "shadow word {off} should not be stored in fast-fire exact\n{exact_sir}"
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-951, REQ-TC-952, REQ-TC-953, REQ-TC-954, REQ-TC-956
/// Runs compiled bench assembly `asm` on `cpu`, asserts bit-exact output against `want`,
/// and returns simulated step count.
fn run_bench_sim((cpu, tag): (Cpu, &str), asm: &str, want: &[u32]) -> u64 {
    let linked = simrun::build_for(asm, "harness", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
    let (_, _, steps, s) = simrun::run(&linked, &[], 0).unwrap_or_else(|e| panic!("{tag}: {e}"));
    let out_addr = linked.sym("out");
    let inst_addr = linked.sym("inst");
    let mut got: Vec<u32> = (0..64)
        .map(|k| s.read_dm32(out_addr + k).unwrap())
        .collect();
    got.extend((0..24).map(|k| s.read_dm32(inst_addr + k).unwrap()));
    assert_eq!(got, want, "{tag} on {cpu:?} diverged from interpreter");
    steps
}

// TRLC-LINKS: REQ-TC-951, REQ-TC-952, REQ-TC-953, REQ-TC-954, REQ-TC-956
/// Exercises the full fast-fire pipeline (shadow elimination, staged guarded component
/// groups, mode-product short-circuiting, sentinel-gated flip-test refill, lean shim) on
/// a two-band event-driven program with frozen levels on both CPUs: binds under default
/// settings, matches the SIR interpreter bit-for-bit, and cuts both `_cold` size and
/// executed steps (fails when disabled).
#[test]
fn fast_fire_cuts_shadow_guarded_and_frozen_fire_cost() {
    CPUS.into_iter()
        .for_each(fast_fire_cuts_shadow_guarded_and_frozen_fire_cost_on);
}

// TRLC-LINKS: REQ-TC-951, REQ-TC-952, REQ-TC-953, REQ-TC-954, REQ-TC-956
/// [`fast_fire_cuts_shadow_guarded_and_frozen_fire_cost`] on `cpu`.
fn fast_fire_cuts_shadow_guarded_and_frozen_fire_cost_on(cpu: Cpu) {
    let want = bench_interp_want(&fast_fire_bench_module());
    let (_, asm_off) = build_fast_fire_bench(cpu, false, false);
    let (_, asm_off_fired) = build_fast_fire_bench(cpu, false, true);
    let (m_on, asm_on) = build_fast_fire_bench(cpu, true, false);
    let (_, asm_on_fired) = build_fast_fire_bench(cpu, true, true);
    assert_no_shadow_stores(&m_on);
    let shim_off = func_insts(&asm_off, "_ckrun_1_cold").len();
    let shim_on = func_insts(&asm_on, "_ckrun_1_cold").len();
    assert!(
        shim_on < shim_off,
        "shim must shrink: on={shim_on}, off={shim_off}"
    );
    let steps_off = run_bench_sim((cpu, "off"), &asm_off, &want);
    let steps_on = run_bench_sim((cpu, "fast"), &asm_on, &want);
    let steps_off_fired = run_bench_sim((cpu, "off-fired"), &asm_off_fired, &want);
    let steps_on_fired = run_bench_sim((cpu, "fast-fired"), &asm_on_fired, &want);
    eprintln!(
        "fast_fire_bench {cpu:?}: shim {shim_off} -> {shim_on}, steps normal {steps_off} -> {steps_on}, fired {steps_off_fired} -> {steps_on_fired}"
    );
    assert!(
        steps_on < steps_off,
        "fast-fire must cut steps: on={steps_on}, off={steps_off}"
    );
    assert!(
        steps_on_fired < steps_off_fired,
        "fast-fire must cut forced-fire steps: on={steps_on_fired}, off={steps_off_fired}"
    );
}
