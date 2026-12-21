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
use clockk_bands::{open_module, pm_module, resident_want_of, writer_module};
use clockk_bands::{resident_got, resident_module, resident_want, watched_module, RESERVE};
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
            fast_fire: Some(false),
            slice: Some(false),
            lazy: Some(false),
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
            ..sir::clock::Guard::plain()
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
            ..sir::clock::Guard::plain()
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
            ..sir::clock::Guard::plain()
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

// TRLC-LINKS: REQ-TC-1040, REQ-TC-1041
/// [`a_test_reads_the_word_as_the_iteration_found_it`] with the crossing's compare of the
/// state before pruned (`SIR_CLOCK_PRUNE=1`) and constants pinned (`SIR_CLOCK_PIN=1`):
/// every build still gives the interpreter's words, on both processors.
#[test]
fn pruned_and_pinned_crossings_match_the_interpreter() {
    let on = |f: &dyn Fn()| {
        sir::clock::settings::with("SIR_CLOCK_PRUNE", "1", || {
            sir::clock::settings::with("SIR_CLOCK_PIN", "1", f)
        })
    };
    CPUS.into_iter()
        .for_each(|cpu| on(&|| a_test_reads_the_word_as_the_iteration_found_it_on(cpu)));
}

// TRLC-LINKS: REQ-TC-1131
/// [`pruned_and_pinned_crossings_match_the_interpreter`] with the unpinned description
/// searched too (`SIR_CLOCK_UNPIN=1`): every build still gives the interpreter's words,
/// on both processors.
#[test]
fn unpinned_crossings_match_the_interpreter() {
    let on = |f: &dyn Fn()| {
        sir::clock::settings::with("SIR_CLOCK_PRUNE", "1", || {
            sir::clock::settings::with("SIR_CLOCK_PIN", "1", || {
                sir::clock::settings::with("SIR_CLOCK_UNPIN", "1", f)
            })
        })
    };
    CPUS.into_iter()
        .for_each(|cpu| on(&|| a_test_reads_the_word_as_the_iteration_found_it_on(cpu)));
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
        slice: Some(false),
        lazy: Some(false),
    }
}

// TRLC-LINKS: REQ-TC-951, REQ-TC-952, REQ-TC-954, REQ-TC-956
/// Verifies that `None` follows the setting (`SIR_CLOCK_FAST_FIRE`, on by default), lean
/// shim shrinkage, and exit-guard non-resident bit-exactness on `cpu`.
fn check_fast_fire_exit_and_shim(cpu: Cpu) {
    let asm_off = asm_with_guard(
        module("pm"),
        ff_guard((true, true), (false, false), Some(false)),
        cpu,
    );
    let asm_on = asm_with_guard(
        module("pm"),
        ff_guard((true, true), (false, false), Some(true)),
        cpu,
    );
    if cpu == Cpu::Adsp2146x {
        let asm_default = asm_with_guard(
            module("pm"),
            ff_guard((true, true), (false, false), None),
            cpu,
        );
        let setting = sir::clock::settings::on("SIR_CLOCK_FAST_FIRE");
        let want = if setting { &asm_on } else { &asm_off };
        assert_eq!(&asm_default, want, "None is the setting's value");
    }
    let shim_off = func_insts(&asm_off, "_ckf_1_cold");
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
    // The instance's words are read through an `init` function, as the reserve fact says
    // (a kernel that keeps words gives them back there, docs/design/clocking.md 4.31).
    h.block_mut(hb).insts.push(Inst {
        result: None,
        ty: None,
        op: Opcode::Call,
        flags: Flags::default(),
        imm: Imm::Sym("sync".into(), 0),
        args: vec![gi],
    });
    h.block_mut(hb).term = Term::Ret(None);
    h
}

// TRLC-LINKS: REQ-TC-1032
/// `sync(inst)`: an `init` function with the reserve fact of [`bench_run_attrs`] that does
/// nothing as written.
fn sync_func(words: usize, reserve: &str) -> sir::Function {
    let text = format!(
        "func @sync(ptr.dm noalias {words}) export init {reserve} {{\nbb0(%0: ptr.dm):\n  ret\n}}\n"
    );
    let m = sir::parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    m.funcs.into_iter().next().expect("sync")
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
        funcs: vec![
            b.f,
            fast_fire_bench_harness(),
            sync_func(160, "reserve %0 32 128"),
        ],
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
        slice: Some(false),
        lazy: Some(false),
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

// TRLC-LINKS: REQ-TC-937, REQ-TC-942
/// Formats a slice of `u32` words as a comma-separated SIR global initializer.
fn fmt_sim_words(ws: &[u32]) -> String {
    ws.iter()
        .map(|w| w.to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-942
/// Initial 160-word instance image for [`lazy_sim_module`].
fn lazy_sim_inst() -> Vec<u32> {
    let mut inst = vec![0u32; 160];
    let seeds: [(usize, u32); 18] = [
        (0, 0.5f32.to_bits()),
        (1, 0.25f32.to_bits()),
        (2, (-0.5f32).to_bits()),
        (3, (-1.0f32).to_bits()),
        (4, (-1.0f32).to_bits()),
        (5, (-1.0f32).to_bits()),
        (9, 1),
        (10, 1),
        (11, 1),
        (15, 5.5f32.to_bits()),
        (16, 9.5f32.to_bits()),
        (17, 7.5f32.to_bits()),
        (18, 0.5f32.to_bits()),
        (19, 0.75f32.to_bits()),
        (20, 0.25f32.to_bits()),
        (21, 2.0f32.to_bits()),
        (22, 3.0f32.to_bits()),
        (23, 4.0f32.to_bits()),
    ];
    for (at, v) in seeds {
        inst[at] = v;
    }
    inst
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-942
/// Filter, peak-envelope, and mode-update SIR lines for band `b` of [`lazy_sim_module`].
fn lazy_band_head(b: usize) -> String {
    let v = |k: usize| 100 + 40 * b + k;
    let p = |w: usize| 11 + 2 * (3 * w + b);
    let (v0, v1, v2, v3, v4, v5, v6) = (v(0), v(1), v(2), v(3), v(4), v(5), v(6));
    let (v7, v8, v9, v10, v11, v12) = (v(7), v(8), v(9), v(10), v(11), v(12));
    let (v13, v14, v15, v16) = (v(13), v(14), v(15), v(16));
    let (p0, p1, p2, p3) = (p(0), p(1), p(2), p(3));
    format!(
        "  %{v0}: f32 = load %{p0}\n  %{v1}: f32 = load %{p1}\n  %{v2}: f32 = mul %{v0}, %{v1}\n\
         \x20 %{v3}: f32 = add %{v2}, %73\n  store %{p1}, %{v3}\n\
         \x20 %{v4}: f32 = load %{p2}\n  %{v5}: f32 = mul %6, %{v4}\n  %{v6}: f32 = max %74, %{v5}\n\
         \x20 store %{p2}, %{v6}\n  %{v7}: i32 = load %{p3}\n  %{v8}: i1 = cmp.eq %{v7}, %4\n\
         \x20 %{v9}: i1 = cmp.ne %{v7}, %4\n  %{v10}: f32 = mul %7, %{v6}\n\
         \x20 %{v11}: i1 = cmp.lt %{v3}, %{v10}\n  %{v12}: i1 = and %{v8}, %{v11}\n\
         \x20 %{v13}: i1 = cmp.gt %{v3}, %8\n  %{v14}: i1 = and %{v9}, %{v13}\n\
         \x20 %{v15}: i32 = select %{v12}, %5, %{v7}\n  %{v16}: i32 = select %{v14}, %4, %{v15}\n\
         \x20 store %{p3}, %{v16}\n"
    )
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-942
/// Counter, frozen-latch, and output-accumulation SIR lines for band `b` of [`lazy_sim_module`].
fn lazy_band_tail(b: usize) -> String {
    let v = |k: usize| 100 + 40 * b + k;
    let p = |w: usize| 11 + 2 * (3 * w + b);
    let sum_in = if b == 0 {
        "%74".to_string()
    } else {
        format!("%{}", 100 + 40 * (b - 1) + 33)
    };
    let (v6, v9, v14, v17, v18, v19) = (v(6), v(9), v(14), v(17), v(18), v(19));
    let (v20, v21, v22, v23, v24, v25) = (v(20), v(21), v(22), v(23), v(24), v(25));
    let (v26, v27, v28, v29, v33, v34) = (v(26), v(27), v(28), v(29), v(33), v(34));
    let (p4, p5, p6, p7) = (p(4), p(5), p(6), p(7));
    let out_store = if b == 2 {
        format!("  %{v34}: ptr.dm = ptradd %3, %70\n  store %{v34}, %{v33}\n")
    } else {
        String::new()
    };
    format!(
        "  %{v17}: i32 = load %{p4}\n  %{v18}: i32 = add %{v17}, %5\n  %{v19}: i32 = conv %{v14}\n\
         \x20 %{v20}: i32 = sub %5, %{v19}\n  %{v21}: i32 = mul %{v20}, %{v18}\n\
         \x20 store %{p4}, %{v21}\n  %{v22}: f32 = load %{p5}\n  %{v23}: f32 = load %{p7}\n\
         \x20 %{v24}: f32 = select %{v14}, %{v6}, %{v23}\n  store %{p7}, %{v24}\n\
         \x20 %{v25}: f32 = conv %{v21}\n  %{v26}: i1 = cmp.lt %{v25}, %{v22}\n\
         \x20 %{v27}: i1 = and %{v9}, %{v26}\n  %{v28}: f32 = load %{p6}\n\
         \x20 %{v29}: f32 = select %{v27}, %{v24}, %{v28}\n  store %{p6}, %{v29}\n\
         \x20 %{v33}: f32 = add {sum_in}, %{v29}\n{out_store}"
    )
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-942
/// Formats the preheader instance-word pointer setup and three-band loop body of
/// [`lazy_sim_module`].
fn lazy_sim_body() -> (String, String) {
    let mut ptrs = String::new();
    for w in 0..24usize {
        let (kc, kp) = (10 + 2 * w, 11 + 2 * w);
        ptrs.push_str(&format!(
            "  %{kc}: i32 = const {w}\n  %{kp}: ptr.dm = ptradd %0, %{kc}\n"
        ));
    }
    let body: String = (0..3usize)
        .map(|b| format!("{}{}", lazy_band_head(b), lazy_band_tail(b)))
        .collect();
    (ptrs, body)
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-939, REQ-TC-940, REQ-TC-942
/// Three-band event-driven SIR module (interleaved stride 3: bands 0 and 1 form a SIMD
/// pair, band 2 is a scalar unit) with stepping `i32` counters (`w12..w14`), held
/// thresholds (`w15..w17`), frozen latches (`w18..w20`), held sources (`w21..w23`),
/// filter/envelope/arm state (`w0..w11`), and an optional reserve (`reserve %0 32 96`) so
/// non-resident and resident/record builds exercise exact-match budget end (`D == n`),
/// `D == 0` forced fires, mid-call and last-sample forced fires (`D > 0`), normal guard
/// fires before budget expiry (`1 -> 0` and `0 -> 1` mode transitions), consecutive calls,
/// and both paired and scalar lazy commits.
fn lazy_sim_module(with_reserve: bool) -> sir::Module {
    let inst = lazy_sim_inst();
    let q = (-0.2f32).to_bits();
    let (in1a, in1b) = (vec![q; 5], vec![q; 6]);
    let mut in2 = vec![q; 18];
    in2[3] = 4.0f32.to_bits();
    in2[7] = 4.0f32.to_bits();
    let reserve = if with_reserve {
        " reserve %0 32 96"
    } else {
        ""
    };
    let (ptrs, body) = lazy_sim_body();
    let text = format!(
        "global @inst: dm 160 = [{inst_s}]\n\
         global @in1a: pm 5 = [{in1a_s}]\nglobal @in1b: pm 6 = [{in1b_s}]\n\
         global @in2: pm 18 = [{in2_s}]\nglobal @out1a: dm 5\nglobal @out1b: dm 6\nglobal @out2: dm 18\n\
         func @step(ptr.dm noalias 160, i32, ptr.pm noalias 32, ptr.dm noalias 32) range %0 9 3 0 1{reserve} {{\n\
         bb0(%0: ptr.dm, %1: i32, %2: ptr.pm, %3: ptr.dm):\n\
         \x20 %4: i32 = const 0\n  %5: i32 = const 1\n  %6: f32 = const 1065185444\n\
         \x20 %7: f32 = const 1056964608\n  %8: f32 = const 0\n{ptrs}  br bb1(%4)\n\
         bb1(%70: i32):\n  %71: i1 = cmp.lt %70, %1\n  cbr %71, bb2(), bb3()\n\
         bb2():\n  %72: ptr.pm = ptradd %2, %70\n  %73: f32 = load %72\n  %74: f32 = abs %73\n\
         {body}  %75: i32 = add %70, %5\n  br bb1(%75)\nbb3():\n  ret\n}}\n\
         func @harness() export {{\nbb0():\n  %0: ptr.dm = addr @inst\n\
         \x20 %1: ptr.pm = addr @in1a\n  %2: ptr.dm = addr @out1a\n  %3: i32 = const 5\n\
         \x20 call @step(%0, %3, %1, %2)\n  %4: ptr.pm = addr @in1b\n  %5: ptr.dm = addr @out1b\n\
         \x20 %6: i32 = const 6\n  call @step(%0, %6, %4, %5)\n  %7: ptr.pm = addr @in2\n\
         \x20 %8: ptr.dm = addr @out2\n  %9: i32 = const 18\n  call @step(%0, %9, %7, %8)\n\
         \x20 call @sync(%0)\n  ret\n}}\n\
         func @sync(ptr.dm noalias 160) export init{reserve} {{\nbb0(%0: ptr.dm):\n  ret\n}}\n",
        inst_s = fmt_sim_words(&inst),
        in1a_s = fmt_sim_words(&in1a),
        in1b_s = fmt_sim_words(&in1b),
        in2_s = fmt_sim_words(&in2),
    );
    let m = sir::parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    m
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-942
/// Runs [`lazy_sim_module`] in the SIR interpreter and returns
/// `out1a ++ out1b ++ out2 ++ inst[0..24]`.
fn lazy_interp_want(m: &sir::Module) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    it.call("harness", &[]).unwrap();
    let mut w = it.read_global("out1a", 5).unwrap();
    w.extend(it.read_global("out1b", 6).unwrap());
    w.extend(it.read_global("out2", 18).unwrap());
    w.extend(it.read_global("inst", 24).unwrap());
    w
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-942
/// Runs compiled assembly for [`lazy_sim_module`] in the SHARC simulator on `cpu` and
/// asserts bit-identical outputs and instance words against `want`.
fn run_lazy_sim((cpu, tag): (Cpu, &str), asm: &str, want: &[u32]) {
    let linked = simrun::build_for(asm, "harness", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
    let (_, _, _, s) = simrun::run(&linked, &[], 0).unwrap_or_else(|e| panic!("{tag}: {e}"));
    let (o1a, o1b, o2, inst) = (
        linked.sym("out1a"),
        linked.sym("out1b"),
        linked.sym("out2"),
        linked.sym("inst"),
    );
    let mut got: Vec<u32> = (0..5).map(|k| s.read_dm32(o1a + k).unwrap()).collect();
    got.extend((0..6).map(|k| s.read_dm32(o1b + k).unwrap()));
    got.extend((0..18).map(|k| s.read_dm32(o2 + k).unwrap()));
    got.extend((0..24).map(|k| s.read_dm32(inst + k).unwrap()));
    assert_eq!(got, want, "{tag} on {cpu:?} diverged from interpreter");
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-938, REQ-TC-939, REQ-TC-940, REQ-TC-941, REQ-TC-942
/// End-to-end SHARC simulator test for lazy counters, lazy latches and forced fires on both
/// CPUs: checks that `None` is the setting's value, verifies the `.ksd` drops counters, deadline
/// ops and latch stores while declaring `budget TAB.`, and confirms bit-exact output and
/// final state across exit, call, fast-fire, and resident-record builds (with consecutive
/// calls, `D > 0` and `D == 0` forced fires, and normal guard fires before budget expiry).
#[test]
fn lazy_counters_and_forced_fires_match_the_interpreter() {
    CPUS.into_iter().for_each(lazy_counters_and_forced_fires_on);
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-942
/// [`lazy_counters_and_forced_fires_match_the_interpreter`] on `cpu`.
fn lazy_counters_and_forced_fires_on(cpu: Cpu) {
    let base = lazy_sim_module(false);
    let want = lazy_interp_want(&base);
    let guard = |(exit, record, fast_fire): (bool, bool, bool), lazy| sir::clock::Guard {
        fire: false,
        exit,
        force: Some(true),
        freeze: Some(true),
        record: Some(record),
        pm: Some(false),
        hoist: Some(true),
        deadline: Some(true),
        fast_fire: Some(fast_fire),
        slice: None,
        lazy,
    };
    // `None` follows the setting (`SIR_CLOCK_LAZY`, on by default): the same descriptions
    // and code as the setting's value given.
    let default = Some(sir::clock::settings::on("SIR_CLOCK_LAZY"));
    assert_eq!(
        sharc_cc::clockk::descriptions(&base, guard((true, false, false), None)),
        sharc_cc::clockk::descriptions(&base, guard((true, false, false), default)),
        "{cpu:?}: exit ksd with lazy=None must match the setting"
    );
    let mut off_guard = guard((false, true, false), None);
    off_guard.force = Some(false);
    off_guard.freeze = Some(false);
    let asm_none = asm_with_guard(resident_module(), off_guard, cpu);
    off_guard.lazy = default;
    let asm_off = asm_with_guard(resident_module(), off_guard, cpu);
    assert_eq!(
        asm_none, asm_off,
        "{cpu:?}: lazy=None must match the setting"
    );

    let descs = sharc_cc::clockk::descriptions(&base, guard((true, false, false), Some(true)));
    assert_eq!(descs.len(), 1);
    let ksd = &descs[0];
    assert!(ksd.contains(" budget TAB."), "expected budget:\n{ksd}");
    assert!(
        !ksd.contains("dl = isub "),
        "deadline op must leave hot body:\n{ksd}"
    );
    for off in [12, 13, 14, 18, 19, 20] {
        assert!(
            !ksd.contains(&format!("INST@{off}")),
            "lazy word INST@{off} must leave hot body:\n{ksd}"
        );
    }

    let configs = [
        ("lazy-exit", false, true, false, false),
        ("lazy-exit-fast", false, true, false, true),
        ("lazy-call", false, false, false, false),
        ("lazy-call-fast", false, false, false, true),
        ("lazy-exit-resident", true, true, true, false),
        ("lazy-exit-resident-fast", true, true, true, true),
    ];
    for (tag, res, exit, rec, ff) in configs {
        let m = lazy_sim_module(res);
        let asm = asm_with_guard(m, guard((exit, rec, ff), Some(true)), cpu);
        run_lazy_sim((cpu, tag), &asm, &want);
    }
}

// ---------------------------------------------------------------------------
// Skew-pair kernels (SIR_CLOCK_SKEW=1, REQ-TC-832, REQ-TC-835)
// ---------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// Initial instance words for [`skew_sim_module`]: filter/envelope state (`w0..w5`, `w10..w11`),
/// hysteresis modes/latches (`w6..w9`, `w12..w13`), and filter coefficients (`w16..w22`).
fn skew_sim_inst() -> Vec<u32> {
    let mut inst = vec![0u32; 160];
    inst[8] = 0.25f32.to_bits(); // latch A
    inst[9] = (-0.15f32).to_bits(); // latch B
    inst[13] = 0.10f32.to_bits(); // latch E2
    inst[16] = 0.35f32.to_bits(); // HP a0
    inst[17] = 0.20f32.to_bits(); // HP tail b0
    inst[18] = 0.15f32.to_bits(); // HP tail c0
    inst[19] = 0.55f32.to_bits(); // E1 a1
    inst[20] = 0.40f32.to_bits(); // Band A
    inst[21] = 0.60f32.to_bits(); // Band B
    inst[22] = 0.45f32.to_bits(); // E2 a2
    inst
}

/// Minimal SSA text emitter for [`skew_sim_module`].
struct SkewEmit {
    out: String,
    next: u32,
}

impl SkewEmit {
    // TRLC-LINKS: REQ-TC-832, REQ-TC-835
    fn new(next: u32) -> Self {
        Self {
            out: String::new(),
            next,
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835
    fn def(&mut self, ty: &str, rhs: String) -> u32 {
        let v = self.next;
        self.next += 1;
        self.out.push_str(&format!("  %{v}: {ty} = {rhs}\n"));
        v
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835
    fn store(&mut self, p: u32, v: u32) {
        self.out.push_str(&format!("  store %{p}, %{v}\n"));
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835
    fn pole(&mut self, p_coef: u32, p_state: u32, input: u32) -> u32 {
        let a = self.def("f32", format!("load %{p_coef}"));
        let w = self.def("f32", format!("load %{p_state}"));
        let m = self.def("f32", format!("mul %{a}, %{w}"));
        let z = self.def("f32", format!("add %{m}, %{input}"));
        self.store(p_state, z);
        z
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835
    fn env(&mut self, p_env: u32, fdecay: u32, z: u32) -> u32 {
        let e0 = self.def("f32", format!("load %{p_env}"));
        let ed = self.def("f32", format!("mul %{fdecay}, %{e0}"));
        let az = self.def("f32", format!("abs %{z}"));
        let e = self.def("f32", format!("max %{az}, %{ed}"));
        self.store(p_env, e);
        e
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835
    fn hp_stage(&mut self, ptr: &[u32; 24], x: u32) -> u32 {
        let a0 = self.def("f32", format!("load %{}", ptr[16]));
        let w0 = self.def("f32", format!("load %{}", ptr[0]));
        let m0 = self.def("f32", format!("mul %{a0}, %{w0}"));
        let z0 = self.def("f32", format!("add %{m0}, %{x}"));
        self.store(ptr[0], z0);
        let b0 = self.def("f32", format!("load %{}", ptr[17]));
        let c0w = self.def("f32", format!("load %{}", ptr[18]));
        let t1 = self.def("f32", format!("mul %{b0}, %{z0}"));
        let t2 = self.def("f32", format!("mul %{c0w}, %{w0}"));
        let t3 = self.def("f32", format!("add %{t1}, %{t2}"));
        self.def("f32", format!("sub %{x}, %{t3}"))
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835
    fn hyst(
        &mut self,
        (p_mode, p_latch): (u32, u32),
        (z, e): (u32, u32),
        (c0, c1, f0, fhalf): (u32, u32, u32, u32),
    ) -> u32 {
        let md = self.def("i32", format!("load %{p_mode}"));
        let on = self.def("i1", format!("cmp.ne %{md}, %{c0}"));
        let off = self.def("i1", format!("cmp.eq %{md}, %{c0}"));
        let he = self.def("f32", format!("mul %{fhalf}, %{e}"));
        let lo = self.def("i1", format!("cmp.lt %{z}, %{he}"));
        let hi = self.def("i1", format!("cmp.gt %{z}, %{f0}"));
        let set = self.def("i1", format!("and %{off}, %{lo}"));
        let clr = self.def("i1", format!("and %{on}, %{hi}"));
        let m1 = self.def("i32", format!("select %{set}, %{c1}, %{md}"));
        let m2 = self.def("i32", format!("select %{clr}, %{c0}, %{m1}"));
        self.store(p_mode, m2);
        let l0 = self.def("f32", format!("load %{p_latch}"));
        let l1 = self.def("f32", format!("select %{set}, %{z}, %{l0}"));
        let l2 = self.def("f32", format!("select %{clr}, %{e}, %{l1}"));
        self.store(p_latch, l2);
        l2
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// Short and long input sample buffers (with firing spikes) for [`skew_sim_module`].
fn skew_sim_inputs() -> (Vec<u32>, Vec<u32>) {
    let q = 0.1f32.to_bits();
    let mut in_short = vec![q; 5];
    in_short[2] = (-3.5f32).to_bits();
    let mut in_long = vec![q; 24];
    in_long[0] = (-4.0f32).to_bits();
    in_long[7] = 5.0f32.to_bits();
    in_long[12] = (-4.5f32).to_bits();
    in_long[21] = 5.5f32.to_bits();
    in_long[23] = (-3.0f32).to_bits();
    (in_short, in_long)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// Builds `@step`'s prelude and loop body for [`skew_sim_module`], returning `(pre, body, c0, ind)`.
fn skew_sim_step_body() -> (String, String, u32, u32) {
    let mut pre = SkewEmit::new(4);
    let c0 = pre.def("i32", "const 0".into());
    let c1 = pre.def("i32", "const 1".into());
    let f0 = pre.def("f32", "const 0".into());
    let fhalf = pre.def("f32", format!("const {}", 0.5f32.to_bits()));
    let fdecay = pre.def("f32", format!("const {}", 0.99f32.to_bits()));
    let mut ptr = [0u32; 24];
    for (w, slot) in ptr.iter_mut().enumerate() {
        let k = pre.def("i32", format!("const {w}"));
        *slot = pre.def("ptr.dm", format!("ptradd %0, %{k}"));
    }
    let ind = pre.next;
    let mut b = SkewEmit::new(ind + 2);
    let px = b.def("ptr.pm", format!("ptradd %2, %{ind}"));
    let x = b.def("f32", format!("load %{px}"));
    let hp = b.hp_stage(&ptr, x);
    let z1 = b.pole(ptr[19], ptr[10], hp);
    let za = b.pole(ptr[20], ptr[2], hp);
    let zb = b.pole(ptr[21], ptr[3], hp);
    let ea = b.env(ptr[4], fdecay, za);
    let eb = b.env(ptr[5], fdecay, zb);
    let z2 = b.pole(ptr[22], ptr[14], z1);
    let e2 = b.env(ptr[11], fdecay, z2);
    let la = b.hyst((ptr[6], ptr[8]), (za, ea), (c0, c1, f0, fhalf));
    let lb = b.hyst((ptr[7], ptr[9]), (zb, eb), (c0, c1, f0, fhalf));
    let le = b.hyst((ptr[12], ptr[13]), (z2, e2), (c0, c1, f0, fhalf));
    let s1 = b.def("f32", format!("add %{la}, %{lb}"));
    let s2 = b.def("f32", format!("add %{s1}, %{le}"));
    let po = b.def("ptr.dm", format!("ptradd %3, %{ind}"));
    b.store(po, s2);
    let ni = b.def("i32", format!("add %{ind}, %{c1}"));
    b.out.push_str(&format!("  br bb1(%{ni})\n"));
    (pre.out, b.out, c0, ind)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// `@harness` SIR invoking `@step` across block sizes 0, 1, 2, 3, 4, 5, 24 and post-24 call of 4.
fn skew_sim_harness() -> &'static str {
    "func @harness() export {\n\
     bb0():\n\
       %0: ptr.dm = addr @inst\n\
       %1: ptr.pm = addr @in_s\n\
       %2: ptr.pm = addr @in_l\n\
       %3: ptr.dm = addr @out0\n  %4: i32 = const 0\n  call @step(%0, %4, %1, %3)\n\
       %5: ptr.dm = addr @out1\n  %6: i32 = const 1\n  call @step(%0, %6, %1, %5)\n\
       %7: ptr.dm = addr @out2\n  %8: i32 = const 2\n  call @step(%0, %8, %1, %7)\n\
       %9: ptr.dm = addr @out3\n  %10: i32 = const 3\n call @step(%0, %10, %1, %9)\n\
       %11: ptr.dm = addr @out4\n %12: i32 = const 4\n call @step(%0, %12, %1, %11)\n\
       %13: ptr.dm = addr @out5\n %14: i32 = const 5\n call @step(%0, %14, %1, %13)\n\
       %15: ptr.dm = addr @out24\n %16: i32 = const 24\n call @step(%0, %16, %2, %15)\n\
       %17: ptr.dm = addr @outp\n %18: i32 = const 4\n call @step(%0, %18, %1, %17)\n\
       ret\n\
     }\n"
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// Self-contained tracker-like skew module: HP core (`w0`) -> HP tail shared unit (`hp_out`)
/// -> skew partner E1 (`w10`) -> E2 (`w14`), paired bands A/B (`w2..w9`), hysteresis mode/latch
/// (`w6..w9`, `w12..w13`), and a harness invoking `@step` across block sizes 0, 1, 2, 3, 4,
/// 5, 24 and a post-24 call of 4 with quiet and firing samples (exercising fallback, `A(0)`,
/// kernel `N - tail`, guard fires running `E(k) + A(k + 1)`, conditional dirty-word retention
/// after quiet tail + invalidation after firing tail `in_long[23]`, and tail iterations).
fn skew_sim_module() -> sir::Module {
    let inst = skew_sim_inst();
    let (in_short, in_long) = skew_sim_inputs();
    let (pre, body, c0, ind) = skew_sim_step_body();
    let cond = ind + 1;
    let text = format!(
        "global @inst: dm 160 = [{inst_s}]\n\
         global @in_s: pm 5 = [{in_s}]\n\
         global @in_l: pm 24 = [{in_l}]\n\
         global @out0: dm 1\nglobal @out1: dm 1\nglobal @out2: dm 2\n\
         global @out3: dm 3\nglobal @out4: dm 4\nglobal @out5: dm 5\nglobal @out24: dm 24\n\
         global @outp: dm 4\n\
         func @step(ptr.dm noalias 160, i32, ptr.pm, ptr.dm) export \
         range %0 6 2 0 1 range %0 12 1 0 1 reserve %0 32 120 {{\n\
         bb0(%0: ptr.dm, %1: i32, %2: ptr.pm, %3: ptr.dm):\n\
         {pre}  br bb1(%{c0})\n\
         bb1(%{ind}: i32):\n\
         \x20 %{cond}: i1 = cmp.lt %{ind}, %1\n\
         \x20 cbr %{cond}, bb2(), bb3()\n\
         bb2():\n\
         {body}\
         bb3():\n  ret\n}}\n{harness}",
        inst_s = fmt_sim_words(&inst),
        in_s = fmt_sim_words(&in_short),
        in_l = fmt_sim_words(&in_long),
        harness = skew_sim_harness(),
    );
    let m = sir::parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    m
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// Runs [`skew_sim_module`] in the SIR interpreter and returns all outputs plus `inst[0..16]`.
fn skew_interp_want(m: &sir::Module) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    it.call("harness", &[]).unwrap();
    let mut w = Vec::new();
    for (name, len) in [
        ("out1", 1),
        ("out2", 2),
        ("out3", 3),
        ("out4", 4),
        ("out5", 5),
        ("out24", 24),
        ("outp", 4),
        ("inst", 16),
    ] {
        w.extend(it.read_global(name, len).unwrap());
    }
    w
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// Runs compiled assembly for [`skew_sim_module`] in the SHARC simulator on `cpu` and asserts
/// bit-identical outputs and instance words against `want`.
fn run_skew_sim((cpu, tag): (Cpu, &str), asm: &str, want: &[u32]) {
    let linked = simrun::build_for(asm, "harness", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
    let (_, _, _, s) = simrun::run(&linked, &[], 0).unwrap_or_else(|e| panic!("{tag}: {e}"));
    let mut got = Vec::new();
    for (name, len) in [
        ("out1", 1u32),
        ("out2", 2),
        ("out3", 3),
        ("out4", 4),
        ("out5", 5),
        ("out24", 24),
        ("outp", 4),
        ("inst", 16),
    ] {
        let base = linked.sym(name);
        got.extend((0..len).map(|k| s.read_dm32(base + k).unwrap()));
    }
    assert_eq!(got, want, "{tag} on {cpu:?} diverged from interpreter");
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// End-to-end SHARC simulator test for skewed kernels (`SIR_CLOCK_SKEW=1`) on both CPUs:
/// checks off-by-default byte-identity and bit-exact outputs/state across block sizes
/// 0, 1, 2, 3, 4, 5 and 24 for normal exit+record, always-fire, and fast-fire-bypass builds.
#[test]
fn skewed_cascade_matches_the_interpreter() {
    CPUS.into_iter().for_each(skewed_cascade_on);
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// [`skewed_cascade_matches_the_interpreter`] on `cpu`.
fn skewed_cascade_on(cpu: Cpu) {
    let mut base = skew_sim_module();
    let want = skew_interp_want(&base);
    sir::clock::survey(&mut base);
    let guard = |fire: bool, fast_fire: Option<bool>| sir::clock::Guard {
        fire,
        exit: true,
        force: Some(false),
        freeze: Some(false),
        record: Some(true),
        pm: Some(false),
        hoist: Some(false),
        deadline: Some(false),
        fast_fire,
        lazy: Some(false),
        slice: Some(false),
    };
    let desc_off = sir::clock::KernelDesc::with_skew(false, || {
        sharc_cc::clockk::descriptions(&base, guard(false, None))
    });
    let desc_default = sharc_cc::clockk::descriptions(&base, guard(false, None));
    assert_eq!(
        desc_off, desc_default,
        "{cpu:?}: skew must be off by default"
    );
    let desc_on = sir::clock::KernelDesc::with_skew(true, || {
        sharc_cc::clockk::descriptions(&base, guard(false, None))
    });
    assert_eq!(desc_on.len(), 1);
    assert!(
        desc_on[0].contains("obj REC.f0") && !desc_on[0].contains("lane=y"),
        "expected default tail-1 skew (REC.f0, no lane=y):\n{}",
        desc_on[0]
    );
    let desc_m2 = sir::clock::KernelDesc::with_skew_mode(2, || {
        sharc_cc::clockk::descriptions(&base, guard(false, None))
    });
    assert_eq!(desc_m2.len(), 1);
    assert!(
        desc_m2[0].contains("obj REC.m0") && desc_m2[0].contains("lane=y"),
        "expected mode-2 tail-2 skew (REC.m0 + lane=y):\n{}",
        desc_m2[0]
    );
    for (tag, mode, fire, ff) in [
        ("skew-exit-m1", 1, false, None),
        ("skew-exit-m1-fired", 1, true, None),
        ("skew-exit-m1-fast", 1, false, Some(true)),
        ("skew-exit-m2-fast", 2, false, Some(true)),
    ] {
        let asm = sir::clock::KernelDesc::with_skew_mode(mode, || {
            asm_with_guard(skew_sim_module(), guard(fire, ff), cpu)
        });
        run_skew_sim((cpu, tag), &asm, &want);
    }
}

// TRLC-LINKS: REQ-TC-957, REQ-TC-958, REQ-TC-959, REQ-TC-980, REQ-TC-981, REQ-TC-982, REQ-TC-983, REQ-TC-984
/// End-to-end SHARC simulator test for sliced fast-fire (`Guard::slice = Some(true)` with
/// exit guard, fast fire, and lazy where supported) on both CPUs: checks off-by-default
/// byte-identity and unchanged `.ksd`, verifies bit-exact output and final state against
/// the interpreter across the band program (no event and every event position, normal and
/// always-fire), `lazy_sim_module` (non-resident, resident-record, and always-fire), and
/// `fast_fire_bench_module` (frozen levels and `Or`-chains, normal and always-fire).
#[test]
fn slice_matches_the_interpreter() {
    CPUS.into_iter().for_each(slice_matches_on);
}

// TRLC-LINKS: REQ-TC-957, REQ-TC-958, REQ-TC-959, REQ-TC-980, REQ-TC-981, REQ-TC-982, REQ-TC-983, REQ-TC-984
/// Builds a [`sir::clock::Guard`] for sliced fast-fire simulator tests.
fn slice_guard(
    (fire, record, pm, lazy): (bool, bool, bool, bool),
    slice: Option<bool>,
) -> sir::clock::Guard {
    sir::clock::Guard {
        fire,
        exit: true,
        force: Some(lazy),
        freeze: Some(lazy),
        record: Some(record),
        pm: Some(pm),
        hoist: Some(lazy),
        deadline: Some(lazy),
        fast_fire: Some(true),
        slice,
        lazy: Some(lazy),
    }
}

// TRLC-LINKS: REQ-TC-957, REQ-TC-984
/// Verifies that `None` follows the setting and the kernel description is unchanged for
/// `slice` on `cpu`.
fn slice_check_off_and_ksd(cpu: Cpu) {
    let lazy_base = lazy_sim_module(false);
    assert_eq!(
        sharc_cc::clockk::descriptions(&lazy_base, slice_guard((false, false, false, true), None)),
        sharc_cc::clockk::descriptions(
            &lazy_base,
            slice_guard((false, false, false, true), Some(true))
        ),
        "{cpu:?}: slice=true must not alter the kernel description"
    );
    let asm_none = asm_with_guard(
        lazy_sim_module(true),
        slice_guard((false, true, false, true), None),
        cpu,
    );
    let setting = Some(sir::clock::settings::on("SIR_CLOCK_SLICE"));
    let asm_setting = asm_with_guard(
        lazy_sim_module(true),
        slice_guard((false, true, false, true), setting),
        cpu,
    );
    assert_eq!(
        asm_none, asm_setting,
        "{cpu:?}: slice=None must be byte-identical to the setting's value (SIR_CLOCK_SLICE)"
    );
}

// TRLC-LINKS: REQ-TC-957, REQ-TC-958, REQ-TC-980, REQ-TC-984
/// Simulates the band program (`module("pm")`) under sliced fast-fire on `cpu` across all
/// event patterns for normal and forced fires.
fn slice_check_band(cpu: Cpu) {
    for fire in [false, true] {
        let asm = asm_with_guard(
            module("pm"),
            slice_guard((fire, false, false, false), Some(true)),
            cpu,
        );
        let linked = simrun::build_for(&asm, "f", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
        for p in 0..EVENTS.len() {
            assert_eq!(
                got(&linked, BLOCK, p),
                want("pm", BLOCK, p),
                "slice band fire={fire} pattern={p} on {cpu:?}"
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-957, REQ-TC-958, REQ-TC-980, REQ-TC-984
/// Simulates the resident + record + PM-part band program (`pm_module`) under sliced
/// fast-fire on `cpu`.
fn slice_check_pm_band(cpu: Cpu) {
    for fire in [false, true] {
        let asm = asm_with_guard(
            pm_module(),
            slice_guard((fire, true, true, false), Some(true)),
            cpu,
        );
        let linked = simrun::build_for(&asm, "h", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
        for n in [2, BLOCK / 2 - 1] {
            assert_eq!(
                resident_got(&linked, n),
                resident_want(n),
                "slice pm fire={fire} n={n} on {cpu:?}"
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-957, REQ-TC-958, REQ-TC-959, REQ-TC-980, REQ-TC-984
/// Simulates [`lazy_sim_module`] under sliced fast-fire on `cpu` across non-resident and
/// resident-record configurations.
fn slice_check_lazy(cpu: Cpu) {
    let lazy_want = lazy_interp_want(&lazy_sim_module(false));
    let lazy_configs = [
        ("slice-lazy-nonres", false, false, false),
        ("slice-lazy-nonres-fire", false, false, true),
        ("slice-lazy-resident", true, true, false),
        ("slice-lazy-resident-fire", true, true, true),
    ];
    for (tag, res, rec, fire) in lazy_configs {
        let asm = asm_with_guard(
            lazy_sim_module(res),
            slice_guard((fire, rec, false, true), Some(true)),
            cpu,
        );
        run_lazy_sim((cpu, tag), &asm, &lazy_want);
    }
}

// TRLC-LINKS: REQ-TC-957, REQ-TC-958, REQ-TC-980, REQ-TC-981, REQ-TC-982, REQ-TC-983, REQ-TC-984
/// Simulates [`fast_fire_bench_module`] under sliced fast-fire on `cpu` for normal and
/// always-fire runs.
fn slice_check_bench(cpu: Cpu) {
    let bench_want = bench_interp_want(&fast_fire_bench_module());
    for fire in [false, true] {
        let how = sir::clock::Guard {
            fire,
            exit: true,
            force: Some(true),
            freeze: Some(true),
            record: Some(false),
            pm: Some(false),
            hoist: Some(false),
            deadline: Some(false),
            fast_fire: Some(true),
            slice: Some(true),
            lazy: None,
        };
        let asm = asm_with_guard(fast_fire_bench_module(), how, cpu);
        let tag = if fire {
            "slice-bench-fire"
        } else {
            "slice-bench"
        };
        let _ = run_bench_sim((cpu, tag), &asm, &bench_want);
    }
}

// TRLC-LINKS: REQ-TC-957, REQ-TC-958, REQ-TC-959, REQ-TC-980, REQ-TC-981, REQ-TC-982, REQ-TC-983, REQ-TC-984
/// [`slice_matches_the_interpreter`] on `cpu`.
fn slice_matches_on(cpu: Cpu) {
    slice_check_off_and_ksd(cpu);
    slice_check_band(cpu);
    slice_check_pm_band(cpu);
    slice_check_lazy(cpu);
    slice_check_bench(cpu);
}

// ---------------------------------------------------------------------------
// A call guard's rest from the equations (SIR_CLOCK_REST, REQ-TC-1005, REQ-TC-1006)
// ---------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-1005, REQ-TC-1006
/// End-to-end SHARC simulator test for a call guard's rest built from the equations
/// (`SIR_CLOCK_REST=1`, with sliced fast fire) on both CPUs: bit-exact output and final
/// state against the interpreter for the band program (every event position, normal and
/// always-fire), the resident record program with its part in program memory, the lazy
/// program (non-resident and resident record) and the frozen-level bench, whose forced
/// fires cost no more steps than with the copy of the blocks (`SIR_CLOCK_REST=0`): the
/// copy is the shorter routine there, and it is taken.
#[test]
fn call_rest_from_equations_matches_the_interpreter() {
    CPUS.into_iter().for_each(call_rest_on);
}

// TRLC-LINKS: REQ-TC-1005, REQ-TC-1006
/// A sliced fast-fire call guard ([`slice_guard`] with `exit` false).
fn rest_guard(fire_record_pm_lazy: (bool, bool, bool, bool)) -> sir::clock::Guard {
    let mut g = slice_guard(fire_record_pm_lazy, Some(true));
    g.exit = false;
    g
}

// TRLC-LINKS: REQ-TC-1005, REQ-TC-1006
/// [`call_rest_from_equations_matches_the_interpreter`] on `cpu`.
fn call_rest_on(cpu: Cpu) {
    sir::clock::settings::with("SIR_CLOCK_REST", "1", || {
        [false, true]
            .into_iter()
            .for_each(|fire| rest_band_and_pm(cpu, fire));
        rest_lazy(cpu);
    });
    rest_bench(cpu);
}

// TRLC-LINKS: REQ-TC-1005, REQ-TC-1006
/// The band program (every event pattern) and the resident record program with its part
/// in program memory under a sliced fast-fire call guard on `cpu`.
fn rest_band_and_pm(cpu: Cpu, fire: bool) {
    let asm = asm_with_guard(module("pm"), rest_guard((fire, false, false, false)), cpu);
    let linked = simrun::build_for(&asm, "f", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
    for p in 0..EVENTS.len() {
        let tag = format!("rest band fire={fire} pattern={p} on {cpu:?}");
        assert_eq!(got(&linked, BLOCK, p), want("pm", BLOCK, p), "{tag}");
    }
    let asm = asm_with_guard(pm_module(), rest_guard((fire, true, true, false)), cpu);
    let linked = simrun::build_for(&asm, "h", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
    for n in [2, BLOCK / 2 - 1] {
        let tag = format!("rest pm fire={fire} n={n} on {cpu:?}");
        assert_eq!(resident_got(&linked, n), resident_want(n), "{tag}");
    }
}

// TRLC-LINKS: REQ-TC-1005, REQ-TC-1006
/// [`lazy_sim_module`] (non-resident and resident record) under a sliced fast-fire call
/// guard on `cpu`.
fn rest_lazy(cpu: Cpu) {
    let lazy_want = lazy_interp_want(&lazy_sim_module(false));
    for (tag, res, rec, fire) in [
        ("rest-lazy-nonres", false, false, false),
        ("rest-lazy-nonres-fire", false, false, true),
        ("rest-lazy-resident", true, true, false),
        ("rest-lazy-resident-fire", true, true, true),
    ] {
        let how = rest_guard((fire, rec, false, true));
        let asm = asm_with_guard(lazy_sim_module(res), how, cpu);
        run_lazy_sim((cpu, tag), &asm, &lazy_want);
    }
}

// TRLC-LINKS: REQ-TC-1005
/// [`fast_fire_bench_module`] with the rest from the equations and with the copy of the
/// blocks on `cpu`: bit-exact, and the forced fires of the first cost no more steps.
fn rest_bench(cpu: Cpu) {
    let bench_want = bench_interp_want(&fast_fire_bench_module());
    let bench = |fire: bool| {
        let mut how = rest_guard((fire, false, false, false));
        (how.force, how.freeze) = (Some(true), Some(true));
        asm_with_guard(fast_fire_bench_module(), how, cpu)
    };
    let mut steps = Vec::new();
    for (on, fire) in [("1", false), ("1", true), ("0", false), ("0", true)] {
        let tag = format!("rest={on} bench fire={fire}");
        let asm = sir::clock::settings::with("SIR_CLOCK_REST", on, || bench(fire));
        steps.push(run_bench_sim((cpu, &tag), &asm, &bench_want));
    }
    eprintln!("call_rest bench {cpu:?}: steps (rest, rest fired, copy, copy fired) {steps:?}");
    assert!(
        steps[1] <= steps[3],
        "{cpu:?}: the shorter rest must not cost forced-fire steps: {steps:?}"
    );
}

// TRLC-LINKS: REQ-TC-1008
/// End-to-end SHARC simulator test for watched table words (`SIR_CLOCK_WATCH=1`) on both
/// CPUs: in [`watched_module`] the coefficients come from a function that is not an `init`
/// function, so the table words that read them are watched (the code differs from
/// `SIR_CLOCK_WATCH=0`, which refills them on every call); the outputs and final states
/// match the interpreter, the new coefficients set between calls included.
#[test]
fn watched_table_words_match_the_interpreter() {
    CPUS.into_iter().for_each(watched_on);
}

// TRLC-LINKS: REQ-TC-1008
/// [`watched_table_words_match_the_interpreter`] on `cpu`.
fn watched_on(cpu: Cpu) {
    let guard = |fire: bool| sir::clock::Guard {
        fire,
        exit: true,
        force: Some(false),
        freeze: Some(false),
        record: Some(true),
        pm: Some(false),
        hoist: Some(false),
        deadline: Some(false),
        fast_fire: Some(true),
        slice: None,
        lazy: Some(false),
    };
    for fire in [false, true] {
        let build = |on| {
            let asm = || asm_with_guard(watched_module(), guard(fire), cpu);
            sir::clock::settings::with("SIR_CLOCK_WATCH", on, asm)
        };
        let asm = ["1", "0"].map(build);
        assert_ne!(asm[0], asm[1], "{cpu:?}: the coefficient words are watched");
        for (on, a) in ["1", "0"].iter().zip(&asm) {
            let linked = simrun::build_for(a, "h", cpu).unwrap_or_else(|e| panic!("{e}\n{a}"));
            watched_check(&linked, (cpu, on, fire));
        }
    }
}

// TRLC-LINKS: REQ-TC-1008
/// The outputs and states of [`watched_module`] linked as `linked` against the interpreter.
fn watched_check(linked: &simrun::Linked, (cpu, on, fire): (Cpu, &str, bool)) {
    for n in [2, BLOCK / 2 - 1] {
        let want = resident_want_of(&watched_module(), n);
        let tag = format!("watch={on} fire={fire} n={n} on {cpu:?}");
        assert_eq!(resident_got(linked, n), want, "{tag}");
    }
}

// TRLC-LINKS: REQ-TC-1030, REQ-TC-1031, REQ-TC-1032, REQ-TC-1033, REQ-TC-1034
/// End-to-end SHARC simulator test for the words a resident kernel keeps from call to
/// call (`SIR_CLOCK_HOME`, `SIR_CLOCK_LAZY_SHADOWS`, docs/design/clocking.md 4.31) on both
/// CPUs: the resident program (two instances in turn, an `init` function between calls of
/// one of them, a call of one sample that takes the fallback loop) with a record, under
/// the call and the exit guard, the copied and the fast fire, firing as proved and on every
/// sample. With both settings the bound block neither copies the record nor stores the
/// shadows (the code differs from both off); every combination matches the interpreter,
/// so the fallback loop and the `init` function take the kept words back.
#[test]
fn kept_words_match_the_interpreter() {
    CPUS.into_iter().for_each(kept_on);
}

// TRLC-LINKS: REQ-TC-1030, REQ-TC-1031, REQ-TC-1032, REQ-TC-1033, REQ-TC-1034
/// [`kept_words_match_the_interpreter`] on `cpu`.
fn kept_on(cpu: Cpu) {
    let hows = [false, true]
        .into_iter()
        .flat_map(|f| [(f, false, false), (f, false, true), (f, true, true)]);
    let mut bad = Vec::new();
    for how in hows {
        let asm = KEPT_SETTINGS.map(|on| kept_asm(cpu, how, on));
        assert_ne!(
            asm[0], asm[1],
            "{cpu:?} {how:?}: the kernel keeps the words"
        );
        for (on, a) in KEPT_SETTINGS.iter().zip(&asm) {
            bad.extend(kept_check(cpu, (how, *on), a));
        }
    }
    assert!(bad.is_empty(), "{bad:#?}");
}

/// `SIR_CLOCK_HOME` and `SIR_CLOCK_LAZY_SHADOWS` in [`kept_words_match_the_interpreter`].
const KEPT_SETTINGS: [(&str, &str); 4] = [("1", "1"), ("0", "0"), ("1", "0"), ("0", "1")];

// TRLC-LINKS: REQ-TC-1030, REQ-TC-1031
/// The resident program on `cpu` with a record under guard `how` (fire on every sample,
/// exit guard, fast fire) and the two settings `on`.
fn kept_asm(cpu: Cpu, how: (bool, bool, bool), on: (&'static str, &'static str)) -> String {
    let asm = || asm_with_guard(resident_module(), kept_guard(how), cpu);
    let lazy = || sir::clock::settings::with("SIR_CLOCK_LAZY_SHADOWS", on.1, asm);
    sir::clock::settings::with("SIR_CLOCK_HOME", on.0, lazy)
}

// TRLC-LINKS: REQ-TC-1030, REQ-TC-1170
/// The guard of [`kept_asm`]: a record, firing on every sample when `fire`, the exit guard
/// when `exit`, the fast fire when `fast`.
fn kept_guard((fire, exit, fast): (bool, bool, bool)) -> sir::clock::Guard {
    sir::clock::Guard {
        fire,
        exit,
        force: Some(false),
        freeze: Some(false),
        record: Some(true),
        pm: Some(false),
        hoist: Some(false),
        deadline: Some(false),
        fast_fire: Some(fast),
        slice: None,
        lazy: Some(false),
    }
}

// TRLC-LINKS: REQ-TC-1030, REQ-TC-1031, REQ-TC-1032
/// The runs of `asm` ([`kept_asm`]) on `cpu` that differ from the interpreter, by tag.
fn kept_check(cpu: Cpu, (how, on): ((bool, bool, bool), (&str, &str)), asm: &str) -> Vec<String> {
    let linked = simrun::build_for(asm, "h", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
    let runs = [1, 2, 3, BLOCK / 2 - 1].into_iter();
    let bad = runs.filter(|n| resident_got(&linked, *n) != resident_want(*n));
    bad.map(|n| format!("kept {on:?} {how:?} n={n} on {cpu:?}"))
        .collect()
}

// TRLC-LINKS: REQ-TC-1056
/// The loop of `sir-smt`'s `clock_table` LEVELS (an envelope, two 0/1 mode words and two
/// latches, the first latch's `e > 1.0` a frozen level while its mode is on) over an
/// instance of 160 words with a reserve, run by a harness in calls of 5, 11, 16, 9, 3, 20
/// and 0 samples over an input that is quiet, then loud with zero crossings (the mode switches
/// on and off inside calls and between them), then quiet again.
fn modes_module() -> sir::Module {
    modes_module_of(&[5, 11, 16, 9, 3, 20], MODES_BODY)
}

// TRLC-LINKS: REQ-TC-1056, REQ-TC-1103
/// [`modes_module`] with the harness's calls of `calls` samples (then one of none) and the
/// loop `body`.
fn modes_module_of(calls: &[u32], body: &str) -> sir::Module {
    let xs: Vec<u32> = (0..64)
        .map(|k: i32| {
            let x = match k {
                0..=9 => 0.1,
                10..=39 => 2.5 + (k % 7) as f32 * 0.5,
                _ => 0.05,
            };
            let sign = if (k / 3) % 2 == 0 { 1.0f32 } else { -1.0 };
            (x * sign).to_bits()
        })
        .collect();
    let mut inst = vec![0u32; 160];
    inst[4] = 1;
    let mut harness = String::from(
        "func @harness() export {\nbb0():\n  %0: ptr.dm = addr @d\n  %1: ptr.dm = addr @x\n  \
         %2: ptr.dm = addr @y\n",
    );
    let (mut v, mut at) = (3, 0);
    for &n in calls {
        harness.push_str(&format!(
            "  %{a}: i32 = const {at}\n  %{x}: ptr.dm = ptradd %1, %{a}\n  \
             %{y}: ptr.dm = ptradd %2, %{a}\n  %{c}: i32 = const {n}\n  \
             call @f(%0, %{c}, %{x}, %{y})\n",
            a = v,
            x = v + 1,
            y = v + 2,
            c = v + 3,
        ));
        v += 4;
        at += n;
    }
    // A call of no sample: the fallback loop, which takes back the words a kernel keeps
    // (clocking.md 4.31), so the instance is the program's when it is read.
    harness.push_str(&format!(
        "  %{v}: i32 = const 0\n  call @f(%0, %{v}, %1, %2)\n  ret\n}}\n"
    ));
    let text = format!(
        "global @d: dm 160 = [{inst}]\nglobal @x: dm 64 = [{xs}]\nglobal @y: dm 64\n\
         func @f(ptr.dm noalias 160, i32, ptr.dm, ptr.dm) export range %0 1 1 0 1 \
         range %0 4 1 0 1 reserve %0 32 120 {{\n{body}}}\n{harness}",
        inst = fmt_sim_words(&inst),
        xs = fmt_sim_words(&xs),
        body = body,
    );
    let m = sir::parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    m
}

/// The body of [`modes_module`]'s loop (`sir-smt` `clock_table` LEVELS).
const MODES_BODY: &str = "bb0(%0: ptr.dm, %1: i32, %2: ptr.dm, %3: ptr.dm):
  %4: i32 = const 0
  br bb1(%4)
bb1(%5: i32):
  %6: i1 = cmp.lt %5, %1
  cbr %6, bb2(), bb3()
bb2():
  %7: ptr.dm = ptradd %2, %5
  %8: f32 = load %7
  %9: f32 = load %0
  %10: i32 = const 1
  %11: i32 = const 0
  %12: f32 = const 1065185444
  %13: f32 = mul %12, %9
  %14: f32 = abs %8
  %15: f32 = max %14, %13
  store %0, %15
  %16: i32 = const 3
  %17: ptr.dm = ptradd %0, %16
  %18: f32 = load %17
  store %17, %8
  %19: ptr.dm = ptradd %0, %10
  %20: i32 = load %19
  %21: i1 = cmp.ne %20, %11
  %22: i1 = cmp.eq %20, %11
  %23: f32 = const 0
  %24: i1 = cmp.gt %8, %23
  %25: i1 = cmp.le %18, %23
  %26: i1 = and %24, %25
  %27: i1 = and %21, %26
  %28: f32 = const 1073741824
  %29: i1 = cmp.gt %15, %28
  %30: i1 = and %22, %29
  %31: i32 = select %30, %10, %20
  %32: i32 = select %27, %11, %31
  store %19, %32
  %33: i32 = const 2
  %34: ptr.dm = ptradd %0, %33
  %35: f32 = load %34
  %36: f32 = const 1065353216
  %37: i1 = cmp.gt %15, %36
  %38: i1 = and %21, %37
  %39: f32 = select %38, %8, %35
  store %34, %39
  %40: i32 = const 4
  %41: ptr.dm = ptradd %0, %40
  %42: i32 = load %41
  %43: i1 = cmp.ne %42, %11
  %44: i1 = cmp.eq %42, %11
  %45: f32 = const 1077936128
  %46: i1 = cmp.gt %15, %45
  %47: f32 = const 1056964608
  %48: i1 = cmp.lt %15, %47
  %49: i1 = and %43, %46
  %50: i1 = and %44, %48
  %51: i32 = select %49, %11, %42
  %52: i32 = select %50, %10, %51
  store %41, %52
  %53: i32 = const 5
  %54: ptr.dm = ptradd %0, %53
  %55: f32 = load %54
  %56: f32 = select %49, %8, %55
  store %54, %56
  %57: f32 = add %39, %56
  %58: f32 = add %57, %15
  %59: ptr.dm = ptradd %3, %5
  store %59, %58
  %60: i32 = add %5, %10
  br bb1(%60)
bb3():
  ret
";

/// The outputs and the instance's first 6 words of [`modes_module`] in the interpreter.
fn modes_want(m: &sir::Module) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    it.call("harness", &[]).unwrap();
    let mut words = it.read_global("y", 64).unwrap();
    words.extend(it.read_global("d", 6).unwrap());
    words
}

// TRLC-LINKS: REQ-TC-1056
/// The mode word (word 1) of [`modes_module`] in the interpreter at each call's entry and
/// after each sample.
fn modes_seen(m: &sir::Module) -> (Vec<u32>, Vec<u32>) {
    let mut it = sir::Interp::new(m);
    let at = |it: &sir::Interp, n: &str| it.addr_of(n).unwrap();
    let (d, x, y) = (at(&it, "d"), at(&it, "x"), at(&it, "y"));
    let (mut starts, mut samples, mut k) = (Vec::new(), Vec::new(), 0);
    for n in [5u32, 11, 16, 9, 3, 20] {
        starts.push(it.mem(sir::Space::Dm).read(d + 1));
        for _ in 0..n {
            let args = [Val::W(d), Val::i32(1), Val::W(x + k), Val::W(y + k)];
            it.call("f", &args).unwrap();
            samples.push(it.mem(sir::Space::Dm).read(d + 1));
            k += 1;
        }
    }
    (starts, samples)
}

// TRLC-LINKS: REQ-TC-1050, REQ-TC-1053, REQ-TC-1056
/// One kernel per mode (`SIR_CLOCK_MODES=1`, docs/design/clocking.md 4.33) on both CPUs:
/// a second kernel without the level test runs the calls that start with the modes off;
/// the modes switch on and off inside calls and between them, and the outputs and the
/// instance match the interpreter's, with the call guard and with every sample firing.
#[test]
fn modes_switch_and_match_the_interpreter() {
    let want = modes_want(&modes_module());
    let (starts, samples) = modes_seen(&modes_module());
    assert!(
        starts.contains(&0) && starts.contains(&1),
        "calls start off and on: {starts:?}"
    );
    let ons = samples
        .windows(2)
        .filter(|w| w[0] == 0 && w[1] == 1)
        .count();
    let offs = samples
        .windows(2)
        .filter(|w| w[0] == 1 && w[1] == 0)
        .count();
    assert!(
        ons >= 2 && offs >= 2,
        "the mode switches both ways: {samples:?}"
    );
    for cpu in CPUS {
        for (fire, record) in [(false, false), (true, false), (false, true), (true, true)] {
            modes_run(cpu, (fire, record), &want);
        }
    }
}

// TRLC-LINKS: REQ-TC-1056
/// [`modes_switch_and_match_the_interpreter`] on `cpu`, with every sample firing when
/// `fire` and with a record (whose words a kernel keeps between calls, clocking.md 4.31)
/// when `record`.
fn modes_run(cpu: Cpu, (fire, record): (bool, bool), want: &[u32]) {
    let mut m = modes_module();
    let how = sir::clock::Guard {
        fire,
        exit: true,
        force: Some(true),
        freeze: Some(true),
        record: Some(record),
        pm: Some(false),
        hoist: Some(false),
        deadline: Some(false),
        fast_fire: Some(false),
        slice: Some(false),
        lazy: Some(false),
    };
    let bound = sir::clock::settings::with("SIR_CLOCK_MODES", "1", || {
        sharc_cc::clockk::bind_module(&mut m, cpu, how)
    });
    assert_eq!(bound, 2, "two kernels on {cpu:?}\n{m}");
    assert!(
        m.func("_ckf_1q_exact").is_some(),
        "the quiet kernel's iteration"
    );
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    let o = sharc_cc::driver::Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::compile_opts(&m, &o).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    let tag = format!("modes fire={fire} record={record}");
    let linked = simrun::build_for(&asm, "harness", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
    let (_, _, _, st) = simrun::run(&linked, &[], 0).unwrap_or_else(|e| panic!("{tag}: {e}"));
    let (y, d) = (linked.sym("y"), linked.sym("d"));
    let mut got: Vec<u32> = (0..64).map(|k| st.read_dm32(y + k).unwrap()).collect();
    got.extend((0..6).map(|k| st.read_dm32(d + k).unwrap()));
    assert_eq!(got, want, "{tag} on {cpu:?} diverged from the interpreter");
}

// TRLC-LINKS: REQ-TC-1121, REQ-TC-1122
/// The caller of two kernels (clocking.md 4.37) on both CPUs: each kernel sets its dirty word
/// only where it refills, and clears the other's there, so at most one of the two is set; no
/// path to a kernel stores into the other's dirty word on every call. A plan kernel's refill
/// that did not clear the quiet kernel's word fails this test (the switching runs of
/// [`modes_switch_and_match_the_interpreter`] need a word the quiet kernel's table reads to
/// change in a plan kernel's call to see it).
#[test]
fn modes_mark_each_other_where_they_refill() {
    for cpu in CPUS {
        let mut m = modes_module();
        let how = sir::clock::Guard {
            fire: false,
            exit: true,
            force: Some(true),
            freeze: Some(true),
            record: Some(false),
            pm: Some(false),
            hoist: Some(false),
            deadline: Some(false),
            fast_fire: Some(false),
            slice: Some(false),
            lazy: Some(false),
        };
        let bound = sir::clock::settings::with("SIR_CLOCK_MODES", "1", || {
            sharc_cc::clockk::bind_module(&mut m, cpu, how)
        });
        assert_eq!(bound, 2, "two kernels on {cpu:?}\n{m}");
        let f = m.func("f").expect("the bound loop");
        marks_each_other(f, cpu);
    }
}

/// [`modes_mark_each_other_where_they_refill`]'s check of the bound caller `f` on `cpu`.
fn marks_each_other(f: &sir::Function, cpu: Cpu) {
    let marks = dirty_marks(f);
    let set: std::collections::BTreeSet<i64> = marks
        .iter()
        .flat_map(|b| b.iter().filter(|w| w.1 == 1))
        .map(|w| w.0)
        .collect();
    assert_eq!(set.len(), 2, "two dirty words on {cpu:?}: {marks:?}\n{f}");
    for (k, b) in marks.iter().enumerate() {
        let sets = b.iter().filter(|w| w.1 == 1).map(|w| w.0);
        let pairs = sets.flat_map(|w| set.iter().filter(move |o| **o != w).map(move |o| (w, *o)));
        for (w, o) in pairs {
            assert!(
                b.contains(&(o, 0)),
                "bb{k} sets dirty word {w} and leaves {o} on {cpu:?}\n{f}"
            );
        }
    }
}

/// The stores of the constants 0 and 1 into words `ptradd p, k` of each block of `f`:
/// `(k, value)`.
fn dirty_marks(f: &sir::Function) -> Vec<Vec<(i64, i64)>> {
    let defs: std::collections::BTreeMap<sir::Value, &sir::Inst> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| Some((i.result?, i)))
        .collect();
    let konst = |v: &sir::Value| match defs.get(v) {
        Some(i) if i.op == sir::Opcode::Const => match i.imm {
            sir::Imm::Int(k) => Some(k),
            _ => None,
        },
        _ => None,
    };
    let word = |v: &sir::Value| match defs.get(v) {
        Some(i) if i.op == sir::Opcode::PtrAdd => konst(&i.args[1]),
        _ => None,
    };
    let store = |i: &sir::Inst| match (i.op, &i.args[..]) {
        (sir::Opcode::Store, [a, v]) => Some((word(a)?, konst(v).filter(|k| *k <= 1)?)),
        _ => None,
    };
    let block = |b: &sir::BlockData| b.insts.iter().filter_map(store).collect();
    f.blocks.iter().map(block).collect()
}

// TRLC-LINKS: REQ-TC-1102, REQ-TC-1103
/// The hand-off (clocking.md 4.36, `SIR_CLOCK_LEAVE`) on both CPUs: a tracked call guard,
/// the quiet kernel leaving at the fire that turns the mode on and the plan's kernel going
/// on from the next sample. The harness calls the loop for `a` samples and then for the
/// rest, `a` from 0 to 10, so the mode turns on at every sample position 0..10 of the
/// second call (sample 10 of the input), the first call runs before it and a call with no
/// sample after it; outputs and instance match the interpreter's, with and without a
/// record.
///
/// The runs are split by CPU and by record into tests of their own (the module of the same
/// name, and one such module per setting checked with it), so that they run side by side.
#[test]
fn modes_hand_off_turns_on_at_sample_10() {
    let samples = modes_seen(&modes_module()).1;
    assert_eq!(
        samples.iter().position(|w| *w == 1),
        Some(10),
        "{samples:?}"
    );
}

// TRLC-LINKS: REQ-TC-1102, REQ-TC-1103
/// The runs of the hand-off test on `cpu`, with or without a `record`: the mode turns on at
/// every sample position 0..10 of the second call.
fn modes_hand_off_on(cpu: Cpu, record: bool) {
    let body = counted_body();
    for a in 0..=10u32 {
        let calls = [a, 64 - a];
        let mut want = modes_want(&modes_module_of(&calls, &body));
        want.push(64);
        modes_leave_run(cpu, (&calls, record), &want);
    }
}

/// The hand-off runs under a clocking setting (`$set`, or none), one test per CPU and per
/// record, in the module `$name`.
macro_rules! hand_off_tests {
    ($name:ident, $set:expr) => {
        mod $name {
            use super::*;

            fn run(cpu: Cpu, record: bool) {
                let set: Option<(&str, &str)> = $set;
                match set {
                    Some((k, v)) => {
                        sir::clock::settings::with(k, v, || modes_hand_off_on(cpu, record))
                    }
                    None => modes_hand_off_on(cpu, record),
                }
            }

            #[test]
            fn adsp2146x() {
                run(Cpu::Adsp2146x, false);
            }

            #[test]
            fn adsp2146x_record() {
                run(Cpu::Adsp2146x, true);
            }

            #[test]
            fn adsp2156x() {
                run(Cpu::Adsp2156x, false);
            }

            #[test]
            fn adsp2156x_record() {
                run(Cpu::Adsp2156x, true);
            }
        }
    };
}

// TRLC-LINKS: REQ-TC-1102, REQ-TC-1103
hand_off_tests!(
    modes_hand_off_at_every_sample_and_match_the_interpreter,
    None
);
// TRLC-LINKS: REQ-TC-1150, REQ-TC-1151
hand_off_tests!(
    lean_fires_match_the_interpreter_hand_off,
    Some(("SIR_CLOCK_LEAN_FIRE", "1"))
);
// TRLC-LINKS: REQ-TC-1170, REQ-TC-1171
hand_off_tests!(
    written_through_records_match_the_interpreter_hand_off,
    Some(("SIR_CLOCK_WRITE_THROUGH", "1"))
);
// TRLC-LINKS: REQ-TC-1173
hand_off_tests!(
    lean_calls_match_the_interpreter_hand_off,
    Some(("SIR_CLOCK_LEAN_CALL", "1"))
);

// TRLC-LINKS: REQ-TC-1102, REQ-TC-1103
/// One run of [`modes_hand_off_on`].
fn modes_leave_run(cpu: Cpu, (calls, record): (&[u32], bool), want: &[u32]) {
    let mut m = modes_module_of(calls, &counted_body());
    let how = sir::clock::Guard {
        fire: false,
        exit: false,
        force: Some(true),
        freeze: Some(true),
        record: Some(record),
        pm: Some(false),
        hoist: Some(false),
        deadline: Some(false),
        fast_fire: Some(true),
        slice: Some(true),
        lazy: Some(true),
    };
    let bound = sir::clock::settings::with("SIR_CLOCK_MODES", "1", || {
        sharc_cc::clockk::bind_module(&mut m, cpu, how)
    });
    assert_eq!(bound, 2, "two kernels on {cpu:?}\n{m}");
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    let o = sharc_cc::driver::Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::compile_opts(&m, &o).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    assert!(
        asm.contains("_ckf_1q_leave:"),
        "the quiet kernel leaves on {cpu:?}"
    );
    let tag = format!("hand-off calls={calls:?} record={record}");
    let linked = simrun::build_for(&asm, "harness", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
    let (_, _, _, st) = simrun::run(&linked, &[], 0).unwrap_or_else(|e| panic!("{tag}: {e}"));
    let (y, d) = (linked.sym("y"), linked.sym("d"));
    let mut got: Vec<u32> = (0..64).map(|k| st.read_dm32(y + k).unwrap()).collect();
    got.extend((0..7).map(|k| st.read_dm32(d + k).unwrap()));
    assert_eq!(got, want, "{tag} on {cpu:?} diverged from the interpreter");
}

// TRLC-LINKS: REQ-TC-1103
/// [`MODES_BODY`] with a sample counter in word 6 (a lazy counter: the guard tracks the
/// samples since its last fire, so a fire ends at a sample boundary and may leave).
fn counted_body() -> String {
    let counter = "  %61: i32 = const 6\n  %62: ptr.dm = ptradd %0, %61\n  %63: i32 = load %62\n  \
                   %64: i32 = add %63, %10\n  store %62, %64\n";
    let at = "  %60: i32 = add %5, %10\n";
    assert!(MODES_BODY.contains(at));
    MODES_BODY.replace(at, &format!("{counter}{at}"))
}

// TRLC-LINKS: REQ-TC-1150, REQ-TC-1151
/// The lean fire (`SIR_CLOCK_LEAN_FIRE=1`, clocking.md 4.39) on both CPUs: the tracked quiet
/// kernel that hands off at every sample position of a call, and the lazy counters' kernels
/// with their forced fires (exit and call guards, with and without the fast fire path and a
/// record), give the interpreter's words; in the lean listing the quiet kernel's routine
/// saves none of the data registers its kernel saves, and its shim keeps fewer saves.
#[test]
fn lean_fires_match_the_interpreter() {
    let lean = |f: &dyn Fn()| sir::clock::settings::with("SIR_CLOCK_LEAN_FIRE", "1", f);
    for cpu in CPUS {
        lean(&|| lazy_counters_and_forced_fires_on(cpu));
        let off = sir::clock::settings::with("SIR_CLOCK_LEAN_FIRE", "0", || {
            modes_leave_asm(cpu, (&[3, 61], true))
        });
        let on = sir::clock::settings::with("SIR_CLOCK_LEAN_FIRE", "1", || {
            modes_leave_asm(cpu, (&[3, 61], true))
        });
        lean_listing_shrinks(cpu, &off, &on);
    }
}

// TRLC-LINKS: REQ-TC-1150, REQ-TC-1151
/// The checks of [`lean_fires_match_the_interpreter`] on listing `on` (lean) against `off`.
fn lean_listing_shrinks(cpu: Cpu, off: &str, on: &str) {
    assert!(
        !on.contains(" //@"),
        "{cpu:?}: a mark left in the listing\n{on}"
    );
    let (shim_off, shim_on) = (
        func_insts(off, "_ckf_1q_cold"),
        func_insts(on, "_ckf_1q_cold"),
    );
    assert!(
        shim_on.len() < shim_off.len(),
        "{cpu:?}: the lean shim keeps every save\n{}",
        shim_on.join("\n")
    );
    // The data registers function `sym` of `asm` saves in its frame.
    let saves = |asm: &str, sym: &str| -> Vec<String> {
        let data = |t: &String| {
            let r = t.split(", I6) = ").nth(1)?;
            (t.starts_with("DM(-") && r.starts_with('R') && r[1..].parse::<u8>().is_ok())
                .then(|| r.to_string())
        };
        func_insts(asm, sym).iter().filter_map(data).collect()
    };
    let kernel = saves(on, "_ckf_1q");
    let both = |asm: &str| -> Vec<String> {
        let r = saves(asm, "_ckf_1q_exact");
        r.into_iter().filter(|x| kernel.contains(x)).collect()
    };
    assert_eq!(
        both(on),
        Vec::<String>::new(),
        "{cpu:?}: the lean routine saves the kernel's\n{on}"
    );
    assert!(
        func_insts(on, "_ckf_1q_exact").len() <= func_insts(off, "_ckf_1q_exact").len(),
        "{cpu:?}: the lean routine is longer"
    );
}

// TRLC-LINKS: REQ-TC-1150, REQ-TC-1151
/// The listing of [`modes_leave_run`]'s module for calls `calls`.
fn modes_leave_asm(cpu: Cpu, (calls, record): (&[u32], bool)) -> String {
    let mut m = modes_module_of(calls, &counted_body());
    let how = sir::clock::Guard {
        fire: false,
        exit: false,
        force: Some(true),
        freeze: Some(true),
        record: Some(record),
        pm: Some(false),
        hoist: Some(false),
        deadline: Some(false),
        fast_fire: Some(true),
        slice: Some(true),
        lazy: Some(true),
    };
    let bound = sir::clock::settings::with("SIR_CLOCK_MODES", "1", || {
        sharc_cc::clockk::bind_module(&mut m, cpu, how)
    });
    assert_eq!(bound, 2, "two kernels on {cpu:?}\n{m}");
    let o = sharc_cc::driver::Opts {
        cpu,
        ..Default::default()
    };
    sharc_cc::compile_opts(&m, &o).unwrap_or_else(|e| panic!("{e:?}\n{m}"))
}

// TRLC-LINKS: REQ-TC-1170, REQ-TC-1171
/// Records written through (`SIR_CLOCK_WRITE_THROUGH=1`, clocking.md 4.40) on both CPUs: the
/// kernel keeps its record in its instance from call to call, copies it in where it refills
/// and copies back after every call the words the loop stores. Against the interpreter: the
/// quiet kernel's hand-off at every sample position 0..10 of a call and the two kernels that
/// switch inside calls and between them (each refill marks the other kernel, so neither
/// keeps a record the other's calls changed; the harness reads the instance with no `init`
/// call), the lazy counters' forced fires (exit and call guards, with and without the fast
/// fire path and a record), and the resident program (two instances in turn, an `init`
/// function between calls, a call that takes the fallback loop) under the call and the exit
/// guard, the copied and the fast fire, firing as proved and on every sample, read through an
/// `init` function and without one ([`open_module`]); the listing differs from the setting's
/// off. Where a function that is not an `init` function writes words of the hot path
/// ([`writer_module`]) the listing is the setting's off (a kernel that kept its record there
/// would miss the writes: the mutation this catches).
#[test]
fn written_through_records_match_the_interpreter() {
    CPUS.into_iter().for_each(through_on);
}

// TRLC-LINKS: REQ-TC-1170, REQ-TC-1171
/// Part of [`written_through_records_match_the_interpreter`], a test of its own so that the
/// parts run side by side: the two kernels that switch, with records written through (the
/// hand-off runs: `written_through_records_match_the_interpreter_hand_off`).
#[test]
fn written_through_records_match_the_interpreter_in_modes() {
    let on = |f: &dyn Fn()| sir::clock::settings::with("SIR_CLOCK_WRITE_THROUGH", "1", f);
    on(&modes_switch_and_match_the_interpreter);
}

// TRLC-LINKS: REQ-TC-1170, REQ-TC-1171
/// Part of [`written_through_records_match_the_interpreter`]: the lazy counters' forced fires
/// on both CPUs, with records written through.
#[test]
fn written_through_records_match_the_interpreter_with_lazy_counters() {
    let on = |f: &dyn Fn()| sir::clock::settings::with("SIR_CLOCK_WRITE_THROUGH", "1", f);
    for cpu in CPUS {
        on(&|| lazy_counters_and_forced_fires_on(cpu));
    }
}

// TRLC-LINKS: REQ-TC-1170, REQ-TC-1171
/// The resident programs of [`written_through_records_match_the_interpreter`] on `cpu`.
fn through_on(cpu: Cpu) {
    let mut bad = Vec::new();
    for how in kept_hows() {
        let ms = [
            ("resident", resident_module()),
            ("open", open_module()),
            ("writer", writer_module()),
        ];
        for (name, m) in ms {
            bad.extend(through_case(cpu, how, (name, &m)));
        }
    }
    assert!(bad.is_empty(), "{bad:#?}");
}

/// The guards of the resident runs: fire on every sample or not; the call guard copied, the
/// call guard fast, the exit guard fast.
fn kept_hows() -> impl Iterator<Item = (bool, bool, bool)> {
    [false, true]
        .into_iter()
        .flat_map(|f| [(f, false, false), (f, false, true), (f, true, true)])
}

// TRLC-LINKS: REQ-TC-1170, REQ-TC-1171
/// One program `m` of [`through_on`] under guard `how`: the listing with the setting differs
/// from the one without it unless the program is the writer, and the runs that differ from
/// the interpreter, by tag.
fn through_case(cpu: Cpu, how: (bool, bool, bool), (name, m): (&str, &sir::Module)) -> Vec<String> {
    let asm = ["1", "0"].map(|on| {
        sir::clock::settings::with("SIR_CLOCK_WRITE_THROUGH", on, || {
            asm_with_guard(m.clone(), kept_guard(how), cpu)
        })
    });
    // Another function writes the hot path's words: the record is copied in on every call,
    // as without the setting.
    let kept = name != "writer";
    assert_eq!(
        asm[0] != asm[1],
        kept,
        "{cpu:?} {how:?} {name}: the record is kept: {kept}"
    );
    resident_runs(&asm[0], (cpu, m), &format!("through {name} {how:?}"))
}

// TRLC-LINKS: REQ-TC-1170, REQ-TC-1173
/// The runs of `asm`, a listing of resident program `m` on `cpu`, that differ from the
/// interpreter's words, by tag.
fn resident_runs(asm: &str, (cpu, m): (Cpu, &sir::Module), tag: &str) -> Vec<String> {
    let linked = simrun::build_for(asm, "h", cpu).unwrap_or_else(|e| panic!("{e}"));
    let runs = [1, 2, 3, BLOCK / 2 - 1].into_iter();
    let bad = runs.filter(|n| resident_got(&linked, *n) != resident_want_of(m, *n));
    bad.map(|n| format!("{tag} n={n} on {cpu:?}")).collect()
}

// TRLC-LINKS: REQ-TC-1173
/// The lean kernel call (`SIR_CLOCK_LEAN_CALL=1`, clocking.md 4.41) on both CPUs: a kernel
/// does not save the callee-saved registers its caller's frame saves and does not need
/// after the call. Against the interpreter: the quiet kernel's hand-off at every sample
/// position 0..10 of a call, the two kernels that switch inside calls and between them, the
/// lazy counters' forced fires (exit and call guards, with and without the fast fire path
/// and a record), and the resident program under the call and the exit guard, the copied and
/// the fast fire, firing as proved and on every sample. In the lean listing no mark is left
/// and the quiet kernel saves fewer registers.
#[test]
fn lean_calls_match_the_interpreter() {
    CPUS.into_iter().for_each(lean_call_listing);
    for cpu in CPUS {
        let m = resident_module();
        let asm = |how| {
            sir::clock::settings::with("SIR_CLOCK_LEAN_CALL", "1", || {
                asm_with_guard(m.clone(), kept_guard(how), cpu)
            })
        };
        let runs = kept_hows().map(|how| resident_runs(&asm(how), (cpu, &m), &format!("{how:?}")));
        let bad: Vec<String> = runs.flatten().collect();
        assert!(bad.is_empty(), "lean call: {bad:#?}");
    }
}

// TRLC-LINKS: REQ-TC-1173
/// Part of [`lean_calls_match_the_interpreter`], a test of its own so that the parts run side
/// by side: the two kernels that switch, with the lean call (the hand-off runs:
/// `lean_calls_match_the_interpreter_hand_off`).
#[test]
fn lean_calls_match_the_interpreter_in_modes() {
    let lean = |f: &dyn Fn()| sir::clock::settings::with("SIR_CLOCK_LEAN_CALL", "1", f);
    lean(&modes_switch_and_match_the_interpreter);
}

// TRLC-LINKS: REQ-TC-1173
/// Part of [`lean_calls_match_the_interpreter`]: the lazy counters' forced fires on both CPUs
/// with the lean call.
#[test]
fn lean_calls_match_the_interpreter_with_lazy_counters() {
    let lean = |f: &dyn Fn()| sir::clock::settings::with("SIR_CLOCK_LEAN_CALL", "1", f);
    for cpu in CPUS {
        lean(&|| lazy_counters_and_forced_fires_on(cpu));
    }
}

// TRLC-LINKS: REQ-TC-1173
/// The listing checks of [`lean_calls_match_the_interpreter`] on `cpu`: no mark left, and the
/// quiet kernel of the hand-off program saves fewer registers in its frame.
fn lean_call_listing(cpu: Cpu) {
    let off = sir::clock::settings::with("SIR_CLOCK_LEAN_CALL", "0", || {
        modes_leave_asm(cpu, (&[3, 61], true))
    });
    let on = sir::clock::settings::with("SIR_CLOCK_LEAN_CALL", "1", || {
        modes_leave_asm(cpu, (&[3, 61], true))
    });
    assert!(
        !on.contains(" //@"),
        "{cpu:?}: a mark left in the listing\n{on}"
    );
    let saves = |asm: &str| {
        let frame = |t: &&String| t.contains(", I6) = ") || t.contains(", I12) = ");
        func_insts(asm, "_ckf_1q").iter().filter(frame).count()
    };
    assert!(
        saves(&on) < saves(&off),
        "{cpu:?}: the lean kernel saves as much\n{on}"
    );
}
