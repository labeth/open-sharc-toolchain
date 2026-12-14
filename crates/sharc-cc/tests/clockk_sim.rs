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
