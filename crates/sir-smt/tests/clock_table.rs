// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The mode-table form of a clocked loop's guard (`sir::clock`, docs/design/clocking.md
//! section 2.4) with its obligations decided by the proof ledger (`sir_smt::ledger`,
//! section 3.1; no solver is started): the guarded loop against the original through the
//! interpreter. `SIR_PROOFS=crates/sir-smt/proofs/obligations.sir SIR_PROOFS_UPDATE=1`
//! (absolute path) on this test records the obligations of these loops.

use sir::{Space, Val};
use std::cell::{Cell, RefCell};

/// `f` with the pass in its first form ([`sir::clock::Guard::plain`]), whatever the
/// settings' defaults are: these tests are about the stages they turn on themselves.
fn plain<T>(f: impl FnOnce() -> T) -> T {
    sir::clock::with_guard(sir::clock::Guard::plain(), f)
}

thread_local! {
    /// The test on this thread compiles locked against the committed ledger alone, whatever
    /// the environment says.
    static LOCKED: Cell<bool> = const { Cell::new(false) };
    /// The obligations asked on this thread, with the answer.
    static ASKED: RefCell<Vec<(sir::Function, bool)>> = const { RefCell::new(Vec::new()) };
}

/// The prover of these tests: the build's proof ledgers (`sir_smt::ledger::decide`), or the
/// committed one alone in a locked compile.
fn prover(f: &sir::Function) -> bool {
    let ok = if LOCKED.get() {
        let mut committed = sir_smt::ledger::Proofs {
            builtin: sir_smt::ledger::Ledger::builtin(),
            ..Default::default()
        };
        let mut no = |_: &sir::Function| -> bool { panic!("a locked compile starts no solver") };
        committed.decide(f, &mut no).discharged()
    } else {
        sir_smt::ledger::decide(f, 30_000).discharged()
    };
    ASKED.with_borrow_mut(|a| a.push((f.clone(), ok)));
    ok
}

/// A sample loop over an instance of 9 words: a one-pole filter `z` (word 1, coefficient
/// word 0) and an envelope `e` (word 2); a 0/1 mode word (word 3) with hysteresis, set when
/// `z < 0.5 * e` and cleared when `z > 0` (each latches into word 4); a 0/1 word `armed`
/// (word 6) cleared when `e > 2.0` (latching `z` into word 7) and set when `e` is below the
/// threshold word 5, which the loop never stores. The output is the two latches plus `z`.
const LOOP: &str = "global @d: dm 9
global @x: dm 64
global @y: dm 64
func @f(ptr.dm noalias 9, i32, ptr.dm, ptr.dm) export range %0 3 1 0 1 range %0 6 1 0 1 {
bb0(%0: ptr.dm, %1: i32, %2: ptr.dm, %3: ptr.dm):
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
  %11: ptr.dm = ptradd %0, %10
  %12: f32 = load %11
  %13: f32 = mul %9, %12
  %14: f32 = add %13, %8
  store %11, %14
  %15: i32 = const 2
  %16: ptr.dm = ptradd %0, %15
  %17: f32 = load %16
  %18: f32 = const 1065185444
  %19: f32 = mul %18, %17
  %20: f32 = abs %8
  %21: f32 = max %20, %19
  store %16, %21
  %22: i32 = const 3
  %23: ptr.dm = ptradd %0, %22
  %24: i32 = load %23
  %25: i32 = const 0
  %26: i1 = cmp.ne %24, %25
  %27: i1 = cmp.eq %24, %25
  %28: f32 = const 1056964608
  %29: f32 = mul %28, %21
  %30: i1 = cmp.lt %14, %29
  %31: f32 = const 0
  %32: i1 = cmp.gt %14, %31
  %33: i1 = and %27, %30
  %34: i1 = and %26, %32
  %35: i32 = select %33, %10, %24
  %36: i32 = select %34, %25, %35
  store %23, %36
  %37: i32 = const 4
  %38: ptr.dm = ptradd %0, %37
  %39: f32 = load %38
  %40: f32 = select %33, %14, %39
  %41: f32 = select %34, %21, %40
  store %38, %41
  %42: i32 = const 6
  %43: ptr.dm = ptradd %0, %42
  %44: i32 = load %43
  %45: i1 = cmp.ne %44, %25
  %46: i1 = cmp.eq %44, %25
  %47: f32 = const 1073741824
  %48: i1 = cmp.gt %21, %47
  %49: i32 = const 5
  %50: ptr.dm = ptradd %0, %49
  %51: f32 = load %50
  %52: i1 = cmp.lt %21, %51
  %53: i1 = and %45, %48
  %54: i1 = and %46, %52
  %55: i32 = select %53, %25, %44
  %56: i32 = select %54, %10, %55
  store %43, %56
  %57: i32 = const 7
  %58: ptr.dm = ptradd %0, %57
  %59: f32 = load %58
  %60: f32 = select %53, %14, %59
  store %58, %60
  %61: f32 = add %41, %60
  %62: f32 = add %61, %14
  %63: ptr.dm = ptradd %3, %5
  store %63, %62
  %64: i32 = add %5, %10
  br bb1(%64)
bb3():
  ret
}
";

/// [`LOOP`] with the mode word cleared at a rising zero crossing only: `z > 0` and the `z`
/// of the sample before (word 8) `<= 0`.
fn crossing() -> String {
    let test = "  %34: i1 = and %26, %32\n";
    let both = "  %65: i32 = const 8
  %66: ptr.dm = ptradd %0, %65
  %67: f32 = load %66
  %68: i1 = cmp.le %67, %31
  %69: i1 = and %32, %68
  %34: i1 = and %26, %69
";
    let step = "  %64: i32 = add %5, %10\n";
    assert!(LOOP.contains(test) && LOOP.contains(step));
    LOOP.replace(test, both)
        .replace(step, &format!("  store %66, %14\n{step}"))
}

/// [`LOOP`] parsed, and the same with `f` clocked (checked to verify) with [`prover`].
fn modules() -> (sir::Module, sir::Module) {
    modules_of(LOOP)
}

/// `text` parsed, and the same with `f` clocked (checked to verify) with [`prover`].
fn modules_of(text: &str) -> (sir::Module, sir::Module) {
    sir::clock::set_prover(prover);
    let m = sir::parse_module(text).unwrap();
    let mut c = m.clone();
    let f = c.funcs.iter_mut().find(|f| f.name == "f").unwrap();
    assert!(plain(|| sir::clock::clock_loops(f)), "the loop qualifies");
    sir::verify_module(&c).unwrap();
    (m, c)
}

/// Runs `f` twice for 32 samples of a seeded input scaled by `gain` (some samples NaN or
/// infinite when `wild`), from the given mode words; the instance and the output words.
fn run(m: &sir::Module, (seed, gain, wild): (u32, f32, bool), modes: (u32, u32)) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    let (d, x, y) = (
        it.addr_of("d").unwrap(),
        it.addr_of("x").unwrap(),
        it.addr_of("y").unwrap(),
    );
    let mut s = seed;
    for k in 0..64 {
        s = s.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let v = ((s >> 9) as f32 * (1.0 / 4_194_304.0) - 1.0) * gain;
        let bits = match (wild, s % 23) {
            (true, 0) => 0x7FC0_0000,
            (true, 1) => 0x7F80_0000,
            (true, 2) => 0,
            _ => v.to_bits(),
        };
        it.mem(Space::Dm).write(x + k, bits);
    }
    let init = [
        0.9f32.to_bits(),
        0,
        0,
        modes.0,
        0,
        0.25f32.to_bits(),
        modes.1,
        0,
        0,
    ];
    for (k, w) in init.iter().enumerate() {
        it.mem(Space::Dm).write(d + k as u32, *w);
    }
    for _ in 0..2 {
        let args = [Val::W(d), Val::i32(32), Val::W(x), Val::W(y)];
        it.call("f", &args).unwrap();
    }
    let mut out = it.read_global("d", 9).unwrap();
    out.extend(it.read_global("y", 64).unwrap());
    out
}

/// Seeds, gains from "no event ever" to "events all the time", wild samples, all modes.
fn cases() -> impl Iterator<Item = ((u32, f32, bool), (u32, u32))> {
    let gains = [0.0f32, 0.01, 0.3, 1.0, 8.0];
    (1..10u32).flat_map(move |seed| {
        gains.into_iter().flat_map(move |g| {
            [(0, 0), (0, 1), (1, 0), (1, 1)]
                .into_iter()
                .flat_map(move |m| [false, true].map(|w| ((seed * 7919, g, w), m)))
        })
    })
}

fn same(m: &sir::Module, c: &sir::Module) {
    for (input, modes) in cases() {
        assert_eq!(
            run(m, input, modes),
            run(c, input, modes),
            "{input:?} modes {modes:?}"
        );
    }
}

// TRLC-LINKS: REQ-TC-795, REQ-TC-796
/// The four compares become three difference tests (the hysteresis pair shares one) joined
/// by `min`, no mode word is tested in the loop, and the results are the original's.
#[test]
fn table_guard_matches_original() {
    let (m, c) = modules();
    let text = c.to_string();
    let f = c.funcs.iter().find(|f| f.name == "f").unwrap();
    let hot = f
        .blocks
        .iter()
        .find(|b| b.prob.is_some())
        .expect("a hot block");
    let count = |op: sir::Opcode| hot.insts.iter().filter(|i| i.op == op).count();
    assert_eq!(count(sir::Opcode::Min), 2, "three tests joined:\n{text}");
    assert_eq!(
        count(sir::Opcode::Cmp),
        1,
        "one compare in the hot block:\n{text}"
    );
    same(&m, &c);
}

// TRLC-LINKS: REQ-TC-796
/// A row with two compares (a zero crossing) is the maximum of two differences inside the
/// shared test, and the results are the original's (`SIR_CLOCK_PRUNE=0`; on, as by default,
/// [`a_compare_of_the_sample_before_is_pruned`]).
#[test]
fn rows_keep_every_compare() {
    let (m, c) = sir::clock::settings::with("SIR_CLOCK_PRUNE", "0", || modules_of(&crossing()));
    let text = c.to_string();
    let f = c.funcs.iter().find(|f| f.name == "f").unwrap();
    let hot = f
        .blocks
        .iter()
        .find(|b| b.prob.is_some())
        .expect("a hot block");
    let count = |op: sir::Opcode| hot.insts.iter().filter(|i| i.op == op).count();
    assert_eq!(
        count(sir::Opcode::Max),
        2,
        "the envelope and one test:\n{text}"
    );
    assert_eq!(
        count(sir::Opcode::Cmp),
        1,
        "one compare in the hot block:\n{text}"
    );
    same(&m, &c);
}

// TRLC-LINKS: REQ-TC-1040
/// With `SIR_CLOCK_PRUNE=1` the crossing's compare of the sample before (`z' <= 0`, word 8,
/// which the hot path stores `z` into) is dropped: the rest of the test is `z > 0` while
/// armed, so after a quiet hot iteration `z' <= 0` holds again. One maximum is left (the
/// envelope's), and the results are the original's.
#[test]
fn a_compare_of_the_sample_before_is_pruned() {
    let (m, c) = sir::clock::settings::with("SIR_CLOCK_PRUNE", "1", || modules_of(&crossing()));
    let text = c.to_string();
    let f = c.funcs.iter().find(|f| f.name == "f").unwrap();
    let hot = f
        .blocks
        .iter()
        .find(|b| b.prob.is_some())
        .expect("a hot block");
    let count = |op: sir::Opcode| hot.insts.iter().filter(|i| i.op == op).count();
    assert_eq!(count(sir::Opcode::Max), 1, "the envelope only:\n{text}");
    same(&m, &c);
}

// TRLC-LINKS: REQ-TC-1040
/// A compare of the sample before that a quiet iteration does not imply stays: with
/// `z' >= 0` in the crossing row, a negative `z` (the rest quiet) leaves `z' >= 0` false,
/// so the prune obligation is not discharged and the test keeps both differences.
#[test]
fn a_compare_the_iteration_does_not_imply_stays() {
    let text = crossing().replace("%68: i1 = cmp.le %67, %31", "%68: i1 = cmp.ge %67, %31");
    let (m, c) = sir::clock::settings::with("SIR_CLOCK_PRUNE", "1", || modules_of(&text));
    let out = c.to_string();
    let f = c.funcs.iter().find(|f| f.name == "f").unwrap();
    let hot = f.blocks.iter().find(|b| b.prob.is_some());
    let count = |op: sir::Opcode| hot.map_or(0, |b| b.insts.iter().filter(|i| i.op == op).count());
    assert_ne!(count(sir::Opcode::Max), 1, "not pruned:\n{out}");
    same(&m, &c);
}

// TRLC-LINKS: REQ-TC-796
/// A coefficient with the wrong sign is refused: its obligation is in no ledger (that pair
/// keeps its rows, the results are still the original's), and the solvers, when installed,
/// find arguments that violate it.
#[test]
fn wrong_coefficient_is_refused() {
    let (m, good) = modules();
    ASKED.with_borrow_mut(Vec::clear);
    sir::opt::inject::set("clock_bad_coef", true);
    let (_, c) = modules();
    sir::opt::inject::set("clock_bad_coef", false);
    assert_ne!(good, c, "the shared test is not used");
    same(&m, &c);
    let refused: Vec<sir::Function> =
        ASKED.with_borrow(|a| a.iter().filter(|x| !x.1).map(|x| x.0.clone()).collect());
    assert!(!refused.is_empty());
    if !sir_smt::solver::available() {
        eprintln!("no solver: the refused obligations were not checked for a violation");
        return;
    }
    let sat = |f: &sir::Function| {
        matches!(
            sir_smt::oblige::check(f, 30_000),
            sir_smt::solver::Answer::Sat(_)
        )
    };
    assert!(
        refused.iter().any(sat),
        "a wrong coefficient has a violation"
    );
}

// TRLC-LINKS: REQ-TC-797
/// An obligation that no ledger holds is not discharged and no solver is asked: the loop
/// with another hysteresis constant (nothing records its obligations) keeps exact rows for
/// that pair, uses the recorded tests of the other compares, and gives the original's
/// results.
#[test]
fn missing_entry_keeps_the_rows() {
    let half = "%28: f32 = const 1056964608";
    assert!(LOOP.contains(half));
    let text = LOOP.replace(half, "%28: f32 = const 1061158912");
    ASKED.with_borrow_mut(Vec::clear);
    LOCKED.set(true);
    let (m, c) = modules_of(&text);
    LOCKED.set(false);
    assert!(ASKED.with_borrow(|a| a.iter().any(|x| !x.1)), "missing");
    let f = c.funcs.iter().find(|f| f.name == "f").unwrap();
    let hot = f
        .blocks
        .iter()
        .find(|b| b.prob.is_some())
        .expect("a hot block");
    let count = |op: sir::Opcode| hot.insts.iter().filter(|i| i.op == op).count();
    assert_eq!(count(sir::Opcode::Min), 1, "two tests joined:\n{c}");
    assert!(count(sir::Opcode::Cmp) > 1, "exact rows:\n{c}");
    same(&m, &c);
}

/// One band of [`bands`]: `@k` is the band's value `k`, `#w` its word `w`, `SUM` the sum of
/// the latches so far (the band's is `@32`).
const BAND: &str = "  @0: i32 = const #0
  @1: ptr.dm = ptradd %0, @0
  @2: f32 = load @1
  @3: i32 = const #1
  @4: ptr.dm = ptradd %0, @3
  @5: f32 = load @4
  @6: f32 = mul @2, @5
  @7: f32 = add @6, %8
  store @4, @7
  @8: i32 = const #2
  @9: ptr.dm = ptradd %0, @8
  @10: f32 = load @9
  @11: f32 = const 1065185444
  @12: f32 = mul @11, @10
  @13: f32 = max %12, @12
  store @9, @13
  @14: i32 = const #3
  @15: ptr.dm = ptradd %0, @14
  @16: i32 = load @15
  @17: i1 = cmp.ne @16, %10
  @18: i1 = cmp.eq @16, %10
  @19: f32 = const 1056964608
  @20: f32 = mul @19, @13
  @21: i1 = cmp.lt @7, @20
  @22: i1 = cmp.gt @7, %11
  @23: i1 = and @18, @21
  @24: i1 = and @17, @22
  @25: i32 = select @23, %9, @16
  @26: i32 = select @24, %10, @25
  store @15, @26
  @27: i32 = const #4
  @28: ptr.dm = ptradd %0, @27
  @29: f32 = load @28
  @30: f32 = select @23, @7, @29
  @31: f32 = select @24, @13, @30
  store @28, @31
  @32: f32 = add SUM, @31
";

/// [`BAND`] for band `b` of `n`: values from `20 + 40 * b`; word `w` of the band is word
/// `w * n + b` of the instance (the bands' words interleaved, so the words of two bands
/// that pair are neighbours).
fn band(b: usize, n: usize) -> String {
    let sum = if b == 0 {
        "%11".to_string()
    } else {
        format!("%{}", 40 * b + 12)
    };
    let mut t = BAND.replace("SUM", &sum);
    for k in (0..=32).rev() {
        t = t.replace(&format!("@{k}"), &format!("%{}", 20 + 40 * b + k));
    }
    for w in 0..5 {
        t = t.replace(&format!("#{w}"), &(w * n + b).to_string());
    }
    t
}

/// A loop over `n` bands of five words each (interleaved, see [`band`]): per band a one-pole filter
/// of the input (coefficient word 0, state word 1), an envelope of the input (word 2), and
/// a 0/1 mode word (word 3) with hysteresis, set when `z < 0.5 * e` and cleared when
/// `z > 0`, each latching into word 4. The output is the sum of the latches.
fn bands(n: usize) -> String {
    let ranges: String = (0..n)
        .map(|b| format!(" range %0 {} 1 0 1", 3 * n + b))
        .collect();
    let head = format!(
        "global @d: dm {0}\nglobal @x: dm 64\nglobal @y: dm 64\n\
         func @f(ptr.dm noalias {0}, i32, ptr.dm, ptr.dm) export{ranges} {{\n\
         bb0(%0: ptr.dm, %1: i32, %2: ptr.dm, %3: ptr.dm):\n  %4: i32 = const 0\n  br bb1(%4)\n\
         bb1(%5: i32):\n  %6: i1 = cmp.lt %5, %1\n  cbr %6, bb2(), bb3()\nbb2():\n\
         \x20 %7: ptr.dm = ptradd %2, %5\n  %8: f32 = load %7\n  %9: i32 = const 1\n\
         \x20 %10: i32 = const 0\n  %11: f32 = const 0\n  %12: f32 = abs %8\n",
        5 * n
    );
    let body: String = (0..n).map(|b| band(b, n)).collect();
    let tail = format!(
        "  %13: ptr.dm = ptradd %3, %5\n  store %13, %{}\n  %14: i32 = add %5, %9\n\
         \x20 br bb1(%14)\nbb3():\n  ret\n}}\n",
        40 * n + 12
    );
    head + &body + &tail
}

// TRLC-LINKS: REQ-TC-798, REQ-TC-830
/// The difference tests ride their lanes: with three bands the tests of two bands are one
/// class and one pair (lane x and lane y of one register), the third band's test is in
/// both lanes, and the fold over them is discharged by the ledger.
#[test]
fn tests_ride_their_lanes() {
    sir::clock::set_prover(prover);
    let m = sir::parse_module(&bands(3)).unwrap();
    sir::verify_module(&m).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    let reports = plain(|| sir::clock::lane_reports(f));
    let [r] = reports.as_slice() else {
        panic!("one clocked loop: {reports:?}");
    };
    let fold = r.fold.clone().expect("a discharged fold");
    assert_eq!((fold.x.len(), fold.y.len()), (2, 2), "{r:?}");
    assert_ne!(fold.x[0], fold.y[0], "a pair of tests: {r:?}");
    assert_eq!(fold.x[1], fold.y[1], "the odd band's test: {r:?}");
    let near = [(3, 4), (6, 7)];
    assert!(near.iter().all(|p| r.neighbours.contains(p)), "{r:?}");
}

// TRLC-LINKS: REQ-TC-830
/// The fold needs its integer last step. With the flags of a float minimum read as "above
/// zero" (here: the float word of an unfolded difference taken as an integer) a positive
/// denormal counts as quiet, and the solvers, when installed, find it.
#[test]
fn fold_without_minimum_is_refused() {
    let fold = sir::clock::Fold {
        x: vec![0, 2],
        y: vec![1, 2],
    };
    assert!(
        sir::clock::fold_obligation(&fold, 4).is_none(),
        "test 3 left out"
    );
    let good = sir::clock::fold_obligation(&fold, 3).expect("a fold of three tests");
    assert!(sir_smt::ledger::decide(&good, 60_000).discharged());
    let raw = "func @obligation(f32) -> i1 {
bb0(%0: f32):
  %1: i32 = bitcast %0
  %2: i32 = const 0
  %3: i1 = cmp.gt %1, %2
  %4: f32 = const 0
  %5: i1 = cmp.gt %0, %4
  %6: i1 = not %5
  %7: i1 = and %3, %6
  ret %7
}
";
    let raw = sir::parse_module(raw).unwrap().funcs.remove(0);
    if sir_smt::solver::available() {
        assert!(!sir_smt::oblige::discharged(&raw, 60_000));
    }
}

/// The kernel description of [`bands`]`(3)`.
fn description() -> sir::clock::KernelDesc {
    sir::clock::set_prover(prover);
    let m = sir::parse_module(&bands(3)).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    let opt = sir::clock::KernelOptions {
        name: "f_hot".into(),
        routine: "_f_cold".into(),
        fire: false,
        old: None,
        rest: None,
        record: false,
        buses: sir::clock::Buses::Dm,
    };
    let mut ds = plain(|| sir::clock::kernel_descs(f, &opt));
    assert_eq!(ds.len(), 1, "one clocked loop");
    ds.remove(0).expect("a description")
}

// TRLC-LINKS: REQ-TC-831
/// The description of three interleaved bands: two bands are a lane pair on neighbouring
/// instance words (pair loads and stores), the third is a single unit (broadcast loads,
/// one-lane stores); constants and never-stored words are table entries with a reference
/// per lane; the guard is an exit guard on the fold with its integer join, before every
/// store, naming the table entries the exact iteration may change. The engine parses and
/// checks it.
#[test]
fn bands_have_a_kernel_description() {
    use sir::clock::Ref;
    let d = description();
    let t = &d.ksd;
    let line = |s: &str| t.lines().any(|l| l.ends_with(s));
    assert!(line("load INST@3") && line("load INST@5 bcast"), "{t}");
    let find = |s: &str| t.lines().find(|l| l.starts_with(s));
    let store = |s: &str| find(s).unwrap_or_else(|| panic!("{s}: {t}"));
    assert!(store("store INST@5 ").ends_with(" lane=x"), "{t}");
    assert!(!store("store INST@3 ").contains("lane="), "{t}");
    let words = |e: &(String, Ref, Ref)| (&e.1, &e.2) == (&Ref::Word(0), &Ref::Word(1));
    let coefs =
        |e: &(String, Ref, Ref)| matches!((&e.1, &e.2), (Ref::Coef(a), Ref::Coef(b)) if a != b);
    assert!(
        d.table.iter().any(words) && d.table.iter().any(coefs),
        "{:?}",
        d.table
    );
    let at = |s: &str| {
        t.lines()
            .position(|l| l.starts_with(s))
            .unwrap_or(usize::MAX)
    };
    assert!(
        at("g = imin ") < at("guard exit _f_cold if le on g writes TAB."),
        "{t}"
    );
    assert!(at("guard exit") < at("store "), "{t}");
    assert_eq!(
        d.pointers.len(),
        3,
        "instance, input, output: {:?}",
        d.pointers
    );
    let parsed = sharc_ksyn::ksd::parse(t);
    assert!(parsed.is_ok(), "{:?}\n{t}", parsed.err());
}

// TRLC-LINKS: REQ-TC-835
/// "A then C is the exact iteration": with nothing computed ahead, and with a part ahead
/// that stores words only their own equations read as the iteration found them (a filter
/// state, an envelope), both sides are the same equations. A part ahead that stores a mode
/// word early is refused: the latch reads the word as the iteration found it, so the
/// obligation is a real one, it is in no ledger, and the solvers, when installed, find
/// the counterexample.
#[test]
fn a_part_ahead_is_exact_or_refused() {
    let m = sir::parse_module(&bands(3)).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    assert_eq!(sir::clock::split_obligations(f, &[]), vec![None]);
    assert_eq!(sir::clock::split_obligations(f, &[3, 6]), vec![None]);
    let mut early = sir::clock::split_obligations(f, &[9]);
    let ob = early.pop().flatten().expect("an obligation");
    sir::verify_module(&sir::Module {
        funcs: vec![ob.clone()],
        ..Default::default()
    })
    .unwrap_or_else(|e| panic!("{e:?}\n{ob}"));
    assert!(!sir_smt::ledger::decide(&ob, 60_000).discharged(), "{ob}");
    if sir_smt::solver::available() {
        assert!(!sir_smt::oblige::discharged(&ob, 60_000), "{ob}");
    }
}

/// A sample loop over an instance of 6 words: an envelope `e` (word 0), the sample before
/// (word 3), and two 0/1 mode words. `on` (word 1) is set when `e > 2.0` and cleared at a
/// rising zero crossing of the input (`x > 0` and the sample before `<= 0`); while it is
/// set and `e > 1.0`, the sample is latched into word 2. `m` (word 4) is cleared when
/// `e > 3.0`, latching the sample into word 5, and set when `e < 0.5`.
const LEVELS: &str = "global @d: dm 6
global @x: dm 64
global @y: dm 64
func @f(ptr.dm noalias 6, i32, ptr.dm, ptr.dm) export range %0 1 1 0 1 range %0 4 1 0 1 {
bb0(%0: ptr.dm, %1: i32, %2: ptr.dm, %3: ptr.dm):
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
}
";

// TRLC-LINKS: REQ-TC-864
/// With the rows of an active mode forced, only the levels are: the row of the crossing
/// (its compares cannot hold in two iterations in a row) and the row that clears its own
/// mode word (the mode cannot) are edges and keep their difference tests; the latch, whose
/// condition holds for as long as the mode and the envelope last, is the one forced row.
/// Without the proofs every row of an active mode is a level.
#[test]
fn only_levels_are_forced() {
    sir::clock::set_prover(prover);
    let m = sir::parse_module(LEVELS).unwrap();
    sir::verify_module(&m).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    ASKED.with_borrow_mut(|a| a.clear());
    // The unpruned table (`SIR_CLOCK_PRUNE=0`): pruning asks its own obligations, which this
    // test does not count.
    let reports = sir::clock::settings::with("SIR_CLOCK_PRUNE", "0", || {
        plain(|| sir::clock::forced_reports(f))
    });
    let [(tests, forced)] = reports.as_slice() else {
        panic!("one clocked loop: {reports:?}");
    };
    // The one refusal is the latch's edge question (asked once per process: another test
    // of this file may have asked it before).
    let refused = ASKED.with_borrow(|a| a.iter().filter(|(_, ok)| !ok).count());
    assert!(refused <= 1, "refused {refused}");
    assert_eq!(*forced, 1, "tests {tests}");
    assert!(*tests >= 2, "the edges keep their tests: {tests}");
}

/// Runs `f` of a [`LEVELS`] module twice for 32 samples of a seeded input scaled by `gain`
/// (some samples NaN, infinite or zero when `wild`) from the given mode words; the instance
/// and the output words.
fn run_levels(
    m: &sir::Module,
    (seed, gain, wild): (u32, f32, bool),
    (modes, more): ((u32, u32), &[u32]),
) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    let addr = |it: &sir::Interp, n: &str| it.addr_of(n).unwrap();
    let (d, x, y) = (addr(&it, "d"), addr(&it, "x"), addr(&it, "y"));
    let mut s = seed;
    for k in 0..64 {
        s = s.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let v = ((s >> 9) as f32 * (1.0 / 4_194_304.0) - 1.0) * gain;
        let bits = match (wild, s % 23) {
            (true, 0) => 0x7FC0_0000,
            (true, 1) => 0x7F80_0000,
            (true, 2) => 0,
            _ => v.to_bits(),
        };
        it.mem(Space::Dm).write(x + k, bits);
    }
    let words = [0, modes.0, 0, 0, modes.1, 0]
        .into_iter()
        .chain(more.iter().copied());
    for (k, w) in words.enumerate() {
        it.mem(Space::Dm).write(d + k as u32, w);
    }
    for _ in 0..2 {
        let args = [Val::W(d), Val::i32(32), Val::W(x), Val::W(y)];
        it.call("f", &args).unwrap();
    }
    let mut out = it.read_global("d", 6 + more.len() as u32).unwrap();
    out.extend(it.read_global("y", 64).unwrap());
    out
}

// TRLC-LINKS: REQ-TC-867
/// With the levels frozen no row of [`LEVELS`] is forced: the latch's select chooses by a
/// carried word, computed at the edges from the mode word and a guess of `e > 1.0`, and
/// the guard has a flip test for that compare. The flip test is proved for a free guess;
/// the clocked loop gives the original's results from every mode, for inputs from silence
/// to events on every sample.
#[test]
fn levels_are_frozen() {
    sir::clock::set_prover(prover);
    let m = sir::parse_module(LEVELS).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    let reports = plain(|| sir::clock::frozen_reports(f));
    let [(tests, forced, words)] = reports.as_slice() else {
        panic!("one clocked loop: {reports:?}");
    };
    assert_eq!(
        *forced, 0,
        "no row is forced (tests {tests}, words {words})"
    );
    assert!(*words >= 1 && *tests >= 3, "tests {tests}, words {words}");
    let mut c = m.clone();
    let how = sir::clock::Guard {
        force: Some(true),
        freeze: Some(true),
        record: None,
        pm: None,
        ..sir::clock::Guard::plain()
    };
    let cf = c.funcs.iter_mut().find(|f| f.name == "f").unwrap();
    assert!(sir::clock::clock_loops_as(cf, how), "the loop qualifies");
    sir::verify_module(&c).unwrap_or_else(|e| panic!("{e:?}\n{c}"));
    for (input, modes) in cases() {
        let (a, b) = (
            run_levels(&m, input, (modes, &[])),
            run_levels(&c, input, (modes, &[])),
        );
        assert_eq!(a, b, "{input:?} modes {modes:?}");
    }
}

// TRLC-LINKS: REQ-TC-865
/// A call guard stands after the hot stores, but its tests read their words as the
/// iteration found them: in the description of [`LEVELS`] the crossing's test reads the
/// sample before (word 3), which the hot iteration stores and nothing else of the hot path
/// reads. Every load of the description stands before every store.
#[test]
fn a_test_loads_before_the_stores() {
    sir::clock::set_prover(prover);
    let m = sir::parse_module(LEVELS).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    let opt = sir::clock::KernelOptions {
        name: "f_hot".into(),
        routine: "_f_cold".into(),
        fire: false,
        old: Some(Vec::new()),
        rest: None,
        record: false,
        buses: sir::clock::Buses::Dm,
    };
    let mut ds = plain(|| sir::clock::kernel_descs(f, &opt));
    assert_eq!(ds.len(), 1, "one clocked loop");
    let d = ds.remove(0).expect("a description");
    let t = &d.ksd;
    let at = |what: &str| -> Vec<usize> {
        let hit = t.lines().enumerate().filter(|(_, l)| l.contains(what));
        hit.map(|(k, _)| k).collect()
    };
    let first_store = *at("store ").first().expect("a store");
    assert!(
        !at("= load INST@3").is_empty(),
        "the test reads word 3: {t}"
    );
    let late = at("= load ").into_iter().filter(|k| *k > first_store);
    assert_eq!(late.count(), 0, "loads after a store:\n{t}");
    let guard = *at("guard call ").first().expect("a call guard");
    assert!(guard > first_store, "the call stands after the stores: {t}");
}

/// [`LEVELS`] with a frozen latch whose other arm changes at edges only: word 6 takes word 7
/// (which the loop never stores) under the level condition of word 2's latch, and the
/// output adds `min(4.0, max(word 8, word 6))`, an operation of words that change at edges
/// only (word 8 is never stored either).
fn latch_module() -> sir::Module {
    let latch = "  %70: i32 = const 6
  %71: ptr.dm = ptradd %0, %70
  %72: f32 = load %71
  %73: i32 = const 7
  %74: ptr.dm = ptradd %0, %73
  %75: f32 = load %74
  %76: f32 = select %38, %75, %72
  store %71, %76
  %77: i32 = const 8
  %78: ptr.dm = ptradd %0, %77
  %79: f32 = load %78
  %80: f32 = max %79, %76
  %81: f32 = const 1082130432
  %82: f32 = min %81, %80
  %83: f32 = add %58, %82
  %59: ptr.dm = ptradd %3, %5
  store %59, %83
";
    let t = LEVELS
        .replace("global @d: dm 6", "global @d: dm 9")
        .replace("ptr.dm noalias 6", "ptr.dm noalias 9")
        .replace("  %59: ptr.dm = ptradd %3, %5\n  store %59, %58\n", latch);
    sir::parse_module(&t).unwrap_or_else(|e| panic!("{e}"))
}

/// The words 6, 7 and 8 of [`latch_module`] before the first call: the latch, its arm and
/// the floor of the output's clamp.
const LATCH_WORDS: [u32; 3] = [0x3F00_0000, 0x3F40_0000, 0x3E80_0000];

// TRLC-LINKS: REQ-TC-933, REQ-TC-934
/// With hoisting (docs/design/clocking.md 4.19) the frozen latch of [`latch_module`] is a
/// carried word and the output's clamp of edge values another: the kernel description does
/// not load word 6 and has a select and two operations fewer, and the clocked loop
/// gives the original's results from every mode, for inputs from silence to events on every
/// sample (NaN, infinite and zero samples among them). Without hoisting both are computed
/// on every iteration.
#[test]
fn frozen_latches_are_carried_words() {
    sir::clock::set_prover(prover);
    let m = latch_module();
    sir::verify_module(&m).unwrap();
    let how = |hoist: bool| sir::clock::Guard {
        force: Some(true),
        freeze: Some(true),
        hoist: Some(hoist),
        ..sir::clock::Guard::plain()
    };
    let opt = sir::clock::KernelOptions {
        name: "f_hot".into(),
        routine: "_f_cold".into(),
        fire: false,
        old: None,
        rest: None,
        record: false,
        buses: sir::clock::Buses::Dm,
    };
    let desc = |hoist: bool| {
        let f = m.func("f").unwrap();
        let mut ds = sir::clock::kernel_descs_as(f, &opt, how(hoist));
        assert_eq!(ds.len(), 1, "one clocked loop");
        ds.remove(0).expect("a description")
    };
    let (plain, hoisted) = (desc(false), desc(true));
    let count = |d: &sir::clock::KernelDesc, what: &str| d.ksd.matches(what).count();
    assert_eq!(count(&plain, "load INST@6"), 1, "{}", plain.ksd);
    assert_eq!(count(&hoisted, "load INST@6"), 0, "{}", hoisted.ksd);
    assert_eq!(
        count(&hoisted, "store INST@6"),
        1,
        "the latch is stored: {}",
        hoisted.ksd
    );
    let sel = |d: &sir::clock::KernelDesc| count(d, "sel.");
    assert_eq!(sel(&hoisted) + 1, sel(&plain), "{}", hoisted.ksd);
    assert!(
        hoisted.ops + 3 <= plain.ops,
        "{} {}",
        hoisted.ops,
        plain.ops
    );
    let mut c = m.clone();
    let cf = c.funcs.iter_mut().find(|f| f.name == "f").unwrap();
    assert!(
        sir::clock::clock_loops_as(cf, how(true)),
        "the loop qualifies"
    );
    sir::verify_module(&c).unwrap_or_else(|e| panic!("{e:?}\n{c}"));
    for (input, modes) in cases() {
        let a = run_levels(&m, input, (modes, &LATCH_WORDS));
        let b = run_levels(&c, input, (modes, &LATCH_WORDS));
        assert_eq!(a, b, "{input:?} modes {modes:?}");
    }
}

// TRLC-LINKS: REQ-TC-936
/// A call guard keeps the words its routine needs as the iteration found them. In
/// [`latch_module`] the crossing's test loads word 3 (the sample before), which the routine
/// needs too: with hoisting the guard keeps the test's load of it, without it the
/// description loads the word a second time.
#[test]
fn a_kept_word_is_loaded_once() {
    sir::clock::set_prover(prover);
    let m = latch_module();
    let f = m.func("f").unwrap();
    let opt = sir::clock::KernelOptions {
        name: "f_hot".into(),
        routine: "_f_cold".into(),
        fire: false,
        old: Some(vec![3]),
        rest: None,
        record: false,
        buses: sir::clock::Buses::Dm,
    };
    let loads = |hoist: bool| {
        let how = sir::clock::Guard {
            force: Some(true),
            freeze: Some(true),
            hoist: Some(hoist),
            ..sir::clock::Guard::plain()
        };
        let mut ds = sir::clock::kernel_descs_as(f, &opt, how);
        let d = ds.remove(0).expect("a description");
        assert!(d.ksd.contains(" keep "), "{}", d.ksd);
        d.ksd.matches("= load INST@3").count()
    };
    assert_eq!(loads(false), 2, "without hoisting the word is loaded again");
    assert_eq!(loads(true), 1, "the kept word is the test's load");
}

/// [`LEVELS`] with an `i32` counter (word 6, reset on the rising zero crossing `%27`), a
/// held `f32` threshold (word 7, updated to the envelope on `%27`), and a frozen latch
/// (word 8) gated by `on && float(counter) < threshold` added to the output.
fn counter_module() -> sir::Module {
    let counter = "  %70: i32 = const 6
  %71: ptr.dm = ptradd %0, %70
  %72: i32 = load %71
  %73: i32 = add %72, %10
  %74: i32 = conv %27
  %75: i32 = sub %10, %74
  %76: i32 = mul %75, %73
  store %71, %76
  %77: i32 = const 7
  %78: ptr.dm = ptradd %0, %77
  %79: f32 = load %78
  %80: f32 = select %27, %15, %79
  store %78, %80
  %81: f32 = conv %76
  %82: i1 = cmp.lt %81, %80
  %83: i1 = and %21, %82
  %84: i32 = const 8
  %85: ptr.dm = ptradd %0, %84
  %86: f32 = load %85
  %87: f32 = select %83, %8, %86
  store %85, %87
  %88: f32 = add %58, %87
  %59: ptr.dm = ptradd %3, %5
  store %59, %88
";
    let t = LEVELS
        .replace("global @d: dm 6", "global @d: dm 9")
        .replace("ptr.dm noalias 6", "ptr.dm noalias 9")
        .replace("  %59: ptr.dm = ptradd %3, %5\n  store %59, %58\n", counter);
    sir::parse_module(&t).unwrap_or_else(|e| panic!("{e}"))
}

/// Checks `c_on` and `c_off` of [`counter_module`] against original `m` across [`cases`]
/// and boundary counter/threshold initial states (NaN, infinities, negative, `±2^24`, wrap).
fn check_counter_runs(m: &sir::Module, c_off: &sir::Module, c_on: &sir::Module) {
    let init = [0u32, 5.5f32.to_bits(), 0];
    for (input, modes) in cases() {
        let orig = run_levels(m, input, (modes, &init));
        assert_eq!(
            orig,
            run_levels(c_off, input, (modes, &init)),
            "off {input:?} {modes:?}"
        );
        assert_eq!(
            orig,
            run_levels(c_on, input, (modes, &init)),
            "on {input:?} {modes:?}"
        );
    }
    let edges = [
        [0u32, 0x7FC0_0000, 0],                   // NaN threshold
        [0u32, 0x7F80_0000, 0],                   // +inf threshold
        [0u32, 0xFF80_0000, 0],                   // -inf threshold
        [(-5i32) as u32, (-2.5f32).to_bits(), 0], // negative counter and fractional threshold
        [0u32, 0x8000_0000, 0],                   // -0.0 threshold
        [0x00FF_FFFE, 0x4B80_0000, 0],            // near +2^24 boundary
        [0x7FFF_FFFE, 5.0f32.to_bits(), 0],       // near i32::MAX wrap boundary
        [0x8000_0000, 5.0f32.to_bits(), 0],       // i32::MIN counter
    ];
    for extra in edges {
        for modes in [(0, 0), (1, 0), (1, 1)] {
            let input = (7919, 0.3, false);
            let orig = run_levels(m, input, (modes, &extra));
            assert_eq!(
                orig,
                run_levels(c_on, input, (modes, &extra)),
                "{extra:?} {modes:?}"
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-935
/// With counter deadlines enabled (`SIR_CLOCK_DEADLINE=1`), the counter compare inside a
/// frozen level in [`counter_module`] drops its float flip test (`floatby`) and adds the
/// integer `isub`/`imin` deadline step to the fold; with the switch off, the `floatby`
/// flip test stays and no deadline step is emitted. Both clocked forms match the original
/// loop in the interpreter for all [`cases`] (including NaN and infinite inputs) and
/// boundary counter/threshold initial states.
#[test]
fn counter_deadlines_replace_flip_tests() {
    sir::clock::set_prover(prover);
    let m = counter_module();
    sir::verify_module(&m).unwrap();
    let how = |deadline: bool| sir::clock::Guard {
        force: Some(true),
        freeze: Some(true),
        deadline: Some(deadline),
        ..sir::clock::Guard::plain()
    };
    let opt = sir::clock::KernelOptions {
        name: "f_hot".into(),
        routine: "_f_cold".into(),
        fire: false,
        old: None,
        rest: None,
        record: false,
        buses: sir::clock::Buses::Dm,
    };
    let desc = |deadline: bool| {
        let mut ds = sir::clock::kernel_descs_as(m.func("f").unwrap(), &opt, how(deadline));
        assert_eq!(ds.len(), 1, "one clocked loop");
        ds.remove(0).expect("a description")
    };
    let (off, on) = (desc(false), desc(true));
    deadline_replaces_floatby(&off.ksd, &on.ksd);
    let parsed = sharc_ksyn::ksd::parse(&on.ksd);
    assert!(parsed.is_ok(), "{:?}\n{}", parsed.err(), on.ksd);
    let clock = |deadline: bool| {
        let mut c = m.clone();
        let cf = c.funcs.iter_mut().find(|f| f.name == "f").unwrap();
        assert!(
            sir::clock::clock_loops_as(cf, how(deadline)),
            "the loop qualifies"
        );
        sir::verify_module(&c).unwrap_or_else(|e| panic!("{e:?}\n{c}"));
        c
    };
    check_counter_runs(&m, &clock(false), &clock(true));
}

/// The description without counter deadlines (`off`) converts the counter and has no
/// deadline step; the one with them (`on`) has the deadline step and no conversion.
fn deadline_replaces_floatby(off: &str, on: &str) {
    assert!(off.contains("floatby "), "switch off keeps floatby:\n{off}");
    assert!(
        !off.contains("dl = isub "),
        "switch off has no deadline:\n{off}"
    );
    assert!(!on.contains("floatby "), "deadline drops floatby:\n{on}");
    assert!(on.contains("dl = isub "), "deadline adds isub:\n{on}");
    assert!(on.contains("md = imin "), "deadline adds imin:\n{on}");
}

// TRLC-LINKS: REQ-TC-937
/// Guard settings for lazy-counter and lazy-latch tests with `lazy` set as requested.
fn lazy_guard(lazy: Option<bool>) -> sir::clock::Guard {
    sir::clock::Guard {
        force: Some(true),
        freeze: Some(true),
        hoist: Some(true),
        deadline: Some(true),
        lazy,
        ..sir::clock::Guard::plain()
    }
}

// TRLC-LINKS: REQ-TC-937
/// Kernel description options shared by [`lazy_counters_and_latches_match_original`].
fn lazy_kernel_opts() -> sir::clock::KernelOptions {
    sir::clock::KernelOptions {
        name: "f_hot".into(),
        routine: "_f_cold".into(),
        fire: false,
        old: None,
        rest: None,
        record: false,
        buses: sir::clock::Buses::Dm,
    }
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-939
/// Checks that `ksd` matches every `(needle, want_present, msg)` expectation and parses.
fn assert_ksd_shape(ksd: &str, checks: &[(&str, bool, &str)]) {
    for &(needle, want, msg) in checks {
        assert_eq!(ksd.contains(needle), want, "{msg}:\n{ksd}");
    }
    let parsed = sharc_ksyn::ksd::parse(ksd);
    assert!(parsed.is_ok(), "{:?}\n{ksd}", parsed.err());
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-938
/// Clocks `m`'s function `f` with `lazy` and verifies the resulting SIR module.
fn clock_lazy_module(m: &sir::Module, lazy: bool) -> sir::Module {
    let mut c = m.clone();
    let cf = c.funcs.iter_mut().find(|f| f.name == "f").unwrap();
    assert!(
        sir::clock::clock_loops_as(cf, lazy_guard(Some(lazy))),
        "the loop qualifies"
    );
    sir::verify_module(&c).unwrap_or_else(|e| panic!("{e:?}\n{c}"));
    c
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-938, REQ-TC-939
/// Checks lazy frozen-latch description (`elapsed`, no hot `INST@6` store) and interpreter
/// equivalence on [`latch_module`].
fn check_lazy_latch(opt: &sir::clock::KernelOptions) {
    let lm = latch_module();
    let ld_off = sir::clock::kernel_descs_as(lm.func("f").unwrap(), opt, lazy_guard(Some(false)))
        .remove(0)
        .expect("a description");
    let ld_on = sir::clock::kernel_descs_as(lm.func("f").unwrap(), opt, lazy_guard(Some(true)))
        .remove(0)
        .expect("a description");
    assert_ksd_shape(
        &ld_off.ksd,
        &[("store INST@6", true, "off keeps latch store")],
    );
    assert_ksd_shape(
        &ld_on.ksd,
        &[
            ("INST@6", false, "lazy drops latch store"),
            (" elapsed", true, "lazy declares elapsed"),
        ],
    );
    let lc = clock_lazy_module(&lm, true);
    for (input, modes) in cases() {
        let a = run_levels(&lm, input, (modes, &LATCH_WORDS));
        let b = run_levels(&lc, input, (modes, &LATCH_WORDS));
        assert_eq!(a, b, "latch {input:?} modes {modes:?}");
    }
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-938, REQ-TC-939
/// With lazy counters on, [`counter_module`] drops the counter's hot load/add/store
/// (`INST@6`), drops the frozen latch's hot store (`INST@8`), and moves the counter
/// deadline out of the fold into a `budget TAB.tN` clause on `guard`; the clocked loop
/// matches the original bit-for-bit across all [`cases`] and boundary states, and `lazy:
/// None` produces the descriptions of the setting's value (`SIR_CLOCK_LAZY`, on by default).
#[test]
fn lazy_counters_and_latches_match_original() {
    sir::clock::set_prover(prover);
    let m = counter_module();
    sir::verify_module(&m).unwrap();
    let opt = lazy_kernel_opts();
    let desc = |lazy: Option<bool>| {
        let mut ds = sir::clock::kernel_descs_as(m.func("f").unwrap(), &opt, lazy_guard(lazy));
        assert_eq!(ds.len(), 1, "one clocked loop");
        ds.remove(0).expect("a description")
    };
    let (d_none, d_off, d_on) = (desc(None), desc(Some(false)), desc(Some(true)));
    let d_setting = match sir::clock::settings::on("SIR_CLOCK_LAZY") {
        true => &d_on,
        false => &d_off,
    };
    assert_eq!(
        d_none.ksd, d_setting.ksd,
        "None is the setting's value (on by default)"
    );
    assert!(!d_off.has_elapsed && d_on.has_elapsed);
    assert_ksd_shape(
        &d_off.ksd,
        &[
            ("INST@6", true, "off keeps counter"),
            ("dl = isub ", true, "off keeps deadline"),
        ],
    );
    assert_ksd_shape(
        &d_on.ksd,
        &[
            ("INST@6", false, "lazy drops counter"),
            ("dl = isub ", false, "lazy drops deadline"),
            (" budget TAB.", true, "lazy declares budget"),
        ],
    );
    check_counter_runs(
        &m,
        &clock_lazy_module(&m, false),
        &clock_lazy_module(&m, true),
    );
    check_lazy_latch(&opt);
}
