// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Counted-loop canonicalisation (`sir::canon`): every loop shape against the original
//! through the interpreter, at trip counts 0, 1, 2 and more, and the shape it produces.

use sir::interp::Val;
use sir::{Cond, Imm, Opcode, Term};

/// The loop shape `for (i = %0; i COND %1; i STEP K)`. `swap` writes the compare with its
/// operands swapped, `inv` puts the exit on the true edge (with the inverted condition).
#[derive(Clone, Copy)]
struct Shape<'a> {
    cond: &'a str,
    step_op: &'a str,
    k: i64,
    swap: bool,
    inv: bool,
}

fn shape<'a>(cond: &'a str, step_op: &'a str, k: i64) -> Shape<'a> {
    Shape {
        cond,
        step_op,
        k,
        swap: false,
        inv: false,
    }
}

impl Shape<'_> {
    fn swapped(self) -> Self {
        Shape { swap: true, ..self }
    }
    fn inverted(self) -> Self {
        Shape { inv: true, ..self }
    }
}

/// The loop of shape `l` hashing the counter into an accumulator; the header is `bb1`.
fn src(l: &Shape) -> String {
    let Shape {
        cond,
        step_op,
        k,
        swap,
        inv,
    } = *l;
    let cmp = if swap {
        format!("cmp.{} %1, %3", cond)
    } else {
        format!("cmp.{} %3, %1", cond)
    };
    let br = if inv {
        "cbr %5, bb3(), bb2()"
    } else {
        "cbr %5, bb2(), bb3()"
    };
    format!(
        "func @f(i32, i32) -> i32 export {{
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %10: i32 = const 31
  %11: i32 = const {k}
  br bb1(%0, %2)
bb1(%3: i32, %4: i32):
  %5: i1 = {cmp}
  {br}
bb2():
  %6: i32 = mul %4, %10
  %7: i32 = add %6, %3
  %8: i32 = {step_op} %3, %11
  br bb1(%8, %7)
bb3():
  ret %4
}}
"
    )
}

/// A block holding only an `lt` compare and its conditional branch (the canonical header).
fn lt_header(b: &sir::BlockData) -> bool {
    let lt = |i: &sir::Inst| i.op == Opcode::Cmp && i.imm == Imm::Cond(Cond::Lt);
    matches!(b.term, Term::CondBr(..)) && matches!(b.insts.as_slice(), [i] if lt(i))
}

fn canonical(m: &sir::Module) -> bool {
    m.funcs[0].blocks.iter().any(lt_header)
}

fn check(l: Shape, cases: &[(i32, i32)]) {
    let (cond, step_op, k) = (l.cond, l.step_op, l.k);
    let s = src(&l);
    let m0 = sir::parse_module(&s).unwrap();
    let mut m1 = m0.clone();
    assert!(
        sir::canon::canon_loops(&mut m1.funcs[0]),
        "not transformed:\n{}",
        s
    );
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    assert!(canonical(&m1), "not canonical:\n{}", m1);
    // Idempotent.
    let mut m2 = m1.clone();
    assert!(!sir::canon::canon_loops(&mut m2.funcs[0]), "{}", m2);
    for &(i0, n) in cases {
        let args = [Val::W(i0 as u32), Val::W(n as u32)];
        let a = sir::Interp::new(&m0).call("f", &args).unwrap();
        let b = sir::Interp::new(&m1).call("f", &args).unwrap();
        assert_eq!(a, b, "{} {} {} i0={} n={}\n{}", cond, step_op, k, i0, n, m1);
    }
    // Also after the full pipeline.
    let mut m3 = m0.clone();
    sir::opt::optimize(&mut m3);
    for &(i0, n) in cases {
        let args = [Val::W(i0 as u32), Val::W(n as u32)];
        let a = sir::Interp::new(&m0).call("f", &args).unwrap();
        let b = sir::Interp::new(&m3).call("f", &args).unwrap();
        assert_eq!(a, b, "optimised: i0={} n={}\n{}", i0, n, m3);
    }
}

/// Entry values and bounds near each other (0, 1, 2, ... trips, and the empty loops), and
/// far apart in the defined range (no counter passes `INT_MAX` or `INT_MIN`).
fn up_cases() -> Vec<(i32, i32)> {
    let mut v = Vec::new();
    for i0 in [-5, 0, 3, i32::MIN, i32::MAX - 40] {
        for d in [-3, -1, 0, 1, 2, 3, 7, 30] {
            v.push((i0, i0.wrapping_add(d)));
        }
    }
    v.retain(|(i0, n)| (*i0 as i64 - *n as i64).abs() < 64);
    v
}

fn down_cases() -> Vec<(i32, i32)> {
    up_cases().into_iter().map(|(a, b)| (b, a)).collect()
}

// TRLC-LINKS: REQ-TC-208
#[test]
fn two_signed_upper_bounds() {
    let src = "func @f(i32, i32) -> i32 export {
bb0(%0: i32, %1: i32):
  %2: i32 = const -4
  %3: i32 = const 1
  br bb1(%2)
bb1(%4: i32):
  %5: i1 = cmp.lt %4, %0
  cbr %5, bb2(), bb4()
bb2():
  %6: i1 = cmp.lt %4, %1
  cbr %6, bb3(), bb4()
bb3():
  %7: i32 = add %4, %3
  br bb1(%7)
bb4():
  ret %4
}";
    let mut m = sir::parse_module(src).unwrap();
    assert!(sir::canon::canon_loops(&mut m.funcs[0]));
    sir::verify_module(&m).unwrap();
    assert_eq!(m.funcs[0].blocks.iter().filter(|b| lt_header(b)).count(), 1);
    for (a, b) in [(-2i32, 3i32), (7, -1), (2, 2), (-5, 1)] {
        let args = [Val::W(a as u32), Val::W(b as u32)];
        let got = sir::Interp::new(&m).call("f", &args).unwrap();
        assert_eq!(got, Some(Val::W(a.min(b).max(-4) as u32)));
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn le_upward() {
    let c: Vec<_> = up_cases()
        .into_iter()
        .filter(|(_, n)| *n < i32::MAX)
        .collect();
    check(shape("le", "add", 1), &c);
    check(shape("ge", "add", 1).swapped(), &c);
    check(shape("gt", "add", 1).inverted(), &c);
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn ne_upward() {
    let c: Vec<_> = up_cases().into_iter().filter(|(i, n)| i <= n).collect();
    check(shape("ne", "add", 1), &c);
    check(shape("ne", "add", 1).swapped(), &c);
    check(shape("eq", "add", 1).inverted(), &c);
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
/// Conditions with a step, a first value and a bound for which the rewritten test would stop
/// the loop at once: a bound that cannot move by one, a counter beyond the bound of `!=`.
const ENDS: [(&str, &str, i32, i32); 5] = [
    ("le", "add", -1, i32::MAX),
    ("le", "add", i32::MIN, i32::MAX),
    ("ge", "sub", 1, i32::MIN),
    ("ne", "add", 5, 3),
    ("ne", "sub", 3, 5),
];

/// The loop that counts its rounds in `%6`. `body` goes on to `bb3`, which ends the round, or
/// elsewhere; `more` are blocks from `bb5` on.
fn counting(cond: &str, step: &str, (body, more): (&str, &str)) -> sir::Module {
    let s = format!(
        "func @f(i32, i32) -> i32 export {{
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %9: i32 = const 1
  br bb1(%0, %2)
bb1(%3: i32, %4: i32):
  %5: i1 = cmp.{cond} %3, %1
  cbr %5, bb2(), bb4()
bb2():
  %6: i32 = add %4, %9
{body}
bb3():
  %7: i32 = {step} %3, %9
  br bb1(%7, %6)
bb4():
  ret %4
{more}}}
"
    );
    sir::parse_module(&s).unwrap_or_else(|e| panic!("{e}\n{s}"))
}

/// A loop that leaves after two rounds never overflows, so it runs as written.
// TRLC-LINKS: REQ-TC-208
#[test]
fn a_second_way_out_keeps_the_test() {
    let leave = "  %10: i32 = const 2\n  %11: i1 = cmp.lt %6, %10\n  cbr %11, bb3(), bb5()";
    for (cond, step, i0, n) in ENDS {
        let m = counting(cond, step, (leave, "bb5():\n  ret %6\n"));
        let mut canon = m.clone();
        assert!(!sir::canon::canon_loops(&mut canon.funcs[0]), "{canon}");
        let mut all = m.clone();
        sir::opt::optimize(&mut all);
        for m in [&m, &all] {
            let args = [i0, n].map(|v| Val::W(v as u32));
            let rounds = sir::Interp::new(m).call("f", &args).unwrap();
            assert_eq!(rounds, Some(Val::W(2)), "{cond} {step} {i0} {n}\n{m}");
        }
    }
}

/// Neither a call nor a wait inside the loop need come back; without them the rewrite stands.
// TRLC-LINKS: REQ-TC-208
#[test]
fn a_round_that_may_not_end_keeps_the_test() {
    let wait = "bb5():\n  %10: ptr.dm = const 64\n  %11: i32 = load.vol %10\n  \
                %12: i1 = cmp.ne %11, %2\n  cbr %12, bb3(), bb5()\n";
    let bodies = [
        (("  call @stop()\n  br bb3()", ""), false),
        (("  br bb5()", wait), false),
        (("  br bb5()", &wait.replace(".vol", "")), true),
        (("  br bb3()", ""), true),
    ];
    for (body, rewritten) in bodies {
        for (cond, step, ..) in ENDS {
            let mut m = counting(cond, step, body);
            let changed = sir::canon::canon_loops(&mut m.funcs[0]);
            assert_eq!(changed, rewritten, "{m}");
        }
    }
}

/// Constants away from the ends allow the rewrite whatever else leaves the loop.
// TRLC-LINKS: REQ-TC-208
#[test]
fn constants_decide_alone() {
    let ends = [
        ("le", "add", 0, i32::MAX - 1, true),
        ("le", "add", 0, i32::MAX, false),
        ("ge", "sub", 0, i32::MIN + 1, true),
        ("ge", "sub", 0, i32::MIN, false),
        ("ne", "add", 5, 5, true),
        ("ne", "add", 6, 5, false),
        ("ne", "sub", 5, 5, true),
        ("ne", "sub", 4, 5, false),
    ];
    for (cond, step, i0, n, rewritten) in ends {
        let m = counting(cond, step, ("  call @stop()\n  br bb3()", "")).to_string();
        let consts = format!("  %20: i32 = const {i0}\n  %21: i32 = const {n}\n  br bb1(%20,");
        let m = m
            .replace("  br bb1(%0,", &consts)
            .replace("%3, %1", "%3, %21");
        let mut m = sir::parse_module(&m).unwrap_or_else(|e| panic!("{e}\n{m}"));
        let changed = sir::canon::canon_loops(&mut m.funcs[0]);
        assert_eq!(changed, rewritten, "{cond} {step} {i0} {n}\n{m}");
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn lt_swapped_and_inverted() {
    let c = up_cases();
    check(shape("gt", "add", 1).swapped(), &c);
    check(shape("ge", "add", 1).inverted(), &c);
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn downward() {
    let c = down_cases();
    check(shape("gt", "sub", 1), &c);
    check(shape("gt", "add", -1), &c);
    check(shape("lt", "sub", 1).swapped(), &c);
    let c2: Vec<_> = c.iter().copied().filter(|(_, a)| *a > i32::MIN).collect();
    check(shape("ge", "sub", 1), &c2);
    let c3: Vec<_> = c.iter().copied().filter(|(i, a)| i >= a).collect();
    check(shape("ne", "sub", 1), &c3);
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn strided() {
    // No counter steps past INT_MAX: the bound stays `k` below it.
    for k in [2i64, 3, 4, 7] {
        let c: Vec<_> = up_cases()
            .into_iter()
            .filter(|(_, n)| (*n as i64) < i32::MAX as i64 - k)
            .collect();
        check(shape("lt", "add", k), &c);
        check(shape("le", "add", k), &c);
        let d: Vec<_> = down_cases()
            .into_iter()
            .filter(|(_, a)| (*a as i64) > i32::MIN as i64 + k)
            .collect();
        check(shape("gt", "sub", k), &d);
        check(shape("ge", "sub", k), &d);
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn rejected_shapes() {
    // Unsigned counters, a stride with `!=`, and a bound defined in the loop stay alone.
    let u = src(&shape("le", "add", 1)).replace("i32", "u32");
    let mut m = sir::parse_module(&u).unwrap();
    assert!(!sir::canon::canon_loops(&mut m.funcs[0]));
    let s = src(&shape("ne", "add", 2));
    let mut m = sir::parse_module(&s).unwrap();
    assert!(!sir::canon::canon_loops(&mut m.funcs[0]));
    let s = src(&shape("lt", "add", 1));
    let mut m = sir::parse_module(&s).unwrap();
    assert!(
        !sir::canon::canon_loops(&mut m.funcs[0]),
        "already canonical"
    );
}

/// The loop of shape `l` with a `u32` counter between the constants `ends`.
fn unsigned_src(l: &Shape, ends: (u32, u32)) -> String {
    let hash = "%7: i32 = add %6, %3";
    src(l)
        .replace("%3: i32", "%3: u32")
        .replace("%8: i32", "%8: u32")
        .replace("%11: i32", "%11: u32")
        .replace(hash, "%14: i32 = bitcast %3\n  %7: i32 = add %6, %14")
        .replace(
            "  br bb1(%0, %2)",
            &format!(
                "  %12: u32 = const {}\n  %13: u32 = const {}\n  br bb1(%12, %2)",
                ends.0, ends.1
            ),
        )
        .replace(" %3, %1\n", " %3, %13\n")
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn unsigned_counter_between_constants() {
    for (cond, op, k, ends) in [
        ("lt", "add", 2, (0, 8)),
        ("lt", "add", 3, (1, 9)),
        ("lt", "add", 4, (9, 1)),
        ("le", "add", 1, (0, 7)),
        ("ne", "add", 1, (0, 7)),
        ("ne", "add", 3, (u32::MAX - 9, u32::MAX)),
        ("gt", "sub", 2, (9, 1)),
        ("ge", "sub", 2, (u32::MAX, u32::MAX - 6)),
        ("ne", "sub", 2, (8, 0)),
    ] {
        let s = unsigned_src(&shape(cond, op, k), ends);
        let before = sir::parse_module(&s).unwrap();
        let mut after = before.clone();
        assert!(sir::canon::canon_loops(&mut after.funcs[0]), "{s}");
        sir::verify_module(&after).unwrap();
        assert!(canonical(&after), "{after}");
        let args = [Val::W(0), Val::W(0)];
        let run = |m| sir::Interp::new(m).call("f", &args).unwrap();
        assert_eq!(run(&before), run(&after), "{after}");
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn unsigned_counter_that_wraps_stays() {
    for (cond, op, k, ends) in [
        ("lt", "add", 4, (0, u32::MAX)),
        ("le", "add", 1, (0, u32::MAX)),
        ("ge", "sub", 1, (7, 0)),
        ("gt", "sub", 3, (8, 1)),
        ("ne", "add", 2, (0, 7)),
        ("ne", "add", 1, (7, 0)),
        ("ne", "sub", 1, (0, 7)),
    ] {
        let s = unsigned_src(&shape(cond, op, k), ends);
        let mut m = sir::parse_module(&s).unwrap();
        assert!(!sir::canon::canon_loops(&mut m.funcs[0]), "{m}");
    }
}

/// `for (i = %0; i < 64; i += STEP)` in the integer type `ty`; `step` defines `%11` from `%1`.
fn power_src(ty: &str, step: &str) -> String {
    let src = "func @f(TY, i32) -> TY export {
bb0(%0: TY, %1: i32):
  %2: TY = const 0
  %10: TY = const 31
  %12: TY = const 64
  %13: TY = const 1
STEP
  br bb1(%0, %2)
bb1(%3: TY, %4: TY):
  %5: i1 = cmp.lt %3, %12
  cbr %5, bb2(), bb3()
bb2():
  %6: TY = mul %4, %10
  %7: TY = add %6, %3
  %8: TY = add %3, %11
  br bb1(%8, %7)
bb3():
  ret %4
}
";
    src.replace("STEP", step).replace("TY", ty)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn step_by_a_power_of_two_known_at_run_time() {
    for ty in ["i32", "u32"] {
        let s = power_src(ty, &format!("  %11: {ty} = shl %13, %1"));
        let before = sir::parse_module(&s).unwrap();
        let mut after = before.clone();
        assert!(sir::canon::canon_loops(&mut after.funcs[0]), "{s}");
        sir::verify_module(&after).unwrap();
        assert!(canonical(&after), "{after}");
        for (from, shift) in (0..70).flat_map(|from| (0..8).map(move |s| (from, s))) {
            let args = [Val::W(from), Val::W(shift)];
            let run = |m| sir::Interp::new(m).call("f", &args).unwrap();
            assert_eq!(run(&before), run(&after), "{from} {shift}\n{after}");
        }
    }
}

// TRLC-LINKS: REQ-TC-208
#[test]
fn step_by_a_power_of_two_around_another_loop_stays() {
    // `while (a < b) a = a * 31` in every round.
    let inner = "bb4():
  br bb5(%7)
bb5(%20: i32):
  %21: i1 = cmp.lt %20, %1
  cbr %21, bb6(), bb7()
bb6():
  %22: i32 = mul %20, %10
  br bb5(%22)
bb7():
  br bb1(%8, %20)
}
";
    let plain = power_src("i32", "  %11: i32 = shl %13, %1");
    let nested = plain.replace("br bb1(%8, %7)", "br bb4()");
    let s = nested.strip_suffix("}\n").unwrap().to_owned() + inner;
    let mut m = sir::parse_module(&s).unwrap();
    assert!(!sir::canon::canon_loops(&mut m.funcs[0]), "{m}");
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn step_of_another_value_known_at_run_time_stays() {
    for step in [
        "  %15: i32 = const 3\n  %11: i32 = shl %15, %1",
        "  %11: i32 = shr %12, %1",
        "  %11: i32 = add %13, %1",
    ] {
        let mut m = sir::parse_module(&power_src("i32", step)).unwrap();
        assert!(!sir::canon::canon_loops(&mut m.funcs[0]), "{m}");
    }
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn constant_bounds_unroll() {
    // `for (k = 3; k >= 0; k--)` with constant bounds: canonicalised, then fully unrolled.
    let s = "func @f(i32, i32) -> i32 export {
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %9: i32 = const 3
  %10: i32 = const 31
  %11: i32 = const 1
  br bb1(%9, %2)
bb1(%3: i32, %4: i32):
  %5: i1 = cmp.ge %3, %2
  cbr %5, bb2(), bb3()
bb2():
  %6: i32 = mul %4, %10
  %7: i32 = add %6, %3
  %8: i32 = sub %3, %11
  br bb1(%8, %7)
bb3():
  ret %4
}
";
    let m0 = sir::parse_module(s).unwrap();
    let mut m1 = m0.clone();
    sir::opt::optimize(&mut m1);
    assert!(
        m1.funcs[0]
            .blocks
            .iter()
            .all(|b| !matches!(b.term, Term::CondBr(..))),
        "not unrolled:\n{}",
        m1
    );
    let a = sir::Interp::new(&m0).call("f", &[Val::W(0), Val::W(0)]);
    let b = sir::Interp::new(&m1).call("f", &[Val::W(0), Val::W(0)]);
    assert_eq!(a.unwrap(), b.unwrap());
}

// TRLC-LINKS: REQ-TC-209
#[test]
fn pair_unroll_counts_only_the_header_on_exit() {
    // Two copies fit for 90 adds, but three would not. The larger body
    // fits only if the add chain can move outside the loop.
    for (n, operand, fits) in [(90, 4, true), (130, 4, false), (130, 3, true)] {
        let adds: String = (10..10 + n)
            .map(|i| format!("  %{}: i32 = add %{i}, %{operand}\n", i + 1))
            .collect();
        let src = format!(
            "func @f(i32) -> i32 export {{
bb0(%0: i32):
  %1: i32 = const 0
  %2: i32 = const 2
  %3: i32 = const 1
  %5: ptr.dm = stack 2
  br bb1(%1)
bb1(%4: i32):
  %6: i1 = cmp.lt %4, %2
  cbr %6, bb2(), bb5()
bb2():
  %7: ptr.dm = ptradd %5, %4
  %8: i1 = cmp.eq %4, %0
  cbr %8, bb3(), bb4(%0)
bb3():
  %10: i32 = add %0, %3
{adds}  br bb4(%{})
bb4(%9: i32):
  store %7, %9
  %200: i32 = add %4, %3
  br bb1(%200)
bb5():
  %201: ptr.dm = ptradd %5, %3
  %202: i32 = load %201
  ret %202
}}",
            10 + n
        );
        let mut m = sir::parse_module(&src).unwrap();
        assert_eq!(sir::unroll::full_unroll(&mut m.funcs[0]), fits);
        sir::verify_module(&m).unwrap();
        for (arg, expected) in [(0, 0), (1, n + 2)] {
            assert_eq!(
                sir::Interp::new(&m).call("f", &[Val::W(arg)]).unwrap(),
                Some(Val::W(expected))
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-209
#[test]
fn straight_pair_needs_distinct_indexed_arrays() {
    for (base, unroll) in [(4, false), (5, true)] {
        let src = format!(
            "func @f(i32) -> i32 export {{
bb0(%0: i32):
  %1: i32 = const 0
  %2: i32 = const 2
  %3: i32 = const 1
  %4: ptr.dm = stack 2
  %5: ptr.dm = stack 2
  br bb1(%1)
bb1(%6: i32):
  %7: i1 = cmp.lt %6, %2
  cbr %7, bb2(), bb3()
bb2():
  %8: ptr.dm = ptradd %4, %6
  %9: ptr.dm = ptradd %{base}, %6
  %10: i32 = add %0, %6
  store %8, %6
  store %9, %10
  %11: i32 = add %6, %3
  br bb1(%11)
bb3():
  %12: ptr.dm = ptradd %4, %3
  %13: i32 = load %12
  ret %13
}}"
        );
        let mut m = sir::parse_module(&src).unwrap();
        assert_eq!(sir::unroll::full_unroll(&mut m.funcs[0]), unroll);
        sir::verify_module(&m).unwrap();
        assert_eq!(
            sir::Interp::new(&m).call("f", &[Val::W(7)]).unwrap(),
            Some(Val::W(if unroll { 1 } else { 8 }))
        );
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-208
#[test]
fn strided_full_range_trip_count() {
    // `for (i = INT_MIN; i < INT_MAX; i += 3)` ends at exactly INT_MAX without overflow,
    // after 1431655765 trips: the constant trip count must not wrap.
    let s = src(&shape("lt", "add", 3))
        .replace(
            "br bb1(%0, %2)",
            "%12: i32 = const -2147483648\n  %13: i32 = const 2147483647\n  br bb1(%12, %2)",
        )
        .replace("cmp.lt %3, %1", "cmp.lt %3, %13");
    let mut m = sir::parse_module(&s).unwrap();
    assert!(sir::canon::canon_loops(&mut m.funcs[0]), "{}", s);
    let f = &m.funcs[0];
    let hdr = f
        .blocks
        .iter()
        .find(|b| matches!(b.term, Term::CondBr(..)))
        .unwrap();
    let n = hdr.insts[0].args[1];
    let k = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .find(|i| i.result == Some(n))
        .unwrap();
    assert_eq!(k.imm, Imm::Int(1_431_655_765), "{}", m);
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn dead_counter_cycle_removed() {
    // `%3` only feeds itself (`%8 = add %3, 2` back into `%3`): it goes; the live counter
    // `%4` stays.
    let s = "func @f(i32) -> i32 export {
bb0(%0: i32):
  %2: i32 = const 0
  %10: i32 = const 2
  %11: i32 = const 1
  br bb1(%2, %2)
bb1(%3: i32, %4: i32):
  %5: i1 = cmp.lt %4, %0
  cbr %5, bb2(), bb3()
bb2():
  %8: i32 = add %3, %10
  %9: i32 = add %4, %11
  br bb1(%8, %9)
bb3():
  ret %4
}
";
    let m0 = sir::parse_module(s).unwrap();
    let mut m1 = m0.clone();
    assert!(sir::canon::remove_dead_cycles(&mut m1.funcs[0]));
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    assert_eq!(m1.funcs[0].blocks[1].params.len(), 1, "{}", m1);
    for n in [0u32, 1, 5] {
        let a = sir::Interp::new(&m0).call("f", &[Val::W(n)]).unwrap();
        let b = sir::Interp::new(&m1).call("f", &[Val::W(n)]).unwrap();
        assert_eq!(a, b);
    }
    assert!(!sir::canon::remove_dead_cycles(&mut m1.funcs[0]));
}

// TRLC-LINKS: REQ-TC-201
#[test]
fn dead_select_cycle_removed() {
    // `%4` wraps through a compare and a select (a ring position whose accesses went
    // elsewhere) and reaches nothing observable: the parameter, both adds, the compare and
    // the select go. `%3`, the trip counter, stays.
    let s = "func @f(i32, u32) -> i32 export {
bb0(%0: i32, %1: u32):
  %2: i32 = const 0
  %10: u32 = const 1
  %11: i32 = const 1
  %12: u32 = const 0
  br bb1(%2, %12)
bb1(%3: i32, %4: u32):
  %5: i1 = cmp.lt %3, %0
  cbr %5, bb2(), bb3()
bb2():
  %6: u32 = add %4, %10
  %7: i1 = cmp.lt %6, %1
  %8: u32 = add %4, %10
  %9: u32 = select %7, %8, %12
  %13: i32 = add %3, %11
  br bb1(%13, %9)
bb3():
  ret %3
}
";
    let m0 = sir::parse_module(s).unwrap();
    let mut m1 = m0.clone();
    assert!(sir::canon::remove_dead_cycles(&mut m1.funcs[0]));
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    assert_eq!(m1.funcs[0].blocks[1].params.len(), 1, "{}", m1);
    assert_eq!(m1.funcs[0].blocks[2].insts.len(), 1, "{}", m1);
    for (n, len) in [(0u32, 3u32), (1, 1), (7, 3), (9, 0)] {
        let args = [Val::W(n), Val::W(len)];
        let a = sir::Interp::new(&m0).call("f", &args).unwrap();
        let b = sir::Interp::new(&m1).call("f", &args).unwrap();
        assert_eq!(a, b);
    }
}

// TRLC-LINKS: REQ-TC-201
#[test]
fn cycle_reaching_a_store_kept() {
    // The same wrapped position stored after the loop: it is live and stays.
    let s = "global @pos: dm 1
func @f(i32, u32) -> i32 export {
bb0(%0: i32, %1: u32):
  %2: i32 = const 0
  %10: u32 = const 1
  %11: i32 = const 1
  %12: u32 = const 0
  br bb1(%2, %12)
bb1(%3: i32, %4: u32):
  %5: i1 = cmp.lt %3, %0
  cbr %5, bb2(), bb3()
bb2():
  %6: u32 = add %4, %10
  %7: i1 = cmp.lt %6, %1
  %9: u32 = select %7, %6, %12
  %13: i32 = add %3, %11
  br bb1(%13, %9)
bb3():
  %14: ptr.dm = addr @pos
  store %14, %4
  ret %3
}
";
    let mut m = sir::parse_module(s).unwrap();
    assert!(!sir::canon::remove_dead_cycles(&mut m.funcs[0]), "{}", m);
}

/// `for (k = %0; k + c < %1; k++)` (the history shift of a FIR, `c` = 1) in type `ty`.
fn offset_src(ty: &str, c: i64) -> String {
    format!(
        "func @f({ty}, {ty}) -> {ty} export {{
bb0(%0: {ty}, %1: {ty}):
  %2: {ty} = const 0
  %9: {ty} = const 1
  %10: {ty} = const 31
  %11: {ty} = const {c}
  br bb1(%0, %2)
bb1(%3: {ty}, %4: {ty}):
  %12: {ty} = add %3, %11
  %5: i1 = cmp.lt %12, %1
  cbr %5, bb2(), bb3()
bb2():
  %6: {ty} = mul %4, %10
  %7: {ty} = add %6, %12
  %8: {ty} = add %3, %9
  br bb1(%8, %7)
bb3():
  ret %4
}}
"
    )
}

// TRLC-LINKS: REQ-TC-208
/// The function of `s` before canonicalisation, after it and after the full pipeline agree
/// on `(i0, n)`. Cases with more than 64 trips in the counter's type (an unsigned bound
/// below the start wraps to a long loop) and cases the original cannot run are skipped.
fn offset_agrees(ms: [&sir::Module; 3], (i0, n): (i32, i32), unsigned: bool) {
    let long = if unsigned {
        (n as u32).wrapping_sub(i0 as u32) > 64 && (n as u32) > (i0 as u32)
    } else {
        i64::from(n) - i64::from(i0) > 64
    };
    if long {
        return;
    }
    let args = [Val::W(i0 as u32), Val::W(n as u32)];
    let a = sir::Interp::new(ms[0]).call("f", &args);
    if a.is_err() {
        return;
    }
    for m in &ms[1..] {
        let b = sir::Interp::new(m).call("f", &args);
        assert_eq!(a, b, "i0={} n={}\n{}", i0, n, m);
    }
}

// TRLC-LINKS: REQ-TC-208
#[test]
fn offset_counter() {
    // The compare on `k + c` becomes a canonical counted loop on a new counter `k + c`,
    // exact for i32 and u32 alike, wrapping included (entries near the type's ends).
    for (ty, c) in [("i32", 1), ("i32", 3), ("u32", 1), ("u32", 2), ("i32", -1)] {
        let s = offset_src(ty, c);
        let m0 = sir::parse_module(&s).unwrap();
        let mut m1 = m0.clone();
        assert!(sir::canon::canon_loops(&mut m1.funcs[0]), "{}", s);
        sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
        assert!(canonical(&m1), "not canonical:\n{}", m1);
        let mut m3 = m0.clone();
        sir::opt::optimize(&mut m3);
        for case in up_cases() {
            offset_agrees([&m0, &m1, &m3], case, ty == "u32");
        }
    }
}
