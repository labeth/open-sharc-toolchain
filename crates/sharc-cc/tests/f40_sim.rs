// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! 40-bit extended floats (`f40`) in the backend: arithmetic with MODE1 RND32 clear around
//! each operation (PGR 3-37), constants, loads and stores and spills through PX (PGR 2-10),
//! conversions from and to `f32` and `i32`. IR programs run in the `sir` interpreter, in
//! mirsim and in the `sharc` simulator; results and memory must agree bit for bit.

mod common;
mod simrun;
use sir::interp::Val;

/// Arithmetic, a 40-bit constant, a round trip through memory, compare and select.
const ARITH: &str = r#"
global @g: dm 4
func @f(f32, f32) -> f32 export {
bb0(%0: f32, %1: f32):
  %2: f40 = conv %0
  %3: f40 = conv %1
  %4: f40 = mul %2, %3
  %5: f40 = add %4, %2
  %6: f40 = sub %5, %3
  %7: f40 = const 0x3F800000A5
  %8: f40 = mul %6, %7
  %9: ptr.dm = addr @g
  store %9, %8
  %10: f40 = load %9
  %11: i1 = cmp.lt %10, %2
  %12: f40 = select %11, %10, %2
  %13: f40 = neg %12
  %14: f40 = abs %13
  %15: f40 = max %14, %3
  %16: i32 = conv %15
  %17: f40 = conv %16
  %18: f40 = sub %15, %17
  %19: ptr.dm = addr @g+2
  store %19, %18
  %20: f32 = conv %15
  ret %20
}
"#;

/// A long sum carried in f40 (where f32 would round every step), and 18 f40 values live at
/// once so some are spilled (through PX).
const SUM: &str = r#"
global @out: dm 4
func @sum(f32, i32) -> f32 export {
bb0(%0: f32, %1: i32):
  %2: f40 = conv %0
  %3: f40 = const 0
  %4: i32 = const 0
  br bb1(%4, %3)
bb1(%5: i32, %6: f40):
  %7: i1 = cmp.lt %5, %1
  cbr %7, bb2(), bb3()
bb2():
  %8: f40 = add %6, %2
  %9: i32 = const 1
  %10: i32 = add %5, %9
  br bb1(%10, %8)
bb3():
  %11: ptr.dm = addr @out
  store %11, %6
  %12: f32 = conv %6
  ret %12
}
func @spill(f32, f32) -> f32 export {
bb0(%0: f32, %1: f32):
  %2: f40 = conv %0
  %3: f40 = conv %1
  %4: f40 = mul %2, %3
  %5: f40 = add %4, %2
  %6: f40 = mul %5, %3
  %7: f40 = sub %6, %4
  %8: f40 = mul %7, %5
  %9: f40 = add %8, %6
  %10: f40 = mul %9, %2
  %11: f40 = sub %10, %7
  %12: f40 = add %11, %3
  %13: f40 = mul %12, %8
  %14: f40 = add %13, %9
  %15: f40 = sub %14, %10
  %16: f40 = mul %15, %11
  %17: f40 = add %16, %12
  %18: f40 = mul %17, %13
  %19: f40 = add %18, %14
  %20: f40 = add %19, %2
  %21: f40 = add %20, %3
  %22: f40 = add %21, %4
  %23: f40 = add %22, %5
  %24: f40 = add %23, %6
  %25: f40 = add %24, %7
  %26: f40 = add %25, %8
  %27: f40 = add %26, %9
  %28: f40 = add %27, %10
  %29: f40 = add %28, %11
  %30: f40 = add %29, %12
  %31: f40 = add %30, %13
  %32: f40 = add %31, %14
  %33: f40 = add %32, %15
  %34: f40 = add %33, %16
  %35: f40 = add %34, %17
  %36: f40 = add %35, %18
  %37: ptr.dm = addr @out+2
  store %37, %36
  %38: f32 = conv %36
  ret %38
}
"#;

fn f(x: f32) -> Val {
    Val::W(x.to_bits())
}

/// A function of a sir source with the globals its runs compare.
struct F40<'a> {
    src: &'a str,
    func: &'a str,
    globals: &'a [(&'a str, u32)],
}

/// Interpreter vs mirsim (with `globals`), then interpreter vs the simulator (result and
/// globals).
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn check(p: &F40, cases: &[Vec<Val>]) {
    let m = sir::parse_module(p.src).unwrap();
    sir::verify_module(&m).unwrap();
    for args in cases {
        common::Diff(&m).check(p.func, args, p.globals);
    }
    let asm = sharc_cc::compile(&m).unwrap();
    let l = simrun::build(&asm, p.func).unwrap_or_else(|e| panic!("{}\n{}", e, asm));
    for args in cases {
        sim_case(p, (&m, &l, &asm), args);
    }
}

/// One case of [`check`] in the simulator: the result and the globals equal the
/// interpreter's.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn sim_case(p: &F40, (m, l, asm): (&sir::Module, &simrun::Linked, &str), args: &[Val]) {
    let func = p.func;
    let mut it = sir::Interp::new(m);
    let want = it.call(func, args).unwrap();
    let tys: Vec<sir::Type> = m.func(func).unwrap().sig.params.clone();
    let (a, n) = simrun::layout(args, &tys, tys.len());
    let (r0, _, _, s) = simrun::run(l, &a, n).unwrap_or_else(|e| panic!("{}\n{}", e, asm));
    assert_eq!(
        Some(Val::W(r0)),
        want,
        "{}({:?}) in the simulator\n{}",
        func,
        args,
        asm
    );
    for (g, words) in p.globals {
        let a = l.sym(g);
        let got: Vec<u32> = (0..*words).map(|k| s.read_dm32(a + k).unwrap()).collect();
        assert_eq!(
            got,
            it.read_global(g, *words).unwrap(),
            "{}({:?}) global {}\n{}",
            func,
            args,
            g,
            asm
        );
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn f40_arithmetic_memory_and_conversions() {
    let cases: Vec<Vec<Val>> = [
        (1.5f32, 2.25f32),
        (3.0e7, -1.0e-3),
        (-0.1, 0.3),
        (1.0e20, 7.0),
        (0.0, -0.0),
        (2.0e-38, 3.0e-3),
        (-123.456, 0.001),
    ]
    .iter()
    .map(|(a, b)| vec![f(*a), f(*b)])
    .collect();
    check(
        &F40 {
            src: ARITH,
            func: "f",
            globals: &[("g", 4)],
        },
        &cases,
    );
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn f40_long_sum_and_spills() {
    let sums: Vec<Vec<Val>> = [(0.1f32, 1000), (1.0 / 3.0, 77), (-2.5e-4, 513), (7.0, 0)]
        .iter()
        .map(|(x, n)| vec![f(*x), Val::i32(*n)])
        .collect();
    check(
        &F40 {
            src: SUM,
            func: "sum",
            globals: &[("out", 2)],
        },
        &sums,
    );
    // The f40 sum keeps bits an f32 sum loses.
    let m = sir::parse_module(SUM).unwrap();
    let r = sir::Interp::new(&m).call("sum", &sums[0]).unwrap().unwrap();
    let mut s32 = 0.0f32;
    for _ in 0..1000 {
        s32 += 0.1;
    }
    assert_ne!(r, f(s32), "the f40 sum rounds like f32");
    let cases: Vec<Vec<Val>> = [(1.25f32, -0.75f32), (0.3, 0.7), (-1.0e3, 2.0e-3)]
        .iter()
        .map(|(a, b)| vec![f(*a), f(*b)])
        .collect();
    check(
        &F40 {
            src: SUM,
            func: "spill",
            globals: &[("out", 4)],
        },
        &cases,
    );
    // The spill function really spills (40-bit through PX).
    let (_, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let asm = sharc_cc::emit(&m, &funcs);
    assert!(asm.contains("PX2 = DM("), "no f40 spill:\n{}", asm);
}
