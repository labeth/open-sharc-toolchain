// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! End-to-end: compiled code assembled, linked and run in the `sharc` simulator must give
//! the `sir` interpreter's results.

mod simrun;
use sir::interp::Val;

fn check(src: &str, func: &str, cases: &[Vec<Val>]) {
    let m = sir::parse_module(src).unwrap();
    sir::verify_module(&m).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let l = simrun::build(&asm, func).unwrap_or_else(|e| panic!("{}\n{}", e, asm));
    for args in cases {
        let mut it = sir::Interp::new(&m);
        let want = it.call(func, args).unwrap();
        let tys: Vec<sir::Type> = m.func(func).unwrap().sig.params.clone();
        let (a, n) = simrun::layout(args, &tys, tys.len());
        let (r0, r1, steps, _) =
            simrun::run(&l, &a, n).unwrap_or_else(|e| panic!("{}\n{}", e, asm));
        let want = match want {
            Some(Val::W(w)) => (w, None),
            Some(Val::D(d)) => (d as u32, Some((d >> 32) as u32)),
            None => (r0, None),
            _ => panic!(),
        };
        assert_eq!(
            r0, want.0,
            "{}({:?}) in the simulator after {} steps\n{}",
            func, args, steps, asm
        );
        if let Some(h) = want.1 {
            assert_eq!(r1, h, "{}({:?}) high word\n{}", func, args, asm);
        }
    }
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-232
#[test]
fn factorial_in_simulator() {
    let src = r#"
func @fact(i32) -> i32 export {
bb0(%0: i32):
  %1: i32 = const 1
  br bb1(%0, %1)
bb1(%2: i32, %3: i32):
  %4: i32 = const 0
  %5: i1 = cmp.gt %2, %4
  cbr %5, bb2(), bb3()
bb2():
  %6: i32 = mul %3, %2
  %7: i32 = sub %2, %1
  br bb1(%7, %6)
bb3():
  ret %3
}
"#;
    check(
        src,
        "fact",
        &[vec![Val::i32(0)], vec![Val::i32(5)], vec![Val::i32(12)]],
    );
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-232
#[test]
fn calls_stack_args_and_floats_in_simulator() {
    let src = r#"
global @tab: dm 4 = [0x3f800000, 0x40000000, 0x40400000, 0x40800000]
func @f6(i32, i32, i32, i32, f32) -> f32 {
bb0(%0: i32, %1: i32, %2: i32, %3: i32, %4: f32):
  %5: i32 = sub %0, %1
  %6: i32 = mul %5, %2
  %7: i32 = add %6, %3
  %8: f32 = conv %7
  %9: f32 = mul %8, %4
  ret %9
}
func @g(i32, f32) -> f32 export {
bb0(%0: i32, %1: f32):
  %2: i32 = const 7
  %3: i32 = const -3
  %4: f32 = call @f6(%0, %2, %3, %0, %1)
  %5: ptr.dm = addr @tab
  %6: i32 = const 3
  %7: i32 = and %0, %6
  %8: ptr.dm = ptradd %5, %7
  %9: f32 = load %8
  %10: f32 = add %4, %9
  %11: i1 = cmp.lt %10, %1
  %12: f32 = select %11, %10, %1
  ret %12
}
"#;
    check(
        src,
        "g",
        &[
            vec![Val::i32(3), Val::f32(1.5)],
            vec![Val::i32(-100), Val::f32(-0.25)],
            vec![Val::i32(1 << 20), Val::f32(3e7)],
        ],
    );
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-232
#[test]
fn fract_mac_in_simulator() {
    let src = r#"
global @x: dm 4 = [0x10000000, 0x7fffffff, 0x80000000, 0x40000000]
global @h: pm 4 = [0x7fffffff, 0x40000000, 0x20000000, 0x80000000]
func @dot(i32) -> q31 export {
bb0(%0: i32):
  %1: ptr.dm = addr @x
  %2: ptr.pm = addr @h
  %3: acc = acc.zero
  %4: i32 = const 0
  br bb1(%1, %2, %3, %4)
bb1(%7: ptr.dm, %8: ptr.pm, %9: acc, %10: i32):
  %11: i1 = cmp.lt %10, %0
  cbr %11, bb2(), bb3()
bb2():
  %13: q31 = load %7
  %14: q31 = load %8
  %15: acc = acc.mac.ssf %9, %13, %14
  %18: i32 = const 1
  %17: ptr.dm = ptradd %7, %18
  %19: ptr.pm = ptradd %8, %18
  %20: i32 = add %10, %18
  br bb1(%17, %19, %15, %20)
bb3():
  %21: acc = acc.sat.ssf %9
  %22: q31 = acc.get.ssf %21
  %23: q31 = mul.rnd.sat %22, %22
  ret %23
}
"#;
    check(
        src,
        "dot",
        &[vec![Val::i32(0)], vec![Val::i32(2)], vec![Val::i32(4)]],
    );
}
