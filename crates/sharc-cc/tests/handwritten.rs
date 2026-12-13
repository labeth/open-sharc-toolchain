// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Hand-written IR programs: interpreter vs compiled code in mirsim.

mod common;
use common::Diff;
use sir::interp::Val;

fn m(src: &str) -> sir::Module {
    sir::parse_module(src).unwrap()
}

/// A loop factorial, and a table sum that calls it and stores two words.
const ARITH_LOOPS: &str = r#"
global @tab: dm 4 = [1, 2, 3, 4]
global @out: dm 2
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
func @sumtab() -> i32 export {
bb0():
  %0: ptr.dm = addr @tab
  %1: i32 = const 0
  %2: i32 = const 4
  br bb1(%0, %1, %1)
bb1(%3: ptr.dm, %4: i32, %5: i32):
  %6: i1 = cmp.lt %5, %2
  cbr %6, bb2(), bb3()
bb2():
  %7: i32 = load %3
  %8: i32 = add %4, %7
  %9: i32 = const 1
  %10: ptr.dm = ptradd %3, %9
  %11: i32 = add %5, %9
  br bb1(%10, %8, %11)
bb3():
  %12: i32 = call @fact(%4)
  %13: ptr.dm = addr @out
  store %13, %12
  %14: i32 = div %12, %2
  %15: i32 = const 1
  %16: ptr.dm = ptradd %13, %15
  store %16, %14
  ret %12
}
"#;

// TRLC-LINKS: REQ-TC-052
#[test]
fn arithmetic_and_loops() {
    let src = ARITH_LOOPS;
    let m = m(src);
    for n in [0, 1, 5, 10] {
        Diff(&m).check("fact", &[Val::i32(n)], &[]);
    }
    Diff(&m).check("sumtab", &[], &[("out", 2)]);
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn many_args_and_calls() {
    let src = r#"
func @f6(i32, i32, i32, i32, i32, i64) -> i64 {
bb0(%0: i32, %1: i32, %2: i32, %3: i32, %4: i32, %5: i64):
  %6: i32 = sub %0, %1
  %7: i32 = mul %6, %2
  %8: i32 = add %7, %3
  %9: i32 = xor %8, %4
  %10: i64 = conv %9
  %11: i64 = add %10, %5
  ret %11
}
func @g(i32) -> i64 export {
bb0(%0: i32):
  %1: i32 = const 7
  %2: i32 = const -3
  %3: i64 = const 0x100000000
  %4: i64 = call @f6(%0, %1, %2, %0, %1, %3)
  %5: i64 = call @f6(%1, %0, %0, %2, %1, %4)
  %6: i64 = sub %5, %4
  ret %6
}
"#;
    let m = m(src);
    for n in [0, 3, -100, 1 << 30] {
        Diff(&m).check("g", &[Val::i32(n)], &[]);
    }
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn floats_and_conversions() {
    let src = r#"
func @poly(f32, i32, u32) -> f32 export {
bb0(%0: f32, %1: i32, %2: u32):
  %3: f32 = conv %1
  %4: f32 = conv %2
  %5: f32 = mul %0, %3
  %6: f32 = add %5, %4
  %7: f32 = div %6, %0
  %8: f32 = abs %7
  %9: f32 = sqrt %8
  %10: i1 = cmp.ge %9, %0
  %11: f32 = select %10, %9, %0
  ret %11
}
func @tou(f32) -> u32 export {
bb0(%0: f32):
  %1: u32 = conv %0
  ret %1
}
func @toq(f32) -> q31 export {
bb0(%0: f32):
  %1: q31 = conv %0
  %2: q31 = mul.sat %1, %1
  %3: q31 = add.sat %2, %2
  ret %3
}
"#;
    let m = m(src);
    for (x, i, u) in [
        (1.5f32, 3, 7u32),
        (-2.25, -9, 0xFFFF_FFFF),
        (1e-3, 0, 0x8000_0001),
        (3.0e5, 1 << 29, 12345),
    ] {
        Diff(&m).check("poly", &[Val::f32(x), Val::i32(i), Val::W(u)], &[]);
    }
    for x in [0.0f32, 1.5, 3e9, 2147483648.0, 4.5e9, -1.0, f32::NAN] {
        Diff(&m).check("tou", &[Val::f32(x)], &[]);
    }
    for x in [0.5f32, -1.0, 0.9, 2.0, -0.75] {
        Diff(&m).check("toq", &[Val::f32(x)], &[]);
    }
}

// TRLC-LINKS: REQ-TC-053
#[test]
fn mac_and_circular() {
    let src = r#"
global @x: dm 8 = [0x10000000, 0x20000000, 0x30000000, 0x40000000, 0x50000000, 0x60000000, 0x70000000, 0x7fffffff]
global @h: pm 8 = [0x7fffffff, 0x40000000, 0x20000000, 0x10000000, 0x08000000, 0x04000000, 0x02000000, 0x01000000]
func @fir(i32) -> q31 export {
bb0(%0: i32):
  %1: ptr.dm = addr @x
  %2: ptr.pm = addr @h
  %3: acc = acc.zero
  %4: i32 = const 0
  %5: i32 = const 8
  %6: circ.dm = circ.new %1, %5, %1
  br bb1(%6, %2, %3, %4)
bb1(%7: circ.dm, %8: ptr.pm, %9: acc, %10: i32):
  %11: i1 = cmp.lt %10, %0
  cbr %11, bb2(), bb3()
bb2():
  %12: ptr.dm = circ.ptr %7
  %13: q31 = load %12
  %14: q31 = load %8
  %15: acc = acc.mac.ssf %9, %13, %14
  %16: i32 = const 3
  %17: circ.dm = circ.add %7, %16
  %18: i32 = const 1
  %19: ptr.pm = ptradd %8, %18
  %20: i32 = add %10, %18
  br bb1(%17, %19, %15, %20)
bb3():
  %21: acc = acc.sat.ssf %9
  %22: q31 = acc.get.ssf %21
  ret %22
}
"#;
    let m = m(src);
    for n in [0, 1, 4, 8] {
        Diff(&m).check("fir", &[Val::i32(n)], &[]);
    }
}

/// `leaf(p) = p * 3`.
// TRLC-LINKS: REQ-TC-052
fn leaf_func() -> sir::Function {
    use sir::build::Builder;
    use sir::{Opcode, Sig, Type};
    let mut b = Builder::new(
        "leaf",
        Sig {
            params: vec![Type::I32],
            ret: Some(Type::I32),
            variadic: false,
        },
    );
    let p = b.param(0);
    let k = b.iconst(Type::I32, 3);
    let r = b.bin(Opcode::Mul, p, k);
    b.ret(Some(r));
    b.finish()
}

/// The operation of step `k` of the chain in [`many_func`].
// TRLC-LINKS: REQ-TC-052
fn chain_op(k: i64) -> sir::Opcode {
    if k % 3 == 0 {
        sir::Opcode::Mul
    } else {
        sir::Opcode::Add
    }
}

/// The operation that folds value `k` into the sum in [`many_func`].
// TRLC-LINKS: REQ-TC-052
fn fold_op(k: usize) -> sir::Opcode {
    if k.is_multiple_of(2) {
        sir::Opcode::Add
    } else {
        sir::Opcode::Sub
    }
}

/// `many(x, y)`: a chain of 40 values all live across a call of `leaf`, then folded.
// TRLC-LINKS: REQ-TC-052
fn many_func() -> sir::Function {
    use sir::build::Builder;
    use sir::{Opcode, Sig, Type};
    let mut b = Builder::new(
        "many",
        Sig {
            params: vec![Type::I32, Type::I32],
            ret: Some(Type::I32),
            variadic: false,
        },
    );
    let (x, y) = (b.param(0), b.param(1));
    let mut vals = Vec::new();
    let mut cur = x;
    for k in 0..40 {
        let c = b.iconst(Type::I32, k * 7 + 1);
        let t = b.bin(chain_op(k), cur, c);
        let t = b.bin(Opcode::Xor, t, y);
        vals.push(t);
        cur = t;
    }
    let mid = b.call("leaf", Some(Type::I32), &[cur]).unwrap();
    let mut acc = mid;
    for (k, v) in vals.iter().enumerate() {
        acc = b.bin(fold_op(k), acc, *v);
        let r = b.iconst(Type::I32, 3);
        acc = b.bin(Opcode::Rotl, acc, r);
    }
    b.ret(Some(acc));
    let mut f = b.finish();
    f.attrs.export = true;
    f
}

/// Many simultaneously live values across a call: forces spills and callee-saved use.
// TRLC-LINKS: REQ-TC-052
#[test]
fn register_pressure_and_spills() {
    let mut m = sir::Module::default();
    m.funcs.push(leaf_func());
    m.funcs.push(many_func());
    for (a, c) in [(1, 2), (-5, 77), (123456, -1)] {
        Diff(&m).check("many", &[Val::i32(a), Val::i32(c)], &[]);
    }
}
