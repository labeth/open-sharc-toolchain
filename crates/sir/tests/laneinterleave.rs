// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Integration tests for [`sir::laneinterleave`] (`REQ-TC-630`, `docs/faust.md`).

use sir::interp::{Interp, Val};
use sir::laneinterleave::interleave_lanes;
use sir::text::parse_module;
use sir::verify::verify_module;
use sir::{Module, Value};

const LANES_FACT_SRC: &str = r#"
func @stereo_lanes(ptr.dm noalias 16, ptr.dm noalias 2, ptr.dm noalias 2) export lanes %0 1 [6 7] {
bb0(%0: ptr.dm, %1: ptr.dm, %2: ptr.dm):
  %3: i32 = const 0
  %4: i32 = const 1
  %5: i32 = const 2
  %6: i32 = const 3
  %7: i32 = const 6
  %8: i32 = const 7
  %9: ptr.dm = ptradd %0, %3
  %10: ptr.dm = ptradd %0, %4
  %11: ptr.dm = ptradd %0, %5
  %12: ptr.dm = ptradd %0, %6
  %13: ptr.dm = ptradd %0, %7
  %14: ptr.dm = ptradd %0, %8
  %15: ptr.dm = ptradd %1, %3
  %16: ptr.dm = ptradd %1, %4
  %17: ptr.dm = ptradd %2, %3
  %18: ptr.dm = ptradd %2, %4
  %20: f32 = load %15
  %21: f32 = load %9
  %22: f32 = load %11
  %23: f32 = mul %20, %21
  %24: f32 = add %23, %22
  %25: f32 = mul %24, %21
  %26: f32 = sub %25, %22
  %27: f32 = mul %26, %24
  %28: f32 = add %27, %20
  %29: f32 = mul %28, %21
  %40: f32 = sub %29, %22
  store %13, %40
  store %17, %40
  %30: f32 = load %16
  %31: f32 = load %10
  %32: f32 = load %11
  %33: f32 = mul %30, %31
  %34: f32 = add %33, %32
  %35: f32 = mul %34, %31
  %36: f32 = sub %35, %32
  %37: f32 = mul %36, %34
  %38: f32 = add %37, %30
  %39: f32 = mul %38, %31
  %41: f32 = sub %39, %32
  store %14, %41
  store %18, %41
  ret
}
"#;

const BARRIER_SRC: &str = r#"
func @barrier(ptr.dm noalias 16, ptr.dm noalias 2, ptr.dm noalias 2) export {
bb0(%0: ptr.dm, %1: ptr.dm, %2: ptr.dm):
  %3: i32 = const 0
  %4: i32 = const 1
  %5: i32 = const 2
  %6: i32 = const 3
  %7: f32 = const 0x00000000
  %8: f32 = const 0x3f800000
  %9: ptr.dm = ptradd %0, %3
  %10: ptr.dm = ptradd %0, %4
  %11: ptr.dm = ptradd %0, %5
  %12: ptr.dm = ptradd %0, %6
  %15: ptr.dm = ptradd %1, %3
  %16: ptr.dm = ptradd %1, %4
  %17: ptr.dm = ptradd %2, %3
  %18: ptr.dm = ptradd %2, %4
  %20: f32 = load %15
  %21: f32 = load %9
  %22: f32 = mul %20, %21
  %23: f32 = add %22, %20
  %24: f32 = mul %23, %21
  %25: f32 = sub %24, %20
  %26: f32 = mul %25, %23
  %27: f32 = add %26, %21
  %28: f32 = mul %27, %20
  %29: f32 = sub %28, %21
  store %17, %29
  %50: f32 = load %11
  %51: i1 = cmp.lt %50, %7
  %52: f32 = select %51, %8, %7
  store %12, %52
  %30: f32 = load %16
  %31: f32 = load %10
  %32: f32 = mul %30, %31
  %33: f32 = add %32, %30
  %34: f32 = mul %33, %31
  %35: f32 = sub %34, %30
  %36: f32 = mul %35, %33
  %37: f32 = add %36, %31
  %38: f32 = mul %37, %30
  %39: f32 = sub %38, %31
  store %18, %39
  ret
}
"#;

const ALIASING_SRC: &str = r#"
func @aliasing(ptr.dm, ptr.dm) export {
bb0(%0: ptr.dm, %1: ptr.dm):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: ptr.dm = ptradd %0, %2
  %5: ptr.dm = ptradd %1, %2
  %6: ptr.dm = ptradd %0, %3
  %7: ptr.dm = ptradd %1, %3
  %10: f32 = load %4
  %11: f32 = mul %10, %10
  %12: f32 = add %11, %10
  %13: f32 = mul %12, %11
  %14: f32 = sub %13, %10
  %15: f32 = mul %14, %12
  %16: f32 = add %15, %11
  %17: f32 = mul %16, %10
  %18: f32 = sub %17, %11
  store %5, %18
  %20: f32 = load %6
  %21: f32 = mul %20, %20
  %22: f32 = add %21, %20
  %23: f32 = mul %22, %21
  %24: f32 = sub %23, %20
  %25: f32 = mul %24, %22
  %26: f32 = add %25, %21
  %27: f32 = mul %26, %20
  %28: f32 = sub %27, %21
  store %7, %28
  ret
}
"#;

const MINMAX_SRC: &str = r#"
func @minmax_stereo(ptr.dm noalias 16, ptr.dm noalias 2, ptr.dm noalias 2) export {
bb0(%0: ptr.dm, %1: ptr.dm, %2: ptr.dm):
  %3: i32 = const 0
  %4: i32 = const 1
  %5: i32 = const 6
  %6: i32 = const 7
  %9: ptr.dm = ptradd %0, %3
  %10: ptr.dm = ptradd %0, %4
  %13: ptr.dm = ptradd %0, %5
  %14: ptr.dm = ptradd %0, %6
  %15: ptr.dm = ptradd %1, %3
  %16: ptr.dm = ptradd %1, %4
  %17: ptr.dm = ptradd %2, %3
  %18: ptr.dm = ptradd %2, %4
  %20: f32 = load %15
  %21: f32 = load %9
  %22: f32 = mul %20, %21
  %23: f32 = add %22, %20
  %24: f32 = mul %23, %21
  %25: i1 = cmp.gt %24, %20
  %26: f32 = select %25, %24, %20
  %27: f32 = mul %26, %21
  %28: f32 = add %27, %23
  %29: f32 = sub %28, %22
  %40: f32 = mul %29, %21
  %42: f32 = add %40, %20
  %44: f32 = mul %42, %26
  store %13, %44
  store %17, %44
  %30: f32 = load %16
  %31: f32 = load %10
  %32: f32 = mul %30, %31
  %33: f32 = add %32, %30
  %34: f32 = mul %33, %31
  %35: i1 = cmp.gt %34, %30
  %36: f32 = select %35, %34, %30
  %37: f32 = mul %36, %31
  %38: f32 = add %37, %33
  %39: f32 = sub %38, %32
  %41: f32 = mul %39, %31
  %43: f32 = add %41, %30
  %45: f32 = mul %43, %36
  store %14, %45
  store %18, %45
  ret
}
"#;

fn pos_of(m: &Module, v: u32) -> usize {
    m.funcs[0].blocks[0]
        .insts
        .iter()
        .position(|i| i.result == Some(Value(v)))
        .expect("expected value in bb0")
}

fn run_stereo(m: &Module, name: &str, (init, inp): (&[f32], &[f32])) -> Vec<u32> {
    let mut it = Interp::new(m);
    let (st, ip, op) = (0x1000u32, 0x1100u32, 0x1200u32);
    for (k, &f) in init.iter().enumerate() {
        it.dm.write(st + k as u32, f.to_bits());
    }
    for (k, &f) in inp.iter().enumerate() {
        it.dm.write(ip + k as u32, f.to_bits());
    }
    it.call(name, &[Val::W(st), Val::W(ip), Val::W(op)])
        .unwrap();
    vec![
        it.dm.read(op),
        it.dm.read(op + 1),
        it.dm.read(st + 6),
        it.dm.read(st + 7),
    ]
}

// TRLC-LINKS: REQ-TC-630
#[test]
fn lanes_fact_interleaves_and_deduplicates_shared_loads() {
    let orig = parse_module(LANES_FACT_SRC).unwrap();
    verify_module(&orig).unwrap();
    let mut opt = orig.clone();
    assert!(interleave_lanes(&mut opt.funcs[0]));
    verify_module(&opt).unwrap();
    assert!(pos_of(&opt, 23).abs_diff(pos_of(&opt, 33)) <= 2);
    assert!(pos_of(&opt, 40).abs_diff(pos_of(&opt, 41)) <= 2);
    let shared_loads = opt.funcs[0].blocks[0]
        .insts
        .iter()
        .filter(|i| i.op == sir::Opcode::Load && i.args[0] == Value(11))
        .count();
    assert_eq!(shared_loads, 1, "expected paired identical load CSE");
    let init = [0.5, -0.25, 1.25, 0.75, 0.0, 0.0, 0.0, 0.0];
    let inp = [0.75, -1.5];
    assert_eq!(
        run_stereo(&orig, "stereo_lanes", (&init, &inp)),
        run_stereo(&opt, "stereo_lanes", (&init, &inp))
    );
}

// TRLC-LINKS: REQ-TC-630
#[test]
fn run_barriers_prevent_reordering_across_if_selects() {
    let orig = parse_module(BARRIER_SRC).unwrap();
    verify_module(&orig).unwrap();
    let mut opt = orig.clone();
    assert!(
        !interleave_lanes(&mut opt.funcs[0]),
        "non-min/max select must act as a straight-line run barrier"
    );
}

// TRLC-LINKS: REQ-TC-630
#[test]
fn aliasing_stores_stay_in_program_order() {
    let orig = parse_module(ALIASING_SRC).unwrap();
    verify_module(&orig).unwrap();
    let mut opt = orig.clone();
    assert!(
        !interleave_lanes(&mut opt.funcs[0]),
        "potentially aliasing pointers must not be reordered"
    );
    let eval = |m: &Module| {
        let mut it = Interp::new(m);
        it.dm.write(0x1000, 1.5f32.to_bits());
        it.dm.write(0x1001, (-0.5f32).to_bits());
        it.call("aliasing", &[Val::W(0x1000), Val::W(0x1001)])
            .unwrap();
        (it.dm.read(0x1000), it.dm.read(0x1001), it.dm.read(0x1002))
    };
    assert_eq!(eval(&orig), eval(&opt));
}

// TRLC-LINKS: REQ-TC-630
#[test]
fn straight_minmax_select_interleaves_with_atomic_cmp() {
    let orig = parse_module(MINMAX_SRC).unwrap();
    verify_module(&orig).unwrap();
    let mut opt = orig.clone();
    assert!(interleave_lanes(&mut opt.funcs[0]));
    verify_module(&opt).unwrap();
    assert_eq!(pos_of(&opt, 25) + 1, pos_of(&opt, 26));
    assert_eq!(pos_of(&opt, 35) + 1, pos_of(&opt, 36));
    assert!(pos_of(&opt, 26).abs_diff(pos_of(&opt, 36)) <= 2);
    let init = [0.75, -0.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0];
    let inp = [1.25, -0.25];
    assert_eq!(
        run_stereo(&orig, "minmax_stereo", (&init, &inp)),
        run_stereo(&opt, "minmax_stereo", (&init, &inp))
    );
}
