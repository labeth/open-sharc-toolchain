// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-MEMOPT
//! SHARC+ SIMD wavefront pairing (`sir::interchange` / `wavefront`): verifies that both
//! peeled section-major (`bq_cascade_run`) and sample-major (`biquad_process`) cascades
//! lower to valid wavefront SIR under `DoubleModel::SharcPlus`, leave ADSP-2146x (`Ieee`)
//! and `no_simd` functions untouched, and stay bit-identical to unoptimised SIR across
//! separate, in-place, overlapping, odd-section, and multi-tile inputs.

use sir::dpplus::{with_model, DoubleModel};
use sir::{Interp, Module, Opcode, Space, Val};

const PEELED_SIR: &str = "\
global @F: dm 70
global @buf: dm 128

func @bq_cascade(ptr.dm, u32, ptr.dm, ptr.dm, u32) export {
bb0(%0: ptr.dm, %1: u32, %2: ptr.dm, %3: ptr.dm, %4: u32):
  %5: i32 = const 1
  %6: i32 = const 2
  %7: i32 = const 3
  %8: i32 = const 4
  %9: i32 = const 5
  %10: i32 = const 6
  %11: i32 = const 7
  %12: u32 = const 0
  %13: u32 = const 1
  %14: ptr.dm = ptradd %0, %5
  %15: ptr.dm = ptradd %0, %6
  %16: ptr.dm = ptradd %0, %7
  %17: ptr.dm = ptradd %0, %8
  %18: ptr.dm = ptradd %0, %9
  %19: ptr.dm = ptradd %0, %10
  %20: f32 = load %18
  %21: f32 = load %19
  br bb1(%20, %21, %12)
bb1(%22: f32, %23: f32, %24: u32):
  %25: i1 = cmp.lt %24, %4
  cbr %25, bb2(), bb3()
bb2():
  %26: i32 = conv %24
  %27: ptr.dm = ptradd %2, %26
  %28: f32 = load %27
  %29: f32 = load %0
  %30: f32 = mul %29, %28
  %31: f32 = add %30, %22
  %32: f32 = load %14
  %33: f32 = mul %32, %28
  %34: f32 = load %16
  %35: f32 = mul %34, %31
  %36: f32 = sub %33, %35
  %37: f32 = add %36, %23
  %38: f32 = load %15
  %39: f32 = mul %38, %28
  %40: f32 = load %17
  %41: f32 = mul %40, %31
  %42: f32 = sub %39, %41
  %43: ptr.dm = ptradd %3, %26
  store %43, %31
  %44: u32 = add %24, %13
  br bb1(%37, %42, %44)
bb3():
  store %18, %22
  store %19, %23
  %45: u32 = const 1
  br bb4(%45)
bb4(%46: u32):
  %47: i1 = cmp.lt %46, %1
  cbr %47, bb5(), bb9()
bb5():
  %48: i32 = conv %46
  %49: i32 = mul %48, %11
  %50: ptr.dm = ptradd %0, %49
  %51: ptr.dm = ptradd %50, %5
  %52: ptr.dm = ptradd %50, %6
  %53: ptr.dm = ptradd %50, %7
  %54: ptr.dm = ptradd %50, %8
  %55: ptr.dm = ptradd %50, %9
  %56: ptr.dm = ptradd %50, %10
  %57: f32 = load %55
  %58: f32 = load %56
  br bb6(%57, %58, %12)
bb6(%59: f32, %60: f32, %61: u32):
  %62: i1 = cmp.lt %61, %4
  cbr %62, bb7(), bb8()
bb7():
  %63: i32 = conv %61
  %64: ptr.dm = ptradd %3, %63
  %65: f32 = load %64
  %66: f32 = load %50
  %67: f32 = mul %66, %65
  %68: f32 = add %67, %59
  %69: f32 = load %51
  %70: f32 = mul %69, %65
  %71: f32 = load %53
  %72: f32 = mul %71, %68
  %73: f32 = sub %70, %72
  %74: f32 = add %73, %60
  %75: f32 = load %52
  %76: f32 = mul %75, %65
  %77: f32 = load %54
  %78: f32 = mul %77, %68
  %79: f32 = sub %76, %78
  store %64, %68
  %80: u32 = add %61, %13
  br bb6(%74, %79, %80)
bb8():
  store %55, %59
  store %56, %60
  %81: u32 = add %46, %13
  br bb4(%81)
bb9():
  ret
}
";

const SAMPLE_MAJOR_SIR: &str = "\
global @coef: dm 50
global @st: dm 20
global @buf: dm 128

func @sm_cascade(ptr.dm, ptr.dm, i32, ptr.dm, ptr.dm, i32) export {
bb0(%0: ptr.dm, %1: ptr.dm, %2: i32, %3: ptr.dm, %4: ptr.dm, %5: i32):
  %6: i32 = const 0
  %7: i32 = const 1
  %8: i32 = const 2
  %9: i32 = const 3
  %10: i32 = const 4
  %11: i32 = const 5
  br bb1(%6)
bb1(%12: i32):
  %13: i1 = cmp.lt %12, %5
  cbr %13, bb2(), bb6()
bb2():
  %14: ptr.dm = ptradd %3, %12
  %15: f32 = load %14
  br bb3(%15, %0, %1, %6)
bb3(%16: f32, %17: ptr.dm, %18: ptr.dm, %19: i32):
  %20: i1 = cmp.lt %19, %2
  cbr %20, bb4(), bb5()
bb4():
  %21: f32 = load %17
  %22: f32 = mul %21, %16
  %23: f32 = load %18
  %24: f32 = add %22, %23
  %25: ptr.dm = ptradd %17, %7
  %26: f32 = load %25
  %27: f32 = mul %26, %16
  %28: ptr.dm = ptradd %17, %9
  %29: f32 = load %28
  %30: f32 = mul %29, %24
  %31: f32 = sub %27, %30
  %32: ptr.dm = ptradd %18, %7
  %33: f32 = load %32
  %34: f32 = add %31, %33
  store %18, %34
  %35: ptr.dm = ptradd %17, %8
  %36: f32 = load %35
  %37: f32 = mul %36, %16
  %38: ptr.dm = ptradd %17, %10
  %39: f32 = load %38
  %40: f32 = mul %39, %24
  %41: f32 = sub %37, %40
  store %32, %41
  %42: ptr.dm = ptradd %17, %11
  %43: ptr.dm = ptradd %18, %8
  %44: i32 = add %19, %7
  br bb3(%24, %42, %43, %44)
bb5():
  %45: ptr.dm = ptradd %4, %12
  store %45, %16
  %46: i32 = add %12, %7
  br bb1(%46)
bb6():
  ret
}
";

fn has_stack(m: &Module, name: &str) -> bool {
    let f = m.funcs.iter().find(|f| f.name == name).unwrap();
    f.blocks[0].insts.iter().any(|i| i.op == Opcode::Stack)
}

fn fill_peeled(it: &mut Interp) {
    let fa = it.addr_of("F").unwrap();
    let ba = it.addr_of("buf").unwrap();
    let mut s = 12345u32;
    let mut next_f = || {
        s = s.wrapping_mul(1664525).wrapping_add(1013904223);
        ((s >> 9) as i32 as f32) * (1.0 / 4194304.0) - 1.0
    };
    for k in 0..10u32 {
        let vals = [
            0.25 + 0.125 * next_f(),
            0.5 * next_f(),
            0.25 * next_f(),
            0.5 * next_f(),
            0.25 + 0.25 * next_f(),
            0.0,
            0.0,
        ];
        for (o, v) in vals.into_iter().enumerate() {
            it.mem(Space::Dm).write(fa + 7 * k + o as u32, v.to_bits());
        }
    }
    for i in 0..128u32 {
        it.mem(Space::Dm).write(ba + i, next_f().to_bits());
    }
}

fn run_peeled(m: &Module, (ns, n): (u32, u32), (xoff, yoff): (u32, u32)) -> (Vec<u32>, Vec<u32>) {
    let mut it = Interp::new(m);
    it.fuel = 5_000_000;
    fill_peeled(&mut it);
    let fa = it.addr_of("F").unwrap();
    let ba = it.addr_of("buf").unwrap();
    let args = [
        Val::W(fa),
        Val::W(ns),
        Val::W(ba + xoff),
        Val::W(ba + yoff),
        Val::W(n),
    ];
    it.call("bq_cascade", &args).unwrap();
    (
        it.read_global("F", 70).unwrap(),
        it.read_global("buf", 128).unwrap(),
    )
}

fn fill_sm(it: &mut Interp) {
    let ca = it.addr_of("coef").unwrap();
    let za = it.addr_of("st").unwrap();
    let ba = it.addr_of("buf").unwrap();
    let mut s = 54321u32;
    let mut next_f = || {
        s = s.wrapping_mul(1664525).wrapping_add(1013904223);
        ((s >> 9) as i32 as f32) * (1.0 / 4194304.0) - 1.0
    };
    for k in 0..10u32 {
        let cs = [
            0.25 + 0.125 * next_f(),
            0.5 * next_f(),
            0.25 * next_f(),
            0.5 * next_f(),
            0.25 + 0.25 * next_f(),
        ];
        for (o, v) in cs.into_iter().enumerate() {
            it.mem(Space::Dm).write(ca + 5 * k + o as u32, v.to_bits());
        }
        it.mem(Space::Dm).write(za + 2 * k, 0);
        it.mem(Space::Dm).write(za + 2 * k + 1, 0);
    }
    for i in 0..128u32 {
        it.mem(Space::Dm).write(ba + i, next_f().to_bits());
    }
}

fn run_sm(m: &Module, (ns, n): (u32, u32), (xoff, yoff): (u32, u32)) -> (Vec<u32>, Vec<u32>) {
    let mut it = Interp::new(m);
    it.fuel = 5_000_000;
    fill_sm(&mut it);
    let ca = it.addr_of("coef").unwrap();
    let za = it.addr_of("st").unwrap();
    let ba = it.addr_of("buf").unwrap();
    let args = [
        Val::W(ca),
        Val::W(za),
        Val::W(ns),
        Val::W(ba + xoff),
        Val::W(ba + yoff),
        Val::W(n),
    ];
    it.call("sm_cascade", &args).unwrap();
    (
        it.read_global("st", 20).unwrap(),
        it.read_global("buf", 128).unwrap(),
    )
}

// TRLC-LINKS: REQ-TC-570
#[test]
fn peeled_section_major_wavefront_is_bit_exact() {
    let orig = sir::parse_module(PEELED_SIR).unwrap();
    let mut opt = orig.clone();
    with_model(DoubleModel::SharcPlus, || sir::opt::optimize(&mut opt));
    sir::verify_module(&opt).unwrap();
    assert!(has_stack(&opt, "bq_cascade"), "wavefront did not fire");
    let mut m2146 = orig.clone();
    with_model(DoubleModel::Ieee, || sir::opt::optimize(&mut m2146));
    assert!(!has_stack(&m2146, "bq_cascade"), "2146x should stay SISD");
    let cases = [(0, 4), (1, 4), (2, 2), (3, 5), (8, 32), (9, 33)];
    let layouts = [(0, 64), (0, 0), (2, 0), (0, 2)];
    for &c in &cases {
        for &l in &layouts {
            assert_eq!(
                run_peeled(&orig, c, l),
                run_peeled(&opt, c, l),
                "{c:?} {l:?}"
            );
        }
    }
}

/// The sample loop reads the first state word from memory, where it is as the section began: a
/// section taken in several tiles would read what the tile before stored.
// TRLC-LINKS: REQ-TC-570
#[test]
fn state_read_in_the_sample_loop_is_as_the_section_began() {
    let src = PEELED_SIR
        .replace("%34: f32 = load %16", "%34: f32 = load %18")
        .replace("%71: f32 = load %53", "%71: f32 = load %55");
    let orig = sir::parse_module(&src).unwrap();
    let mut opt = orig.clone();
    with_model(DoubleModel::SharcPlus, || sir::opt::optimize(&mut opt));
    sir::verify_module(&opt).unwrap();
    for c in [(2, 2), (3, 5), (8, 32), (9, 33)] {
        assert_eq!(run_peeled(&orig, c, (0, 64)), run_peeled(&opt, c, (0, 64)));
    }
}

// TRLC-LINKS: REQ-TC-570
#[test]
fn sample_major_wavefront_is_bit_exact() {
    let orig = sir::parse_module(SAMPLE_MAJOR_SIR).unwrap();
    let mut opt = orig.clone();
    with_model(DoubleModel::SharcPlus, || sir::opt::optimize(&mut opt));
    sir::verify_module(&opt).unwrap();
    assert!(has_stack(&opt, "sm_cascade"), "wavefront did not fire");
    let mut m2146 = orig.clone();
    with_model(DoubleModel::Ieee, || sir::opt::optimize(&mut m2146));
    assert!(!has_stack(&m2146, "sm_cascade"), "2146x should stay SISD");
    let cases = [(0, 4), (1, 4), (2, 2), (3, 5), (8, 32), (9, 33)];
    let layouts = [(0, 64), (0, 0), (2, 0), (0, 2)];
    for &c in &cases {
        for &l in &layouts {
            assert_eq!(run_sm(&orig, c, l), run_sm(&opt, c, l), "{c:?} {l:?}");
        }
    }
}

// TRLC-LINKS: REQ-TC-570
#[test]
fn no_simd_skips_wavefront() {
    let mut m = sir::parse_module(PEELED_SIR).unwrap();
    m.funcs[0].attrs.no_simd = true;
    with_model(DoubleModel::SharcPlus, || sir::opt::optimize(&mut m));
    sir::verify_module(&m).unwrap();
    assert!(!has_stack(&m, "bq_cascade"));
}
