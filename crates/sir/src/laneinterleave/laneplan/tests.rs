// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Exactness of the lane adapters on the SHARC arithmetic model, and the planner (lane
//! groups: `docs/faust.md`) on a two-lane loop whose lanes differ by an add against a subtract of a loaded value.

use super::*;
use crate::arith::{f32_to_40, fadd, fmul, fsub, Boundary, FMode, Round};
use crate::text::parse_module;

// TRLC-LINKS: REQ-TC-770
/// 40-bit register images: signed zeros, denormals, the smallest normals, ones, the largest
/// finite values, infinities, NaNs, and a spread of ordinary values with low 8 bits set
/// (the bits RND32 clears).
fn specials() -> Vec<u64> {
    let mut v: Vec<u64> = [
        0u32,
        0x8000_0000,
        0x0000_0001,
        0x807F_FFFF,
        0x0080_0000,
        0x8080_0000,
        0x3F80_0000,
        0xBF80_0000,
        0x7F7F_FFFF,
        0xFF7F_FFFF,
        0x7F80_0000,
        0xFF80_0000,
        0x7FC0_0000,
        0xFFFF_FFFF,
        0x3EAA_AAAB,
        0xC2C8_0000,
        0x0100_0000,
        0x7F00_0000,
    ]
    .iter()
    .map(|&b| f32_to_40(b))
    .collect();
    let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
    for _ in 0..4000 {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        v.push(x & 0xFF_FFFF_FFFF);
    }
    v
}

// TRLC-LINKS: REQ-TC-770
/// Every mode the compiled code can run in.
fn modes() -> Vec<FMode> {
    let mut out = Vec::new();
    for round in [Round::Nearest, Round::Zero] {
        for boundary in [Boundary::B32, Boundary::B40] {
            out.push(FMode { round, boundary });
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-770
/// Every mode with every pair of `a` and `b`.
fn cases(a: &[u64], b: &[u64]) -> Vec<(FMode, (u64, u64))> {
    let pairs: Vec<(u64, u64)> = a
        .iter()
        .flat_map(|&x| b.iter().map(move |&y| (x, y)))
        .collect();
    modes()
        .into_iter()
        .flat_map(|m| pairs.iter().map(move |&p| (m, p)))
        .collect()
}

// TRLC-LINKS: REQ-TC-770
/// The pad of the subtracting lane: `u - w == u + w * (-1.0)` bit for bit, for every pair of
/// specials in every mode (denormal flush, NaN, infinities, signed zeros, RND32 masking).
#[test]
fn pad_subtract_is_add_of_negated_product() {
    let vals = specials();
    let minus = f32_to_40(0xBF80_0000);
    let us: Vec<u64> = vals.iter().step_by(7).copied().collect();
    for (m, (u, w)) in cases(&us, &vals) {
        assert_eq!(
            fsub(u, w, m),
            fadd(u, fmul(w, minus, m), m),
            "{u:#x} - {w:#x} {m:?}"
        );
    }
}

// TRLC-LINKS: REQ-TC-770
/// The pad of the adding lane: `u + w == u + w * 1.0` bit for bit.
#[test]
fn pad_add_is_add_of_unit_product() {
    let vals = specials();
    let one = f32_to_40(0x3F80_0000);
    let us: Vec<u64> = vals.iter().step_by(7).copied().collect();
    for (m, (u, w)) in cases(&us, &vals) {
        assert_eq!(
            fadd(u, w, m),
            fadd(u, fmul(w, one, m), m),
            "{u:#x} + {w:#x} {m:?}"
        );
    }
}

// TRLC-LINKS: REQ-TC-770
/// The sign fold: `u - c * s == u + (-c) * s` bit for bit.
#[test]
fn sign_fold_is_exact() {
    let vals = specials();
    let neg = |c: u64| c ^ (1 << 39);
    let cs: Vec<u64> = vals.iter().step_by(31).copied().collect();
    let ss: Vec<u64> = vals.iter().step_by(3).copied().collect();
    let us: Vec<u64> = vals.iter().step_by(401).copied().collect();
    for (m, (c, s)) in cases(&cs, &ss) {
        for &u in &us {
            let a = fsub(u, fmul(c, s, m), m);
            let b = fadd(u, fmul(neg(c), s, m), m);
            assert_eq!(a, b, "{u:#x} - {c:#x} * {s:#x} {m:?}");
        }
    }
}

/// Two lanes of a one-pole stage: lane 0 adds the loaded `x1`, lane 1 subtracts it.
const TWO_LANE: &str = r#"
func @two(ptr.dm noalias 16, i32) export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  br bb1(%2)
bb1(%3: i32):
  %10: i32 = const 0
  %11: i32 = const 1
  %12: i32 = const 2
  %13: i32 = const 3
  %14: i32 = const 4
  %15: ptr.dm = ptradd %0, %10
  %16: ptr.dm = ptradd %0, %11
  %17: ptr.dm = ptradd %0, %12
  %18: ptr.dm = ptradd %0, %13
  %19: ptr.dm = ptradd %0, %14
  %20: f32 = load %15
  %21: f32 = load %16
  %22: f32 = load %17
  %23: f32 = load %18
  %30: f32 = add %21, %20
  %31: f32 = mul %30, %22
  %32: f32 = add %31, %21
  %33: f32 = mul %32, %22
  %34: f32 = add %33, %30
  %35: f32 = mul %34, %32
  store %16, %35
  %40: f32 = sub %23, %20
  %41: f32 = mul %40, %22
  %42: f32 = add %41, %23
  %43: f32 = mul %42, %22
  %44: f32 = add %43, %40
  %45: f32 = mul %44, %42
  store %18, %45
  %50: i32 = const 1
  %51: i32 = add %3, %50
  %52: i1 = cmp.lt %51, %1
  cbr %52, bb1(%51), bb2()
bb2():
  ret
}
"#;

// TRLC-LINKS: REQ-TC-770
/// The planner pairs the two lanes through a pad (the subtrahend is a load) and pairs their
/// state words.
#[test]
fn plans_add_against_subtract_of_a_load() {
    let m = parse_module(TWO_LANE).unwrap();
    let f = &m.funcs[0];
    let mem = FuncMem::new(f);
    let assume = Assumed::new();
    let bmem = mem.for_block(f, 1, &assume);
    let dag = BlockDag::build(f, 1, &bmem);
    let group = vec![0; f.blocks[1].insts.len()];
    let p = Planner::new((f, 1), (&dag, &mem), &group);
    let chains = super::super::match_lanes::find_chains_adapted((f, 1), &dag, &mem);
    let plan = p.export(&p.plan(&chains));
    let pads = plan
        .pairs
        .iter()
        .filter(|q| q.adapter == Adapter::Pad)
        .count();
    assert_eq!(pads, 1, "{plan:?}");
    // load, the padded add, five same operations, store
    assert_eq!(plan.pairs.len(), 8, "{plan:?}");
    assert!(plan
        .words
        .iter()
        .any(|w| (w.1, w.2) == (1, 3) || (w.1, w.2) == (3, 1)));
}
