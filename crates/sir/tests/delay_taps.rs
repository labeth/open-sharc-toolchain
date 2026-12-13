// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-RING
//! Delay-line taps (`sir::ring::delay_taps`): Faust's `(p - ((t + k) & m)) & m` taps lose
//! their inner masks and share `p - t`; on a mirrored line (`ring %0 0 16 3`) the four taps of
//! a cubic interpolation read at constant offsets from one anchor. Each rewritten function
//! agrees with the original through the interpreter, with the producer's promises checked,
//! over positions and delays that wrap the line.

use sir::interp::{Trap, Val};
use sir::Opcode;

/// A delay line of 16 words in `%0` (with 3 guard words and a scratch word when `MIRROR`
/// keeps them): `tap(dsp, p, t, x)` stores `x` at `p & 15` (and its mirror), then returns
/// a weighted sum of the taps `(p - ((t + k) & 15)) & 15`, k = -1..2, and of the fixed taps
/// `(p - 1) & 15`, `(p - 2) & 15`.
const SRC: &str = "\
global @dly: dm 20
func @tap(ptr.dm noalias 20, i32, i32, f32) -> f32 export FACTS {
bb0(%0: ptr.dm, %1: i32, %2: i32, %3: f32):
  %4: i32 = const 15
  %5: i32 = and %1, %4
  %6: ptr.dm = ptradd %0, %5
  store %6, %3
MIRROR  %20: i32 = const -1
  %21: i32 = add %2, %20
  %22: i32 = and %21, %4
  %23: i32 = sub %1, %22
  %24: i32 = and %23, %4
  %25: ptr.dm = ptradd %0, %24
  %26: f32 = load %25
  %30: i32 = and %2, %4
  %31: i32 = sub %1, %30
  %32: i32 = and %31, %4
  %33: ptr.dm = ptradd %0, %32
  %34: f32 = load %33
  %40: i32 = const 1
  %41: i32 = add %2, %40
  %42: i32 = and %41, %4
  %43: i32 = sub %1, %42
  %44: i32 = and %43, %4
  %45: ptr.dm = ptradd %0, %44
  %46: f32 = load %45
  %50: i32 = const 2
  %51: i32 = add %2, %50
  %52: i32 = and %51, %4
  %53: i32 = sub %1, %52
  %54: i32 = and %53, %4
  %55: ptr.dm = ptradd %0, %54
  %56: f32 = load %55
  %60: i32 = sub %1, %40
  %61: i32 = and %60, %4
  %62: ptr.dm = ptradd %0, %61
  %63: f32 = load %62
  %64: i32 = sub %1, %50
  %65: i32 = and %64, %4
  %66: ptr.dm = ptradd %0, %65
  %67: f32 = load %66
  %70: f32 = const 0x3f000000
  %71: f32 = mul %26, %70
  %72: f32 = add %71, %34
  %73: f32 = mul %72, %70
  %74: f32 = add %73, %46
  %75: f32 = mul %74, %70
  %76: f32 = add %75, %56
  %77: f32 = mul %76, %70
  %78: f32 = add %77, %63
  %79: f32 = mul %78, %70
  %80: f32 = add %79, %67
  ret %80
}
";

/// The mirror store: word `16 + min(p & 15, 3)` gets `x` too.
const MIRROR: &str = "\
  %10: i32 = const 3
  %11: i32 = min %5, %10
  %12: i32 = const 16
  %13: ptr.dm = ptradd %0, %12
  %14: ptr.dm = ptradd %13, %11
  store %14, %3
";

fn module(mirror: bool, ring: bool) -> sir::Module {
    let facts = if ring { "ring %0 0 16 3" } else { "" };
    let text = SRC
        .replace("FACTS", facts)
        .replace("MIRROR", if mirror { MIRROR } else { "" });
    sir::parse_module(&text).unwrap()
}

/// `m` after `delay_taps` and `dce`, verified.
fn rewritten(m: &sir::Module) -> sir::Module {
    let mut t = m.clone();
    assert!(sir::ring::delay_taps(&mut t.funcs[0]), "{t}");
    sir::opt::dce(&mut t.funcs[0]);
    sir::verify_module(&t).unwrap_or_else(|e| panic!("{e}\n{t}"));
    t
}

/// The results of 200 calls with positions from `p0` and delays from `t0` (both stepping
/// through the line's wrap), with the promises checked.
fn run(m: &sir::Module, (p0, t0): (i32, i32)) -> Vec<Result<Option<Val>, Trap>> {
    let mut it = sir::Interp::new(m);
    it.enable_fact_checks();
    let dly = it.addr_of("dly").unwrap();
    let calls = (0..200i32).map(|n| {
        let p = p0.wrapping_add(n);
        let t = t0.wrapping_add(n.wrapping_mul(7)) ^ (n >> 3);
        let x = Val::f32(n as f32 * 0.25 - 3.0);
        it.call("tap", &[Val::W(dly), Val::i32(p), Val::i32(t), x])
    });
    calls.collect()
}

fn count(m: &sir::Module, op: Opcode) -> usize {
    let insts = m.funcs[0].blocks.iter().flat_map(|b| b.insts.iter());
    insts.filter(|i| i.op == op).count()
}

const STARTS: [(i32, i32); 6] = [
    (0, 0),
    (13, 5),
    (-7, -100),
    (i32::MAX - 50, 3),
    (i32::MIN, i32::MAX - 20),
    (1000, -1),
];

// TRLC-LINKS: REQ-TC-360
/// Without guard words: inner masks dropped and `p - t` shared; the same results.
#[test]
fn masked_indices_agree() {
    let m = module(false, false);
    let t = rewritten(&m);
    // 1 position mask + 4 x 2 tap masks + 2 fixed-tap masks before; 1 + 4 + 2 after.
    assert_eq!(count(&m, Opcode::And), 11);
    assert_eq!(count(&t, Opcode::And), 7, "{t}");
    for s in STARTS {
        assert_eq!(run(&m, s), run(&t, s), "{s:?}\n{t}");
    }
}

// TRLC-LINKS: REQ-TC-361
/// A mirrored line: the four modulated taps from one anchor (one mask), the two fixed taps
/// from another; the same results, and no promise broken.
#[test]
fn mirrored_taps_agree() {
    let m = module(true, true);
    let t = rewritten(&m);
    // the position, one anchor per group
    assert_eq!(count(&t, Opcode::And), 3, "{t}");
    for s in STARTS {
        let (a, b) = (run(&m, s), run(&t, s));
        assert!(a.iter().all(|r| r.is_ok()), "{s:?} {a:?}");
        assert_eq!(a, b, "{s:?}\n{t}");
    }
}

// TRLC-LINKS: REQ-TC-361
/// Taps further apart than the guard are not grouped; a ring without guard words gets no
/// anchors; `SIR_NO_FACTS` is not set here, so only the guard decides.
#[test]
fn guard_limits_groups() {
    let m = module(true, false);
    let t = rewritten(&m);
    assert_eq!(count(&t, Opcode::And), 7, "{t}");
    let small = sir::parse_module(
        &SRC.replace("FACTS", "ring %0 0 16 1")
            .replace("MIRROR", MIRROR)
            .replace("const 3\n", "const 1\n"),
    )
    .unwrap();
    let t = rewritten(&small);
    // the modulated taps in two pairs, the fixed taps in one: the position and 3 anchors
    assert_eq!(count(&t, Opcode::And), 4, "{t}");
    for s in STARTS {
        assert_eq!(run(&small, s), run(&t, s), "{s:?}\n{t}");
    }
}

// TRLC-LINKS: REQ-TC-362
/// The promise covers both words of a pair: without the mirror store, the original's load
/// of a line word whose guard word differs is a broken promise.
#[test]
fn unmirrored_line_breaks_the_promise() {
    let m = module(false, true);
    let r = run(&m, (0, 0));
    let broken = r.iter().find_map(|x| match x {
        Err(Trap::Fact(e)) => Some(e.clone()),
        _ => None,
    });
    assert!(broken.is_some_and(|e| e.contains("guard")), "{r:?}");
}
