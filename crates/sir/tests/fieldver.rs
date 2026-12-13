// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-MEMOPT
//! Loop versioning on fields read through pointers (`sir::fieldver`): a `dk_pan`-like loop
//! `a->L[i] += a->src[i] * a->g` for `i < a->n` gives the same memory as before the pass for
//! every placement of the output, including outputs that overwrite the struct's own
//! fields (the original loop runs then), and the copy without field reloads runs when the
//! output misses the struct.

use sir::{Space, Val};

/// The struct `a` = {src, L, n, g} at word `A` of `@m`; `@pan(a)` as cfront lowers it.
const SRC: &str = "global @m: dm 96
func @pan(ptr.dm) export {
bb0(%0: ptr.dm):
  %1: i32 = const 1
  %2: i32 = const 2
  %3: i32 = const 3
  %4: u32 = const 0
  %5: u32 = const 1
  %6: ptr.dm = ptradd %0, %1
  %7: ptr.dm = ptradd %0, %2
  %8: ptr.dm = ptradd %0, %3
  br bb1(%4)
bb1(%10: u32):
  %11: u32 = load %7
  %12: i1 = cmp.lt %10, %11
  cbr %12, bb2(), bb3()
bb2():
  %13: ptr.dm = load %0
  %14: i32 = conv %10
  %15: ptr.dm = ptradd %13, %14
  %16: f32 = load %15
  %17: f32 = load %8
  %18: f32 = mul %16, %17
  %19: ptr.dm = load %6
  %20: ptr.dm = ptradd %19, %14
  %21: f32 = load %20
  %22: f32 = add %21, %18
  store %20, %22
  %23: u32 = add %10, %5
  br bb1(%23)
bb3():
  ret
}
";

/// Word of `@m` where the struct starts.
const A: u32 = 40;

/// One placement: the output's word offset from the struct (may be negative or inside
/// it) and the trip count.
type Case = (i32, u32);

/// Runs `@pan` on `m` with the source at word 8 and the output at `A + out`; returns `@m`.
fn run(m: &sir::Module, (out, n): Case) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    let base = it.addr_of("m").unwrap();
    let a = base + A;
    for k in 0..96u32 {
        let x = 0.25f32 * (k as f32) - 3.0;
        it.mem(Space::Dm).write(base + k, x.to_bits());
    }
    let fields = [base + 8, a.wrapping_add_signed(out), n, 0.5f32.to_bits()];
    for (k, w) in fields.iter().enumerate() {
        it.mem(Space::Dm).write(a + k as u32, *w);
    }
    it.call("pan", &[Val::W(a)]).unwrap();
    it.read_global("m", 96).unwrap()
}

/// Placements: apart below and above the struct, ending right before it, starting right
/// after it, overwriting the gain (`a->g`, the original loop must see it change), and the
/// empty and one-trip loops.
const CASES: [Case; 8] = [
    (-30, 4),
    (10, 8),
    (-4, 4),
    (4, 6),
    (3, 4),
    (2, 0),
    (-1, 1),
    (12, 0),
];

// TRLC-LINKS: REQ-TC-390
#[test]
fn versioned_loop_keeps_every_placement() {
    let m0 = sir::parse_module(SRC).unwrap();
    let mut m1 = m0.clone();
    let mut done = std::collections::BTreeSet::new();
    assert!(sir::fieldver::version_field_loops(
        &mut m1.funcs[0],
        &mut done
    ));
    sir::verify_module(&m1).unwrap();
    let mut m2 = m0.clone();
    sir::opt::optimize(&mut m2);
    sir::verify_module(&m2).unwrap();
    for c in CASES {
        let want = run(&m0, c);
        assert_eq!(run(&m1, c), want, "pass alone, case {c:?}\n{m1}");
        assert_eq!(run(&m2, c), want, "pipeline, case {c:?}\n{m2}");
    }
}

// TRLC-LINKS: REQ-TC-390
#[test]
fn profiled_cold_functions_are_not_versioned() {
    // With a profile, only functions with at least 1 % of the cycles pay for the copy.
    for (heat, versioned) in [(None, true), (Some(9), false), (Some(10), true)] {
        let mut m = sir::parse_module(SRC).unwrap();
        m.funcs[0].attrs.heat = heat;
        let mut done = std::collections::BTreeSet::new();
        let changed = sir::fieldver::version_field_loops(&mut m.funcs[0], &mut done);
        assert_eq!(changed, versioned, "heat {heat:?}");
    }
}

/// `@tab(p, n, j)`: the pointer `p` goes into a local table whose address escapes (to
/// `@use`); the loop doubles `tab[j][i]` for `i < n`, reading `tab[j]` every iteration.
const FRAME: &str = "global @m: dm 96
extern func @use(ptr.dm)
func @tab(ptr.dm, u32, i32) export {
bb0(%0: ptr.dm, %1: u32, %5: i32):
  %2: ptr.dm = stack 2
  store %2, %0
  call @use(%2)
  %6: ptr.dm = ptradd %2, %5
  %3: u32 = const 0
  %4: u32 = const 1
  br bb1(%3)
bb1(%10: u32):
  %11: i1 = cmp.lt %10, %1
  cbr %11, bb2(), bb3()
bb2():
  %12: ptr.dm = load %6
  %13: i32 = conv %10
  %14: ptr.dm = ptradd %12, %13
  %15: f32 = load %14
  %16: f32 = add %15, %15
  store %14, %16
  %17: u32 = add %10, %4
  br bb1(%17)
bb3():
  ret
}
";

// TRLC-LINKS: REQ-TC-390
#[test]
fn fields_in_the_functions_own_stack_slots_are_not_versioned() {
    // The copy would only save the reload of `tab[0]`, and timing analysis cannot bound the
    // stores through it against the frame.
    let mut m = sir::parse_module(FRAME).unwrap();
    let mut done = std::collections::BTreeSet::new();
    assert!(!sir::fieldver::version_field_loops(
        &mut m.funcs[0],
        &mut done
    ));
}

/// `@bq(f, y, n)`: `y[i] = f->g * y[i]` for `i < n`; bound and output are arguments, the
/// gain a field the store may hit.
const RELOADS: &str = "global @m: dm 96
func @bq(ptr.dm, ptr.dm, u32) export {
bb0(%0: ptr.dm, %1: ptr.dm, %2: u32):
  %3: u32 = const 0
  %4: u32 = const 1
  br bb1(%3)
bb1(%10: u32):
  %11: i1 = cmp.lt %10, %2
  cbr %11, bb2(), bb3()
bb2():
  %12: i32 = conv %10
  %13: ptr.dm = ptradd %1, %12
  %14: f32 = load %13
  %15: f32 = load %0
  %16: f32 = mul %14, %15
  store %13, %16
  %17: u32 = add %10, %4
  br bb1(%17)
bb3():
  ret
}
";

// TRLC-LINKS: REQ-TC-390
#[test]
fn profiled_loops_that_only_save_reloads_are_not_versioned() {
    // Without a profile the copy drops the reload of `f->g`; with one (a firmware build) only
    // loops whose bound or store base is a field are versioned.
    for (heat, versioned) in [(None, true), (Some(500), false)] {
        let mut m = sir::parse_module(RELOADS).unwrap();
        m.funcs[0].attrs.heat = heat;
        let mut done = std::collections::BTreeSet::new();
        let changed = sir::fieldver::version_field_loops(&mut m.funcs[0], &mut done);
        assert_eq!(changed, versioned, "heat {heat:?}");
    }
}
