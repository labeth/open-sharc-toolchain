// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Ring-buffer idioms to `circ` values (`sir::ring`): masked indices with offsets and
//! steps up and down, two rings in one loop, against the original through the interpreter
//! at many entry positions; the shapes left alone.

use sir::interp::Val;
use sir::Opcode;

/// A ring shape: mask, step, the two read offsets, and whether `-fcircbuf` is on.
#[derive(Clone, Copy)]
struct Shape {
    m: i64,
    s: i64,
    k: [i64; 2],
    on: bool,
}

/// A loop over `n` trips reading `buf[(p + K1) & M]` and `buf[(p + K2) & M]`, writing
/// `buf[p & M]`, with `p += S` per trip; returns a hash of the values read.
fn src(sh: Shape) -> String {
    let Shape {
        m,
        s,
        k: [k1, k2],
        on,
    } = sh;
    let attrs = if on { "circbuf" } else { "" };
    format!(
        "global @buf: dm 64
func @f(i32, i32) -> i32 export {attrs} {{
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %3: ptr.dm = addr @buf
  %4: i32 = const {m}
  %5: i32 = const {s}
  %6: i32 = const {k1}
  %7: i32 = const {k2}
  %8: i32 = const 1
  %9: i32 = const 31
  br bb1(%2, %0, %2)
bb1(%10: i32, %11: i32, %12: i32):
  %13: i1 = cmp.lt %10, %1
  cbr %13, bb2(), bb3()
bb2():
  %14: i32 = add %11, %6
  %15: i32 = and %14, %4
  %16: ptr.dm = ptradd %3, %15
  %17: i32 = load %16
  %18: i32 = add %11, %7
  %19: i32 = and %18, %4
  %20: ptr.dm = ptradd %3, %19
  %21: i32 = load %20
  %22: i32 = mul %12, %9
  %23: i32 = add %22, %17
  %24: i32 = mul %23, %9
  %25: i32 = add %24, %21
  %26: i32 = and %11, %4
  %27: ptr.dm = ptradd %3, %26
  store %27, %10
  %28: i32 = add %11, %5
  %29: i32 = add %10, %8
  br bb1(%29, %28, %25)
bb3():
  ret %12
}}
"
    )
}

fn circ_count(m: &sir::Module) -> usize {
    m.funcs[0]
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == Opcode::CircPtr)
        .count()
}

/// Converts and compares with the original at entry positions around 0 and the int limits.
fn check(m: i64, s: i64, k: [i64; 2]) -> sir::Module {
    let on = true;
    let m0 = sir::parse_module(&src(Shape { m, s, k, on })).unwrap();
    let mut m1 = m0.clone();
    assert!(sir::ring::ring_idioms(&mut m1.funcs[0]), "{}", m1);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    for p0 in [0i32, 1, 5, -1, -7, 63, 64, 1000, i32::MAX - 3, i32::MIN + 2] {
        for n in [0u32, 1, 3, 40] {
            let args = [Val::W(p0 as u32), Val::W(n)];
            let a = sir::Interp::new(&m0).call("f", &args).unwrap();
            let b = sir::Interp::new(&m1).call("f", &args).unwrap();
            assert_eq!(a, b, "m={} s={} k={:?} p0={} n={}\n{}", m, s, k, p0, n, m1);
        }
    }
    m1
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-215
#[test]
fn masked_ring_with_offsets() {
    let m = check(15, 1, [0, -1]);
    assert_eq!(circ_count(&m), 3, "{}", m);
    check(15, 1, [-3, 2]);
    check(31, -1, [1, -15]);
    check(7, 3, [0, 5]);
    check(63, -5, [-1, 1]);
    check(1, 1, [0, 1]);
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-215
#[test]
fn shapes_left_alone() {
    // Not a power of two minus one; a step as long as the ring; an offset as long; and no
    // `-fcircbuf`.
    let off = |m, s, k| Shape { m, s, k, on: true };
    for sh in [
        off(14, 1, [0, 1]),
        off(15, 16, [0, 1]),
        Shape {
            on: false,
            ..off(15, 1, [0, 1])
        },
    ] {
        let mut m1 = sir::parse_module(&src(sh)).unwrap();
        sir::ring::ring_idioms(&mut m1.funcs[0]);
        assert_eq!(circ_count(&m1), 0, "{}", m1);
    }
}

/// `src` with the position kept masked on the back edge, `p = (p + S) & step_mask`.
fn masked_step_src(sh: Shape, step_mask: i64) -> String {
    src(sh)
        .replace(
            "  %29: i32 = add %10, %8\n",
            &format!("  %29: i32 = add %10, %8\n  %30: i32 = const {step_mask}\n  %31: i32 = and %28, %30\n"),
        )
        .replace("br bb1(%29, %28, %25)", "br bb1(%29, %31, %25)")
}

/// `f(p0, n)` of `m0` and `m1` agree at entry positions around 0 and the int limits.
fn same_results(m0: &sir::Module, m1: &sir::Module) {
    let p0s = [0i32, 1, 5, -1, -7, 63, 64, 1000, i32::MAX - 3, i32::MIN + 2];
    let cases = p0s.iter().flat_map(|p| [0u32, 1, 3, 40].map(|n| (*p, n)));
    for (p0, n) in cases {
        let args = [Val::W(p0 as u32), Val::W(n)];
        let a = sir::Interp::new(m0).call("f", &args).unwrap();
        let b = sir::Interp::new(m1).call("f", &args).unwrap();
        assert_eq!(a, b, "p0={} n={}\n{}", p0, n, m1);
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-215
#[test]
fn masked_position_steps() {
    // Masks of the step at least the accesses' (`w = (w + 1) & m` with `buf[(w - k) & m]`),
    // against the original at many entry positions; a smaller step mask stays alone.
    for (m, sm, s, k) in [
        (15, 15, 1, [0, -1]),
        (15, 63, -3, [2, -5]),
        (7, 7, 7, [-7, 3]),
    ] {
        let sh = Shape { m, s, k, on: true };
        let m0 = sir::parse_module(&masked_step_src(sh, sm)).unwrap();
        let mut m1 = m0.clone();
        assert!(sir::ring::ring_idioms(&mut m1.funcs[0]), "{}", m1);
        sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
        same_results(&m0, &m1);
    }
    let sh = Shape {
        m: 15,
        s: 1,
        k: [0, 1],
        on: true,
    };
    let mut m1 = sir::parse_module(&masked_step_src(sh, 7)).unwrap();
    sir::ring::ring_idioms(&mut m1.funcs[0]);
    assert_eq!(circ_count(&m1), 0, "{}", m1);
}

/// A position word beside a ring in one object (`s->pos`, `s->buf[(pos + 1) & 63]`): with
/// `-fcircbuf` (or by default: index spans) the ring's masked stores provably miss the word
/// (offsets 1..64), so promotion keeps the position in a register and ring_idioms sees it;
/// with `-fno-index-spans`, the loop is left as it was. Equal to the original through the interpreter either way.
fn beside_src(on: bool) -> String {
    let attrs = if on { "circbuf" } else { "no_index_spans" };
    format!(
        "global @s: dm 65
func @f(i32, i32) -> i32 export {attrs} {{
bb0(%0: i32, %20: i32):
  %1: ptr.dm = addr @s
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 63
  store %1, %20
  br bb1(%2, %2)
bb1(%5: i32, %6: i32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb3()
bb2():
  %8: i32 = load %1
  %9: ptr.dm = ptradd %1, %3
  %10: i32 = add %8, %3
  %11: i32 = and %10, %4
  %12: ptr.dm = ptradd %9, %11
  %13: i32 = load %12
  %14: i32 = add %6, %13
  store %12, %5
  store %1, %10
  %15: i32 = add %5, %3
  br bb1(%15, %14)
bb3():
  ret %6
}}
"
    )
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn ring_beside_its_position_is_promoted() {
    let loads_in_loop = |m: &sir::Module| {
        m.funcs[0]
            .blocks
            .iter()
            .skip(1)
            .flat_map(|b| b.insts.iter())
            .filter(|i| i.op == Opcode::Load)
            .count()
    };
    for on in [false, true] {
        let m0 = sir::parse_module(&beside_src(on)).unwrap();
        let mut m1 = m0.clone();
        sir::opt::promote_loop_memory(&mut m1.funcs[0]);
        sir::verify_module(&m1).unwrap();
        // The position load leaves the loop unless `-fno-index-spans`.
        assert_eq!(loads_in_loop(&m1), if on { 1 } else { 2 }, "{}", m1);
        let cases = [0u32, 1, 7, 100].map(|n| [0u32, 62, 63, 1000].map(|p0| (n, p0)));
        for (n, p0) in cases.into_iter().flatten() {
            let run = |m: &sir::Module| {
                let mut it = sir::Interp::new(m);
                let r = it.call("f", &[Val::W(n), Val::W(p0)]).unwrap();
                (r, it.read_global("s", 65).unwrap())
            };
            assert_eq!(run(&m0), run(&m1), "on {} n {} p0 {}", on, n, p0);
        }
    }
}
