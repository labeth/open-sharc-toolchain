// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Loop memory promotion around calls: a `call.nomem` (a libm function declared
//! `__attribute__((const))`) touches no program memory, so the loop's struct words stay in
//! registers across it; an ordinary call keeps them in memory.

use sir::{Opcode, Space, Val};

/// Writes `ws` to the global `@s`.
fn put(it: &mut sir::Interp, ws: &[u32]) {
    let a = it.addr_of("s").unwrap();
    for (k, w) in ws.iter().enumerate() {
        it.mem(Space::Dm).write(a + k as u32, *w);
    }
}

/// `s[0] = g(s[0]) + 1` for `n` iterations; `g` is called with the flag `flag`.
fn call_loop_src(flag: &str) -> String {
    format!(
        "global @s: dm 2
func @g(i32) -> i32 {{
bb0(%0: i32):
  %1: i32 = const 3
  %2: i32 = mul %0, %1
  ret %2
}}
func @f(i32) -> i32 export {{
bb0(%0: i32):
  %1: ptr.dm = addr @s
  %2: i32 = const 0
  %3: i32 = const 1
  br bb1(%2)
bb1(%5: i32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb3()
bb2():
  %8: i32 = load %1
  %9: i32 = call{flag} @g(%8)
  %10: i32 = add %9, %3
  store %1, %10
  %15: i32 = add %5, %3
  br bb1(%15)
bb3():
  %16: i32 = load %1
  ret %16
}}
"
    )
}

/// Loads and stores in the loop body block `bb2` of `@f`.
fn body_accesses(m: &sir::Module) -> usize {
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    f.blocks
        .iter()
        .skip(1)
        .filter(|b| b.insts.iter().any(|i| i.op == Opcode::Call))
        .flat_map(|b| b.insts.iter())
        .filter(|i| matches!(i.op, Opcode::Load | Opcode::Store))
        .count()
}

// TRLC-LINKS: REQ-TC-143
#[test]
fn nomem_call_keeps_promotion() {
    for (flag, promoted) in [("", false), (".nomem", true)] {
        let m0 = sir::parse_module(&call_loop_src(flag)).unwrap();
        let mut m1 = m0.clone();
        let fi = m1.funcs.iter().position(|f| f.name == "f").unwrap();
        sir::opt::promote_loop_memory(&mut m1.funcs[fi]);
        sir::verify_module(&m1).unwrap();
        assert_eq!(body_accesses(&m1) == 0, promoted, "flag {flag:?}\n{m1}");
        for n in [0u32, 1, 5] {
            let run = |m: &sir::Module| {
                let mut it = sir::Interp::new(m);
                let r = it.call("f", &[Val::W(n)]).unwrap();
                (r, it.read_global("s", 2).unwrap())
            };
            assert_eq!(run(&m0), run(&m1), "flag {flag:?} n {n}");
        }
    }
}

// TRLC-LINKS: REQ-TC-143
#[test]
fn nomem_call_keeps_known_loads() {
    let src = |flag: &str| {
        format!(
            "extern func @g(i32) -> i32
func @f(ptr.dm) -> i32 export {{
bb0(%0: ptr.dm):
  %1: i32 = load %0
  %2: i32 = call{flag} @g(%1)
  %3: i32 = load %0
  %4: i32 = add %2, %3
  ret %4
}}
"
        )
    };
    for (flag, loads) in [("", 2), (".nomem", 1)] {
        let mut m = sir::parse_module(&src(flag)).unwrap();
        sir::opt::load_cse(&mut m.funcs[0]);
        sir::opt::dce(&mut m.funcs[0]);
        let n = m.funcs[0].blocks[0]
            .insts
            .iter()
            .filter(|i| i.op == Opcode::Load)
            .count();
        assert_eq!(n, loads, "flag {flag:?}\n{m}");
    }
}

// TRLC-LINKS: REQ-TC-143
#[test]
fn nomem_text_round_trip_and_verify() {
    let m = sir::parse_module(&call_loop_src(".nomem")).unwrap();
    let text = m.to_string();
    assert!(text.contains("call.nomem @g"), "{text}");
    assert_eq!(sir::parse_module(&text).unwrap().to_string(), text);
    let bad = "func @f(i32) -> i32 export {
bb0(%0: i32):
  %1: i32 = add.nomem %0, %0
  ret %1
}
";
    let m = sir::parse_module(bad).unwrap();
    assert!(sir::verify_module(&m).is_err());
}

/// A word at `s[0]` beside a 48-word buffer at `s[1..]`, stored at index `idx` (SIR lines
/// computing `%30` from the loop counter `%5` and `%20`).
fn indexed_src(attrs: &str, idx: &str) -> String {
    format!(
        "global @s: dm 49
func @f(i32, i32) -> i32 export {attrs} {{
bb0(%0: i32, %20: i32):
  %1: ptr.dm = addr @s
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 48
  %6: i32 = const 47
  %9: ptr.dm = ptradd %1, %3
  br bb1(%2)
bb1(%5: i32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb3()
bb2():
  %8: i32 = load %1
  %10: i32 = add %8, %20
{idx}
  %31: ptr.dm = ptradd %9, %30
  store %31, %5
  store %1, %10
  %15: i32 = add %5, %3
  br bb1(%15)
bb3():
  ret %2
}}
"
    )
}

/// Loads of `@s[0]` left in the loop body after promotion.
fn promoted(src: &str) -> bool {
    let m0 = sir::parse_module(src).unwrap();
    let mut m1 = m0.clone();
    sir::opt::promote_loop_memory(&mut m1.funcs[0]);
    sir::verify_module(&m1).unwrap();
    for n in [0u32, 1, 9] {
        for p0 in [0u32, 5, 47, 1000, 0x8000_0000] {
            let run = |m: &sir::Module| {
                let mut it = sir::Interp::new(m);
                put(&mut it, &[p0]);
                let r = it.call("f", &[Val::W(n), Val::W(7)]).unwrap();
                (r, it.read_global("s", 49).unwrap())
            };
            assert_eq!(run(&m0), run(&m1), "n {n} p0 {p0}\n{m1}");
        }
    }
    let body = &m1.funcs[0].blocks[2];
    !body.insts.iter().any(|i| i.op == Opcode::Load)
}

// TRLC-LINKS: REQ-TC-144
#[test]
fn index_ranges_prove_struct_words_disjoint() {
    let clamp = "  %21: i1 = cmp.lt %10, %2
  %22: i32 = select %21, %2, %10
  %23: i1 = cmp.gt %22, %6
  %30: i32 = select %23, %6, %22";
    // `x < 0 ? 0 : x > 47 ? 47 : x` (r8's clampi): the outer compare narrows the inner arm.
    let nested = "  %21: i1 = cmp.gt %10, %6
  %22: i32 = select %21, %6, %10
  %23: i1 = cmp.lt %10, %2
  %30: i32 = select %23, %2, %22";
    let urem = "  %21: u32 = bitcast %10
  %22: u32 = const 48
  %23: u32 = rem %21, %22
  %30: i32 = bitcast %23";
    let mask = "  %30: i32 = and %10, %6";
    // Signed remainder: -47..47 reaches s[0] from s[1].
    let srem = "  %30: i32 = rem %10, %4";
    // A mask of -1 bounds nothing; one too wide reaches past the buffer (harmless here,
    // but s[0] is below it: still disjoint) - use an offset back to s[0].
    let back = "  %21: i32 = and %10, %6
  %22: i32 = const -1
  %30: i32 = add %21, %22";
    // Scaled by two (two-word elements): 0..94 reaches s[0] only from below; disjoint.
    let scaled = "  %21: i32 = and %10, %6
  %30: i32 = shl %21, %3";
    for (idx, want) in [
        (clamp, true),
        (nested, true),
        (urem, true),
        (mask, true),
        (srem, false),
        (back, false),
        (scaled, true),
    ] {
        assert_eq!(promoted(&indexed_src("", idx)), want, "{idx}");
        // `-fno-index-spans`: as before (no ranges).
        assert!(!promoted(&indexed_src("no_index_spans", idx)), "{idx}");
    }
}

/// `s0 = s0 * g + k + s1; s1 = old s0` for `n` iterations (`g = s[2]` read-only).
const SHIFT_SRC: &str = "global @s: dm 4
func @f(i32, i32) -> i32 export {
bb0(%0: i32, %1: i32):
  %2: ptr.dm = addr @s
  %3: i32 = const 0
  %4: i32 = const 1
  %5: ptr.dm = ptradd %2, %4
  %40: i32 = const 2
  %6: ptr.dm = ptradd %2, %40
  br bb1(%3)
bb1(%7: i32):
  %8: i1 = cmp.lt %7, %0
  cbr %8, bb2(), bb3()
bb2():
  %9: i32 = load %2
  %10: i32 = load %5
  %11: i32 = load %6
  %12: i32 = mul %9, %11
  %13: i32 = add %12, %1
  %14: i32 = add %13, %10
  store %5, %9
  store %2, %14
  %15: i32 = add %7, %4
  br bb1(%15)
bb3():
  %16: i32 = load %2
  ret %16
}
";

// TRLC-LINKS: REQ-TC-145
#[test]
fn demotion_restores_homes_exactly() {
    let m0 = sir::parse_module(SHIFT_SRC).unwrap();
    let mut m1 = m0.clone();
    sir::opt::promote_loop_memory(&mut m1.funcs[0]);
    let params = |m: &sir::Module| m.funcs[0].blocks[1].params.len();
    assert_eq!(params(&m1), 3, "{m1}");
    let mut m2 = m1.clone();
    sir::demote::demote_with_budget(&mut m2.funcs[0], 0);
    sir::opt::dce(&mut m2.funcs[0]);
    sir::verify_module(&m2).unwrap_or_else(|e| panic!("{e}\n{m2}"));
    // Both carried homes went back to memory; only the counter is a parameter.
    assert_eq!(params(&m2), 1, "{m2}");
    // A generous budget changes nothing.
    let mut m3 = m1.clone();
    sir::demote::demote_with_budget(&mut m3.funcs[0], 16);
    assert_eq!(m3.to_string(), m1.to_string());
    for n in [0u32, 1, 2, 7] {
        for init in [[0u32, 0, 0, 0], [3, 5, 7, 9], [u32::MAX, 1, 2, 0]] {
            let run = |m: &sir::Module| {
                let mut it = sir::Interp::new(m);
                put(&mut it, &init);
                let r = it.call("f", &[Val::W(n), Val::W(11)]).unwrap();
                (r, it.read_global("s", 4).unwrap())
            };
            assert_eq!(run(&m0), run(&m2), "n {n} init {init:?}\n{m2}");
        }
    }
}

// TRLC-LINKS: REQ-TC-145
#[test]
fn demotion_keeps_words_an_access_may_hit() {
    // A store through the pointer argument may hit s[0]: promotion does not apply, and
    // demotion finds no home (the preheader load is not a promoted word's).
    let src = "global @s: dm 2
func @f(i32, ptr.dm) -> i32 export {
bb0(%0: i32, %1: ptr.dm):
  %2: ptr.dm = addr @s
  %3: i32 = const 0
  %4: i32 = const 1
  %9: i32 = load %2
  br bb1(%3, %9)
bb1(%7: i32, %10: i32):
  %8: i1 = cmp.lt %7, %0
  cbr %8, bb2(), bb3()
bb2():
  %11: i32 = add %10, %4
  store %1, %11
  %15: i32 = add %7, %4
  br bb1(%15, %11)
bb3():
  ret %10
}
";
    let m0 = sir::parse_module(src).unwrap();
    let mut m1 = m0.clone();
    sir::demote::demote_with_budget(&mut m1.funcs[0], 0);
    assert_eq!(m1.to_string(), m0.to_string());
}

// TRLC-LINKS: REQ-TC-515
/// The `private` marks of a loop header (loop versioning's words, for the backend's spill to
/// home) survive the text form.
#[test]
fn private_marks_round_trip() {
    let src = "func @f(ptr.dm, i32) export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  br bb1(%2)
bb1(%3: i32) private %0 15 loads private %0 7:
  %4: i32 = const 1
  %5: i32 = add %3, %4
  %6: i1 = cmp.lt %5, %1
  cbr %6, bb1(%5), bb2()
bb2():
  ret
}
";
    let m = sir::parse_module(src).unwrap();
    let f = m.func("@f").or_else(|| m.func("f")).unwrap();
    let w = &f.blocks[1].private;
    assert_eq!(w.len(), 2);
    assert!(w[0].loads && w[0].off == 15 && !w[1].loads && w[1].off == 7);
    let text = m.to_string();
    assert!(text.contains("private %0 15 loads private %0 7:"), "{text}");
    assert_eq!(sir::parse_module(&text).unwrap().to_string(), text);
}

/// `n` iterations of: `s[i & 63] = i` (an indexed store into a 64-word array at `s[0]`) and
/// `s[w] += k` for 50 words `w` at offsets `100 + stride * j`, so that promotion has to prove
/// the words disjoint from the array with the index range, beside more words than
/// `SIR_SPAN_PRESSURE` allows.
fn spread_src(stride: usize) -> String {
    let words = 50;
    let mut pre = String::new();
    let mut body = String::new();
    for j in 0..words {
        let (c, p, v, s) = (1000 + j, 2000 + j, 3000 + j, 4000 + j);
        pre += &format!(
            "  %{c}: i32 = const {}\n  %{p}: ptr.dm = ptradd %1, %{c}\n",
            100 + stride * j
        );
        body +=
            &format!("  %{v}: i32 = load %{p}\n  %{s}: i32 = add %{v}, %20\n  store %{p}, %{s}\n");
    }
    format!(
        "global @s: dm {size}
func @f(i32, i32) -> i32 export {{
bb0(%0: i32, %20: i32):
  %1: ptr.dm = addr @s
  %2: i32 = const 0
  %3: i32 = const 1
  %6: i32 = const 63
{pre}  br bb1(%2)
bb1(%5: i32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb3()
bb2():
  %30: i32 = and %5, %6
  %31: ptr.dm = ptradd %1, %30
  store %31, %5
{body}  %15: i32 = add %5, %3
  br bb1(%15)
bb3():
  ret %2
}}
",
        size = 101 + stride * words
    )
}

/// Loads left in the loop body after promotion of [`spread_src`], with the interpreter
/// agreeing with the original.
fn spread_loads(stride: usize) -> usize {
    let src = spread_src(stride);
    let m0 = sir::parse_module(&src).unwrap();
    let mut m1 = m0.clone();
    sir::opt::promote_loop_memory(&mut m1.funcs[0]);
    sir::verify_module(&m1).unwrap();
    let size = 101 + stride as u32 * 50;
    for n in [0u32, 1, 70] {
        let run = |m: &sir::Module| {
            let mut it = sir::Interp::new(m);
            put(&mut it, &(0..size).map(|k| k * 3).collect::<Vec<u32>>());
            let r = it.call("f", &[Val::W(n), Val::W(7)]).unwrap();
            (r, it.read_global("s", size).unwrap())
        };
        assert_eq!(run(&m0), run(&m1), "n {n}\n{m1}");
    }
    let body = &m1.funcs[0].blocks[2];
    body.insts.iter().filter(|i| i.op == Opcode::Load).count()
}

// TRLC-LINKS: REQ-TC-144, REQ-TC-695
#[test]
fn scattered_words_are_promoted_under_pressure() {
    // 50 words in one or two 64-word spans: index windows reach them, they stay in memory.
    assert_eq!(spread_loads(1), 50);
    // 50 words 64 apart: no windows reach them, promotion keeps them in registers.
    assert_eq!(spread_loads(64), 0);
}
