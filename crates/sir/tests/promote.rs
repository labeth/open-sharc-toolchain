// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Loop memory promotion around calls: a `call.nomem` (a libm function declared
//! `__attribute__((const))`) touches no program memory, so the loop's struct words stay in
//! registers across it; an ordinary call keeps them in memory.

use sir::{Opcode, Space, Val};

// TRLC-LINKS: REQ-TC-213
#[test]
fn incoming_mode_can_be_hoisted_past_local_but_not_caller_stores() {
    for (dest, hoisted) in [("%2", true), ("%1", false)] {
        let mut m = sir::parse_module(&format!(
            "func @f(ptr.dm, ptr.dm) -> i32 export {{
bb0(%0: ptr.dm, %1: ptr.dm):
  %2: ptr.dm = stack 2
  %3: i32 = const 0
  %4: i32 = const 1
  %5: i32 = const 8
  br bb1(%3)
bb1(%6: i32):
  %7: i32 = load %0
  %8: i1 = cmp.lt %6, %5
  cbr %8, bb2(), bb3()
bb2():
  %9: i32 = and %6, %4
  %10: ptr.dm = ptradd {dest}, %9
  store %10, %6
  %11: i32 = add %6, %4
  br bb1(%11)
bb3():
  ret %7
}}"
        ))
        .unwrap();
        sir::opt::promote_loop_memory(&mut m.funcs[0]);
        sir::verify_module(&m).unwrap();
        assert_eq!(
            m.funcs[0].blocks[0]
                .insts
                .iter()
                .any(|i| i.op == Opcode::Load),
            hoisted,
            "{m}"
        );
    }
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
#[test]
fn guarded_tap_shares_only_an_unchanged_index() {
    // A store through the buffer could also change the index via an alias.
    for (update, loads) in [("", 2), ("store %0, %4", 3)] {
        let mut m = sir::parse_module(&format!(
            "func @tap(ptr.dm, ptr.dm, i1) export {{
bb0(%0: ptr.dm, %1: ptr.dm, %2: i1):
  %3: i32 = const 0
  %4: i32 = const 1
  cbr %2, bb1(), bb2()
bb1():
  %5: i32 = load %1
  %6: ptr.dm = ptradd %0, %5
  %7: i32 = load %6
  br bb3(%7)
bb2():
  br bb3(%3)
bb3(%8: i32):
  {update}
  %9: i32 = load %1
  %10: ptr.dm = ptradd %0, %9
  %11: i32 = add %8, %4
  store %10, %11
  ret
}}"
        ))
        .unwrap();
        sir::opt::optimize(&mut m);
        sir::verify_module(&m).unwrap();
        let count = m.funcs[0]
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter(|i| i.op == Opcode::Load)
            .count();
        assert_eq!(count, loads, "{m}");
    }
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
#[test]
fn wrap_uses_the_unconditional_length_only_when_unchanged() {
    for (read, update, loads) in [
        ("load", "", 1),
        ("load.vol", "", 2),
        ("load", "store %2, %1", 2),
    ] {
        let mut m = sir::parse_module(&format!(
            "func @wrap(ptr.dm, i32, ptr.dm) -> i32 export {{
bb0(%0: ptr.dm, %1: i32, %2: ptr.dm):
  %3: i32 = const 0
  %4: i1 = cmp.lt %1, %3
  cbr %4, bb1(), bb2(%1)
bb1():
  %5: i32 = const 1
  %6: ptr.dm = ptradd %0, %5
  %7: i32 = {read} %6
  %8: i32 = add %1, %7
  br bb2(%8)
bb2(%9: i32):
  {update}
  %10: i32 = const 1
  %11: ptr.dm = ptradd %0, %10
  %12: i32 = load %11
  %13: i32 = sub %9, %12
  ret %13
}}"
        ))
        .unwrap();
        sir::opt::optimize(&mut m);
        sir::verify_module(&m).unwrap();
        assert_eq!(
            m.funcs[0]
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter(|i| i.op == Opcode::Load)
                .count(),
            loads,
            "{m}"
        );
    }
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
#[test]
fn conditional_reset_reads_the_right_limit() {
    let src = "global @s: dm 2 = [9, 5] export
func @f(i32) export {
bb0(%0: i32):
  %1: ptr.dm = addr @s
  %2: i32 = const 1
  %3: ptr.dm = ptradd %1, %2
  %4: i32 = const 0
  store %1, %0
  %5: i32 = load %3
  %6: i1 = cmp.ge %0, %5
  cbr %6, bb1(), bb2()
bb1():
  store %1, %4
  br bb2()
bb2():
  ret
}";
    for (limit, expected) in [("%3", [4, 0]), ("%1", [0, 0])] {
        let mut m = sir::parse_module(&src.replace("load %3", &format!("load {limit}"))).unwrap();
        sir::opt::optimize(&mut m);
        sir::verify_module(&m).unwrap();
        if limit == "%3" {
            assert_eq!(
                m.funcs[0]
                    .blocks
                    .iter()
                    .flat_map(|b| &b.insts)
                    .filter(|i| i.op == Opcode::Store)
                    .count(),
                1,
                "{m}"
            );
        }
        for (next, head) in [4, 5].into_iter().zip(expected) {
            let mut it = sir::Interp::new(&m);
            it.call("f", &[Val::W(next)]).unwrap();
            assert_eq!(it.read_global("s", 2).unwrap(), [head, 5]);
        }
    }
}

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

// TRLC-LINKS: REQ-TC-204
#[test]
fn constant_fields_promote_without_unrolling_the_sample_loop() {
    let mut m = sir::parse_module(
        "func @f(i32) -> i32 export {
bb0(%0: i32):
  %1: ptr.dm = stack 2
  %2: i32 = const 1
  %3: ptr.dm = ptradd %1, %2
  %4: i32 = const 0
  store %1, %4
  store %3, %2
  br bb1(%4)
bb1(%5: i32):
  %6: i1 = cmp.lt %5, %0
  cbr %6, bb2(), bb3()
bb2():
  %7: i32 = load %1
  %8: i32 = load %3
  %9: i32 = add %7, %8
  store %1, %8
  store %3, %9
  %10: i32 = add %5, %2
  br bb1(%10)
bb3():
  %11: i32 = load %1
  ret %11
}",
    )
    .unwrap();
    sir::opt::optimize(&mut m);
    sir::verify_module(&m).unwrap();
    assert!(!m.funcs[0]
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .any(|i| i.op == Opcode::Stack));
    for (n, result) in [(0, 0), (1, 1), (8, 21)] {
        assert_eq!(
            sir::Interp::new(&m).call("f", &[Val::W(n)]).unwrap(),
            Some(Val::W(result))
        );
    }
}

// TRLC-LINKS: REQ-TC-143
#[test]
fn repeated_unsigned_index_reuses_load_until_a_possible_alias_store() {
    let mut m = sir::parse_module(
        "global @s: dm 2
func @f(ptr.dm, u32, i32) -> i32 export {
bb0(%0: ptr.dm, %1: u32, %2: i32):
  %3: i32 = conv %1
  %4: ptr.dm = ptradd %0, %3
  %5: i32 = load %4
  %6: i32 = conv %1
  %7: ptr.dm = ptradd %0, %6
  %8: i32 = load %7
  %9: i32 = add %5, %8
  %10: ptr.dm = ptradd %0, %2
  store %10, %9
  %11: i32 = load %4
  %12: i32 = add %9, %11
  ret %12
}",
    )
    .unwrap();
    sir::opt::load_cse(&mut m.funcs[0]);
    sir::opt::dce(&mut m.funcs[0]);
    sir::verify_module(&m).unwrap();
    let body = &m.funcs[0].blocks[0].insts;
    assert_eq!(body.iter().filter(|i| i.op == Opcode::Load).count(), 2);
    for (index, expected) in [(0, 21), (1, 28)] {
        let mut it = sir::Interp::new(&m);
        put(&mut it, &[3, 7]);
        let base = it.addr_of("s").unwrap();
        let value = it
            .call("f", &[Val::W(base), Val::W(1), Val::W(index)])
            .unwrap();
        assert_eq!(value, Some(Val::W(expected)));
    }
}

/// Loads of `@s` at index `%0` around a store at index `%0 + %1`, below the guard `0 < %1`.
const GUARDED_INDEX: &str = "global @s: dm 6 = [2, 3, 5, 7, 11, 13]
func @f(u32, u32) -> i32 export {
bb0(%0: u32, %1: u32):
  %2: ptr.dm = addr @s
  %3: u32 = const 0
  %4: i1 = cmp.lt %3, %1
  cbr %4, bb1(), bb2()
bb1():
  %5: u32 = add %0, %1
  %6: i32 = conv %5
  %7: ptr.dm = ptradd %2, %6
  %8: i32 = conv %0
  %9: ptr.dm = ptradd %2, %8
  %10: i32 = const 2
  %11: ptr.dm = ptradd %2, %10
  %12: ptr.dm = ptradd %11, %8
  %13: i32 = load %9
  %14: i32 = load %12
  store %7, %10
  %15: i32 = load %9
  %16: i32 = load %12
  %17: i32 = add %13, %14
  %18: i32 = sub %15, %16
  %19: i32 = add %17, %18
  ret %19
bb2():
  %20: i32 = const 0
  ret %20
}";

// TRLC-LINKS: REQ-TC-143
#[test]
fn guarded_index_distance_excludes_only_disjoint_words() {
    for (cond, loads, delta, expected) in [
        ("lt", 3, 2, 11),
        ("lt", 3, 1, 6),
        ("lt", 3, u32::MAX, 6), // 1 + delta wraps to word zero
        ("le", 4, 0, 5),
    ] {
        let mut m =
            sir::parse_module(&GUARDED_INDEX.replace("cmp.lt", &format!("cmp.{cond}"))).unwrap();
        sir::opt::load_cse(&mut m.funcs[0]);
        sir::opt::dce(&mut m.funcs[0]);
        sir::verify_module(&m).unwrap();
        let body = &m.funcs[0].blocks[1].insts;
        assert_eq!(body.iter().filter(|i| i.op == Opcode::Load).count(), loads);
        assert_eq!(
            sir::Interp::new(&m)
                .call("f", &[Val::W(1), Val::W(delta)])
                .unwrap(),
            Some(Val::W(expected))
        );
    }
}

// TRLC-LINKS: REQ-TC-143
#[test]
fn scaled_rows_share_fields_but_not_distinct_strides() {
    let mut m = sir::parse_module(
        "global @s: dm 6
func @f(ptr.dm, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 2
  %3: i32 = mul %1, %2
  %4: ptr.dm = ptradd %0, %3
  %5: i32 = const 1
  %6: ptr.dm = ptradd %4, %5
  %7: i32 = load %6
  %8: i32 = const 2
  %9: i32 = mul %1, %8
  %10: ptr.dm = ptradd %0, %9
  store %10, %7
  %11: ptr.dm = ptradd %10, %5
  %12: i32 = load %11
  %13: i32 = const 4
  %14: i32 = mul %1, %13
  %15: ptr.dm = ptradd %0, %14
  %16: i32 = load %15
  %17: i32 = sub %12, %16
  ret %17
}",
    )
    .unwrap();
    sir::opt::load_cse(&mut m.funcs[0]);
    sir::opt::dce(&mut m.funcs[0]);
    sir::verify_module(&m).unwrap();
    let body = &m.funcs[0].blocks[0].insts;
    assert_eq!(body.iter().filter(|i| i.op == Opcode::Load).count(), 2);
    let mut it = sir::Interp::new(&m);
    put(&mut it, &[1, 2, 3, 11, 5, 6]);
    let base = it.addr_of("s").unwrap();
    assert_eq!(
        it.call("f", &[Val::W(base), Val::W(1)]).unwrap(),
        Some(Val::W(6))
    );
}

// TRLC-LINKS: REQ-TC-143
#[test]
fn guard_load_is_available_on_the_update_edge_but_not_at_the_join() {
    let module = sir::parse_module(
        "func @f(ptr.dm, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = load %0
  %3: i1 = cmp.lt %2, %1
  cbr %3, bb1(), bb2()
bb1():
  %4: i32 = load %0
  %5: i32 = add %4, %1
  store %0, %5
  br bb2()
bb2():
  %6: i32 = load %0
  ret %6
}",
    )
    .unwrap();
    for heat in [None, Some(100)] {
        let mut m = module.clone();
        m.funcs[0].attrs.heat = heat;
        sir::opt::load_cse(&mut m.funcs[0]);
        sir::opt::dce(&mut m.funcs[0]);
        sir::verify_module(&m).unwrap();
        let loads = |b: usize| {
            m.funcs[0].blocks[b]
                .insts
                .iter()
                .any(|i| i.op == Opcode::Load)
        };
        assert!(loads(0) && !loads(1) && loads(2), "{m}");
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
fn unsigned_guard_bounds_only_the_taken_index() {
    // The last store is s[6]. Moving the field one word back makes it alias.
    for (field, want) in [(7, true), (6, false)] {
        let src = format!(
            "global @s: dm 49
func @f(u32, u32) -> u32 export {{
bb0(%0: u32, %1: u32):
  %2: ptr.dm = addr @s
  %3: i32 = const {field}
  %4: ptr.dm = ptradd %2, %3
  %5: u32 = const 4
  %6: u32 = const 1
  %7: i32 = const 2
  br bb1(%0)
bb1(%8: u32):
  %9: i1 = cmp.lt %8, %5
  cbr %9, bb2(), bb3()
bb2():
  %10: i32 = conv %8
  %11: i32 = mul %10, %7
  %12: ptr.dm = ptradd %2, %11
  %13: u32 = load %4
  %14: u32 = add %13, %1
  store %4, %8
  store %12, %14
  %15: u32 = add %8, %6
  br bb1(%15)
bb3():
  ret %0
}}"
        );
        assert_eq!(promoted(&src), want);
    }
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

// TRLC-LINKS: REQ-TC-213
/// A vector map that stores to `@{dst}` between two loads of `@s`, and a second map.
fn two_maps(dst: &str) -> String {
    format!(
        "global @s: dm 2
global @out: dm 2
func @f() -> i32 export {{
bb0():
  %0: ptr.dm = addr @s
  %1: i32 = load %0
  %2: ptr.dm = addr @{dst}
  %3: i32 = const 0
  %4: i32 = const 1
  br bb1(%3)
bb1(%5: i32):
  %6: i1 = cmp.lt.vector_for %5, %4
  cbr %6, bb2(), bb3()
bb2():
  store %2, %4
  %7: i32 = add %5, %4
  br bb1(%7)
bb3():
  %8: ptr.dm = addr @s
  %9: i32 = load %8
  br bb4(%3)
bb4(%10: i32):
  %11: i1 = cmp.lt.vector_for %10, %4
  cbr %11, bb5(), bb6()
bb5():
  %12: i32 = add %10, %4
  br bb4(%12)
bb6():
  %13: i32 = add %1, %9
  ret %13
}}"
    )
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
#[test]
fn map_setup_reuse_respects_store_aliases() {
    for dst in ["s", "out"] {
        let mut m = sir::parse_module(&two_maps(dst)).unwrap();
        let f = &mut m.funcs[0];
        f.attrs.heat = Some(100);
        sir::opt::load_cse(f);
        sir::opt::dce(f);
        assert_eq!(
            f.blocks[3].insts.iter().any(|i| i.op == Opcode::Load),
            dst == "s"
        );
        sir::verify_module(&m).unwrap();
        let mut it = sir::Interp::new(&m);
        put(&mut it, &[7, 2]);
        assert_eq!(
            it.call("f", &[]).unwrap(),
            Some(Val::W(if dst == "s" { 8 } else { 14 }))
        );
    }
}
