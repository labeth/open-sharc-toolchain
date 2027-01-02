// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! If-conversion (`sir::ifconv`): diamonds, triangles, chained clamps and the speculation
//! refusals, each against the original through the interpreter.

use sir::interp::Val;
use sir::{Opcode, Term};

fn selects(m: &sir::Module) -> usize {
    m.funcs[0]
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == Opcode::Select)
        .count()
}

fn branches(m: &sir::Module) -> usize {
    m.funcs[0]
        .blocks
        .iter()
        .filter(|b| matches!(b.term, Term::CondBr(..)))
        .count()
}

/// Converts, verifies and compares with the original on `args`; returns the converted module.
fn conv(src: &str, args: &[Vec<Val>]) -> sir::Module {
    let m0 = sir::parse_module(src).unwrap();
    let mut m1 = m0.clone();
    sir::ifconv::if_convert(&mut m1.funcs[0]);
    sir::opt::remove_unreachable(&mut m1.funcs[0]);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    for a in args {
        let x = sir::Interp::new(&m0).call("f", a).unwrap();
        let y = sir::Interp::new(&m1).call("f", a).unwrap();
        assert_eq!(x, y, "{:?}\n{}", a, m1);
    }
    m1
}

fn floats() -> Vec<Vec<Val>> {
    let v = [
        0.0f32,
        -0.0,
        1.0,
        -1.0,
        0.5,
        2.5,
        -3.0,
        f32::NAN,
        f32::INFINITY,
        -f32::INFINITY,
    ];
    let mut out = Vec::new();
    for a in v {
        for b in v {
            out.push(vec![Val::W(a.to_bits()), Val::W(b.to_bits())]);
        }
    }
    out
}

/// `x > t ? t : x` then `x < -t ? -t : x`: two diamonds in a row, both converted.
const CLAMP: &str = "func @f(f32, f32) -> f32 export {
bb0(%0: f32, %1: f32):
  %2: i1 = cmp.gt %0, %1
  cbr %2, bb1(), bb2()
bb1():
  br bb3(%1)
bb2():
  br bb3(%0)
bb3(%3: f32):
  %4: f32 = neg %1
  %5: i1 = cmp.lt %3, %4
  cbr %5, bb4(), bb5()
bb4():
  br bb6(%4)
bb5():
  br bb6(%3)
bb6(%6: f32):
  ret %6
}
";

// TRLC-LINKS: REQ-TC-052
#[test]
fn chained_clamps() {
    let m = conv(CLAMP, &floats());
    assert_eq!(branches(&m), 0, "{}", m);
    assert_eq!(selects(&m), 2, "{}", m);
}

/// A converted branch drops its probability (a `prob` needs a `cbr`, crate::facts).
// TRLC-LINKS: REQ-TC-052, REQ-TC-150
#[test]
fn converted_branch_drops_its_probability() {
    let src = CLAMP.replacen("cbr %2", "cbr.p50 %2", 1);
    let m = conv(&src, &floats());
    assert_eq!(branches(&m), 0, "{}", m);
    assert!(m.funcs[0].blocks.iter().all(|b| b.prob.is_none()), "{}", m);
}

/// A diamond whose arms compute: `c ? a * b : a + b`.
// TRLC-LINKS: REQ-TC-052
#[test]
fn diamond_with_computation() {
    let src = "func @f(f32, f32) -> f32 export {
bb0(%0: f32, %1: f32):
  %2: i1 = cmp.lt %0, %1
  cbr %2, bb1(), bb2()
bb1():
  %3: f32 = mul %0, %1
  br bb3(%3)
bb2():
  %4: f32 = add %0, %1
  br bb3(%4)
bb3(%5: f32):
  ret %5
}
";
    let m = conv(src, &floats());
    assert_eq!(branches(&m), 0, "{}", m);
}

/// A triangle (`if (p == len) p = 0;` on a ring position) in a loop.
// TRLC-LINKS: REQ-TC-052
#[test]
fn triangle_in_loop() {
    let src = "func @f(i32, i32) -> i32 export {
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 7
  br bb1(%2, %2, %2)
bb1(%5: i32, %6: i32, %7: i32):
  %8: i1 = cmp.lt %5, %0
  cbr %8, bb2(), bb5()
bb2():
  %9: i32 = add %6, %3
  %10: i1 = cmp.eq %9, %4
  cbr %10, bb3(), bb4(%9)
bb3():
  br bb4(%2)
bb4(%11: i32):
  %12: i32 = add %7, %11
  %13: i32 = add %5, %3
  br bb1(%13, %11, %12)
bb5():
  ret %7
}
";
    let args: Vec<Vec<Val>> = [0u32, 1, 6, 7, 8, 30]
        .iter()
        .map(|n| vec![Val::W(*n), Val::W(0)])
        .collect();
    let m = conv(src, &args);
    assert_eq!(branches(&m), 1, "only the loop test stays:\n{}", m);
}

/// Arms that must not be speculated stay branches: a store, a call, a load of an address
/// the head does not access, a division, a volatile load.
// TRLC-LINKS: REQ-TC-052
#[test]
fn speculation_refusals() {
    let arms = [
        "  store %0, %1\n  br bb3(%1)",
        "  %9: i32 = call @g(%1)\n  br bb3(%9)",
        "  %9: i32 = load %0\n  br bb3(%9)",
        "  %9: i32 = div %1, %1\n  br bb3(%9)",
        "  %9: i32 = load.vol %8\n  br bb3(%9)",
    ];
    for arm in arms {
        let src = format!(
            "extern func @g(i32) -> i32
func @f(ptr.dm, i32) -> i32 export {{
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %7: i32 = const 1
  %8: ptr.dm = ptradd %0, %7
  %10: i32 = load %8
  %3: i1 = cmp.lt %1, %2
  cbr %3, bb1(), bb2()
bb1():
{arm}
bb2():
  br bb3(%10)
bb3(%4: i32):
  ret %4
}}
"
        );
        let Ok(m0) = sir::parse_module(&src) else {
            panic!("parse {}", src)
        };
        let mut m1 = m0.clone();
        assert!(!sir::ifconv::if_convert(&mut m1.funcs[0]), "{}", m1);
    }
}

/// A load from an address the head already loads is speculated.
// TRLC-LINKS: REQ-TC-052
#[test]
fn load_of_accessed_word() {
    let src = "func @f(ptr.dm, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %10: i32 = load %0
  %3: i1 = cmp.lt %1, %2
  cbr %3, bb1(), bb2()
bb1():
  %9: i32 = load %0
  %11: i32 = add %9, %1
  br bb3(%11)
bb2():
  br bb3(%10)
bb3(%4: i32):
  ret %4
}
";
    let m0 = sir::parse_module(src).unwrap();
    let mut m1 = m0.clone();
    assert!(sir::ifconv::if_convert(&mut m1.funcs[0]), "{}", m1);
    sir::verify_module(&m1).unwrap();
}

/// Arms over the size limit outside loops stay branches.
// TRLC-LINKS: REQ-TC-052
#[test]
fn size_limit() {
    let mut arm = String::new();
    for k in 0..(sir::ifconv::ARM_MAX + 1) {
        arm += &format!(
            "  %{}: i32 = add %{}, %1\n",
            20 + k,
            if k == 0 { 1 } else { 19 + k }
        );
    }
    let last = 20 + sir::ifconv::ARM_MAX;
    let src = format!(
        "func @f(i32, i32) -> i32 export {{
bb0(%0: i32, %1: i32):
  %2: i1 = cmp.lt %0, %1
  cbr %2, bb1(), bb2()
bb1():
{arm}  br bb3(%{last})
bb2():
  br bb3(%0)
bb3(%4: i32):
  ret %4
}}
"
    );
    let mut m = sir::parse_module(&src).unwrap();
    assert!(!sir::ifconv::if_convert(&mut m.funcs[0]), "{}", m);
}

/// A global the head loads through one `addr` and the arm through another: the same word,
/// speculated (`xp = xp == 0 ? N - 1 : xp - 1` on a global ring position).
// TRLC-LINKS: REQ-TC-052
#[test]
fn load_of_accessed_global() {
    let src = "global @xp: dm 1 = [0]
func @f() -> i32 export {
bb0():
  %0: ptr.dm = addr @xp
  %1: i32 = load %0
  %2: i32 = const 0
  %3: i1 = cmp.eq %1, %2
  cbr %3, bb1(), bb2()
bb1():
  %4: i32 = const 15
  br bb3(%4)
bb2():
  %5: ptr.dm = addr @xp
  %6: i32 = load %5
  %7: i32 = const 1
  %8: i32 = sub %6, %7
  br bb3(%8)
bb3(%9: i32):
  ret %9
}
";
    let m = conv(src, &[vec![]]);
    assert_eq!(branches(&m), 0, "{}", m);
}

/// A diamond outside loops with a one-instruction arm and an arm of `n` additions.
fn short_and_long(n: usize) -> String {
    let mut long = String::new();
    for k in 0..n {
        let prev = if k == 0 { 0 } else { 19 + k };
        long += &format!("  %{}: i32 = add %{prev}, %1\n", 20 + k);
    }
    format!(
        "func @f(i32, i32) -> i32 export {{
bb0(%0: i32, %1: i32):
  %2: i1 = cmp.lt %0, %1
  cbr %2, bb1(), bb2()
bb1():
  %10: i32 = sub %0, %1
  br bb3(%10)
bb2():
{long}  br bb3(%{})
bb3(%4: i32):
  ret %4
}}
",
        19 + n
    )
}

/// Arms of 1 and 5 instructions: the selects (1 + 5 + 2 = 8 cycles) beat the branch on
/// average (9) and on its slower path (11), so the cost model converts although one arm is
/// over [`sir::ifconv::ARM_MAX`].
// TRLC-LINKS: REQ-TC-179
#[test]
fn cost_model_converts_a_short_and_a_long_arm() {
    let args: Vec<Vec<Val>> = [(-3, 4), (4, -3), (0, 0), (i32::MAX, 1)]
        .iter()
        .map(|(a, b)| vec![Val::i32(*a), Val::i32(*b)])
        .collect();
    let m = conv(&short_and_long(5), &args);
    assert_eq!(branches(&m), 0, "{}", m);
}

/// Arms of 1 and 6 instructions: the selects (9 cycles) tie with the branch's average: it
/// stays a branch.
// TRLC-LINKS: REQ-TC-179
#[test]
fn cost_model_refuses_a_long_arm() {
    let mut m = sir::parse_module(&short_and_long(6)).unwrap();
    assert!(!sir::ifconv::if_convert(&mut m.funcs[0]), "{}", m);
}

/// `p[1] = 1; r = c ? 0 : p[OFFSET]; p[6] = 2` after which `r` is returned; `between` stands
/// before the last store.
fn guarded_field(offset: u32, between: &str) -> String {
    format!(
        "global @g: dm 8 = [3, 5, 7, 9, 11, 13, 15, 17]
func @f(i32) -> i32 export {{
bb0(%0: i32):
  %1: i32 = const 0
  %2: ptr.dm = addr @g+1
  %3: ptr.dm = addr @g+6
  store %2, %0
  %4: i1 = cmp.eq %0, %1
  cbr %4, bb2(%1), bb1()
bb1():
  %5: ptr.dm = addr @g+{offset}
  %6: i32 = load %5
  br bb2(%6)
bb2(%7: i32):
  {between}
  store %3, %0
  ret %7
}}
"
    )
}

// TRLC-LINKS: REQ-TC-300
#[test]
fn load_between_two_accessed_words() {
    let args = [vec![Val::W(0)], vec![Val::W(4)]];
    assert_eq!(branches(&conv(&guarded_field(4, ""), &args)), 0);
    // Outside them the object may end, and a volatile word may be a register.
    assert_eq!(branches(&conv(&guarded_field(7, ""), &args)), 1);
    let port = guarded_field(4, "%8: i32 = load.vol %3");
    assert_eq!(branches(&conv(&port, &args)), 1);
}
