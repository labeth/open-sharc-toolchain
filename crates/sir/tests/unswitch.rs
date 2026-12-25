// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Loop unswitching and steady-state versioning (`sir::unswitch`), held-state memoisation
//! (`sir::memo`) and late select sinking (`sir::sink`), each against the original through
//! the interpreter, with the switches and entry values that select every copy.

use sir::{Opcode, Space, Term, Val};

/// Runs `pass` (and the folding after it), verifies, and compares `@f` with the original
/// on every argument list, with the global `@a` holding `mem`.
fn check(
    src: &str,
    pass: fn(&mut sir::Function),
    (args, mem): (&[Vec<Val>], &[u32]),
) -> sir::Module {
    let m0 = sir::parse_module(src).unwrap();
    let mut m1 = m0.clone();
    pass(&mut m1.funcs[0]);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    for a in args {
        let run = |m: &sir::Module| {
            let mut it = sir::Interp::new(m);
            if let Some(base) = it.addr_of("a") {
                for (k, w) in mem.iter().enumerate() {
                    it.mem(Space::Dm).write(base + k as u32, *w);
                }
            }
            let r = it.call("f", a).unwrap();
            (r, it.read_global("a", mem.len() as u32))
        };
        assert_eq!(run(&m0), run(&m1), "{:?}\n{}", a, m1);
    }
    m1
}

/// Unswitching and the folding the pipeline runs after it.
fn unswitch(f: &mut sir::Function) {
    sir::unswitch::unswitch_loops(f);
    sir::unswitch::fold_selects(f);
    sir::opt::fold_constants(f);
    sir::unswitch::fold_selects(f);
    sir::opt::fold_branches(f);
    sir::opt::remove_unreachable(f);
    sir::opt::dce(f);
}

/// Loop headers (blocks with a predecessor they dominate).
fn loops(f: &sir::Function) -> usize {
    let idom = sir::verify::idoms(f);
    let preds = f.preds();
    (0..f.blocks.len())
        .filter(|h| {
            let hb = sir::Block(*h as u32);
            preds[*h]
                .iter()
                .any(|p| idom[p.0 as usize].is_some() && sir::verify::dominates(&idom, hb, *p))
        })
        .count()
}

fn count(f: &sir::Function, op: Opcode) -> usize {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == op)
        .count()
}

/// Sums `a[i]` or `2 * a[i]` on an invariant switch; the sum is used after the loop.
const SWITCH: &str = "global @a: dm 8
func @f(i32, i1) -> f32 export {
bb0(%0: i32, %1: i1):
  %2: ptr.dm = addr @a
  %3: i32 = const 0
  %4: f32 = const 0
  %20: i32 = const 1
  br bb1(%3, %4)
bb1(%5: i32, %6: f32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb3()
bb2():
  %8: ptr.dm = ptradd %2, %5
  %9: f32 = load %8
  %10: f32 = add %9, %9
  %11: f32 = select %1, %9, %10
  %12: f32 = add %6, %11
  %13: i32 = add %5, %20
  br bb1(%13, %12)
bb3():
  %14: f32 = add %6, %6
  ret %14
}
";

/// Words 0.5, -1.25, 3, ... (floats).
fn floats(n: usize) -> Vec<u32> {
    (0..n)
        .map(|k| (((k * 7 % 11) as f32 - 5.0) * 0.375).to_bits())
        .collect()
}

// TRLC-LINKS: REQ-TC-177
#[test]
fn invariant_switch_copies_the_loop() {
    let args: Vec<Vec<Val>> = [0, 1, 3, 8]
        .iter()
        .flat_map(|n| [0, 1].map(|c| vec![Val::i32(*n), Val::W(c)]))
        .collect();
    let m = check(SWITCH, unswitch, (&args, &floats(8)));
    assert_eq!(loops(&m.funcs[0]), 2, "{}", m);
    assert_eq!(count(&m.funcs[0], Opcode::Select), 0, "{}", m);
}

/// `p` is 1 after the first iteration (latch constant); `select (p == 0), x, 2x`.
const PULSE: &str = "global @a: dm 8
func @f(i32, i32) -> f32 export {
bb0(%0: i32, %1: i32):
  %2: ptr.dm = addr @a
  %3: i32 = const 0
  %4: f32 = const 0
  %20: i32 = const 1
  br bb1(%3, %4, %1)
bb1(%5: i32, %6: f32, %15: i32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb3()
bb2():
  %8: ptr.dm = ptradd %2, %5
  %9: f32 = load %8
  %10: f32 = add %9, %9
  %16: i1 = cmp.eq %15, %3
  %11: f32 = select %16, %9, %10
  %12: f32 = add %6, %11
  %13: i32 = add %5, %20
  br bb1(%13, %12, %20)
bb3():
  %17: f32 = conv %15
  %14: f32 = add %6, %17
  ret %14
}
";

// TRLC-LINKS: REQ-TC-177
#[test]
fn steady_parameter_gets_a_copy() {
    let args: Vec<Vec<Val>> = [0, 1, 4]
        .iter()
        .flat_map(|n| [0, 1, 5].map(|p| vec![Val::i32(*n), Val::i32(p)]))
        .collect();
    let m = check(PULSE, unswitch, (&args, &floats(8)));
    assert_eq!(loops(&m.funcs[0]), 2, "{}", m);
}

/// No copies at -Os.
// TRLC-LINKS: REQ-TC-177
#[test]
fn no_copies_for_size() {
    let mut m = sir::parse_module(SWITCH).unwrap();
    m.funcs[0].attrs.opt_size = true;
    assert!(sir::unswitch::unswitch_loops(&mut m.funcs[0]).is_empty());
}

/// A sample-and-hold loop over `@a` (64 words): `h' = select (x > h + 1), x * 1.5, h`;
/// `e` (a chain of operations on the held value) is needed every iteration; the body is
/// padded over the sinking threshold with a running filter.
fn hold_src() -> String {
    let (pad, prev) = filter_pad();
    let (chain, e) = held_chain();
    format!(
        "global @a: dm 64
func @f(i32) -> f32 export {{
bb0(%0: i32):
  %2: ptr.dm = addr @a
  %3: i32 = const 0
  %4: f32 = const 0
  %20: i32 = const 1
  %40: f32 = const 0x3f000000
  %41: f32 = const 0x3fc00000
  %42: f32 = const 0x3f800000
  br bb1(%3, %4, %4)
bb1(%5: i32, %6: f32, %15: f32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb3()
bb2():
  %8: ptr.dm = ptradd %2, %5
  %9: f32 = load %8
{pad}  %30: f32 = add %15, %42
  %31: i1 = cmp.gt %9, %30
  %32: f32 = mul %9, %41
  %11: f32 = select %31, %32, %15
{chain}  %12: f32 = add %6, %{e}
  %50: f32 = add %12, %{prev}
  store %8, %50
  %13: i32 = add %5, %20
  br bb1(%13, %50, %11)
bb3():
  ret %6
}}
"
    )
}

/// 120 instructions of a running filter on `%9`; returns them and the last value.
fn filter_pad() -> (String, u32) {
    let mut pad = String::new();
    let mut prev = 9;
    for k in 0..60 {
        let v = 200 + 2 * k;
        pad += &format!(
            "  %{v}: f32 = mul %{prev}, %40\n  %{}: f32 = add %{v}, %9\n",
            v + 1
        );
        prev = v + 1;
    }
    (pad, prev)
}

/// Ten multiplies on the held value `%11`; returns them and the last value.
fn held_chain() -> (String, u32) {
    let mut chain = String::new();
    let mut e = 11;
    for k in 0..10 {
        let v = 100 + k;
        chain += &format!("  %{v}: f32 = mul %{e}, %41\n");
        e = v;
    }
    (chain, e)
}

/// Memoisation, then sinking, with the cleanup the pipeline runs.
fn memo_sink(f: &mut sir::Function) {
    assert!(sir::memo::memo_held(f));
    sir::opt::dce(f);
    assert!(sir::sink::sink_selects(f));
    sir::opt::dce(f);
}

// TRLC-LINKS: REQ-TC-178
#[test]
fn held_state_is_memoised_and_sunk() {
    let mem: Vec<u32> = (0..64)
        .map(|k| ((((k * 37) % 23) as f32 - 9.0) * 0.5).to_bits())
        .collect();
    let args: Vec<Vec<Val>> = [0, 1, 2, 5, 64]
        .iter()
        .map(|n| vec![Val::i32(*n)])
        .collect();
    let m = check(&hold_src(), memo_sink, (&args, &mem));
    let f = &m.funcs[0];
    let cbrs = f
        .blocks
        .iter()
        .filter(|b| matches!(b.term, Term::CondBr(..)))
        .count();
    assert!(cbrs >= 2, "{}", m);
    assert_eq!(loops(f), 1, "{}", m);
}

/// Without held state (no latch select) nothing is memoised.
// TRLC-LINKS: REQ-TC-178
#[test]
fn no_memo_without_held_state() {
    let src = hold_src().replace("br bb1(%13, %50, %11)", "br bb1(%13, %50, %32)");
    let mut m = sir::parse_module(&src).unwrap();
    assert!(!sir::memo::memo_held(&mut m.funcs[0]), "{}", m);
}

/// [`PULSE`] with an invariant switch as well: four copies, every one entered by some
/// argument combination.
// TRLC-LINKS: REQ-TC-177
#[test]
fn switch_and_steady_make_four_copies() {
    let src = PULSE
        .replace("func @f(i32, i32) -> f32", "func @f(i32, i32, i1) -> f32")
        .replace("bb0(%0: i32, %1: i32):", "bb0(%0: i32, %1: i32, %30: i1):")
        .replace(
            "  %12: f32 = add %6, %11\n",
            "  %31: f32 = select %30, %11, %9\n  %12: f32 = add %6, %31\n",
        );
    let args: Vec<Vec<Val>> = [0, 1, 4]
        .iter()
        .flat_map(|n| [0, 1, 5].map(|p| (*n, p)))
        .flat_map(|(n, p)| [0, 1].map(|c| vec![Val::i32(n), Val::i32(p), Val::W(c)]))
        .collect();
    let m = check(&src, unswitch, (&args, &floats(8)));
    assert_eq!(loops(&m.funcs[0]), 4, "{}", m);
}

/// A sample-and-hold whose new value is an expensive chain of `x`: `h' = select (x > h + 1),
/// chain(x), h`; `tail` follows the select (it may store `h'` and load `@a`).
fn sah_src(tail: &str) -> String {
    let (pad, prev) = filter_pad();
    let mut chain = String::new();
    let mut e = 9;
    for k in 0..10 {
        chain += &format!("  %{}: f32 = mul %{e}, %41\n", 100 + k);
        e = 100 + k;
    }
    format!(
        "global @a: dm 64
func @f(i32) -> f32 export {{
bb0(%0: i32):
  %2: ptr.dm = addr @a
  %3: i32 = const 0
  %4: f32 = const 0
  %20: i32 = const 1
  %40: f32 = const 0x3f000000
  %41: f32 = const 0x3fc00000
  %42: f32 = const 0x3f800000
  br bb1(%3, %4, %4)
bb1(%5: i32, %6: f32, %15: f32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb3()
bb2():
  %8: ptr.dm = ptradd %2, %5
  %9: f32 = load %8
{pad}{chain}  %30: f32 = add %15, %42
  %31: i1 = cmp.gt %9, %30
  %11: f32 = select %31, %{e}, %15
{tail}  %12: f32 = add %6, %11
  %50: f32 = add %12, %{prev}
  %13: i32 = add %5, %20
  br bb1(%13, %50, %11)
bb3():
  ret %6
}}
"
    )
}

/// Sinking alone, with the cleanup after it.
fn sink_only(f: &mut sir::Function) {
    sir::sink::sink_selects(f);
    sir::opt::dce(f);
}

fn sah_mem() -> Vec<u32> {
    (0..64)
        .map(|k| ((((k * 29) % 19) as f32 - 7.0) * 0.75).to_bits())
        .collect()
}

/// The trigger's work moves into a region; the store of the held value follows it.
// TRLC-LINKS: REQ-TC-178
#[test]
fn trigger_work_moves_into_a_region() {
    let args: Vec<Vec<Val>> = [0, 1, 3, 64].iter().map(|n| vec![Val::i32(*n)]).collect();
    let src = sah_src("  store %8, %11\n");
    let m = check(&src, sink_only, (&args, &sah_mem()));
    let f = &m.funcs[0];
    let cbrs = f
        .blocks
        .iter()
        .filter(|b| matches!(b.term, Term::CondBr(..)))
        .count();
    assert_eq!(cbrs, 2, "{}", m);
}

/// A store that must follow the region would pass a later load: no region.
// TRLC-LINKS: REQ-TC-178
#[test]
fn no_region_across_a_load_after_a_moved_store() {
    let src = sah_src("  store %8, %11\n  %60: f32 = load %2\n  %61: f32 = add %60, %42\n");
    let mut m = sir::parse_module(&src).unwrap();
    assert!(!sir::sink::sink_selects(&mut m.funcs[0]), "{}", m);
}

/// Two selects whose conditions imply `c`, where `c` itself depends on one of the results: the
/// largest group would branch on `c` before its definition.
// TRLC-LINKS: REQ-TC-178
#[test]
fn no_region_before_its_own_condition() {
    let mut tail = String::from("  %399: f32 = add %9, %42\n");
    for k in 400..440 {
        tail += &format!("  %{k}: f32 = mul %{}, %41\n", k - 1);
    }
    tail += "  %60: i1 = cmp.lt %9, %42
  %61: f32 = select %60, %439, %4
  %62: i1 = cmp.gt %11, %42
  %63: i1 = or %31, %60
  %64: i1 = or %63, %62
  %65: f32 = select %64, %61, %9
  store %8, %65
";
    let args: Vec<Vec<Val>> = [0, 1, 3, 64].iter().map(|n| vec![Val::i32(*n)]).collect();
    check(&sah_src(&tail), sink_only, (&args, &sah_mem()));
}

/// A loop that calls a function (a per-channel loop around block calls) is not copied.
// TRLC-LINKS: REQ-TC-177
#[test]
fn no_copies_of_loops_with_calls() {
    let src = SWITCH
        .replace("  %10: f32 = add %9, %9\n", "  %10: f32 = call @g(%9)\n")
        .replace(
            "func @f(",
            "func @g(f32) -> f32 {\nbb0(%0: f32):\n  ret %0\n}\nfunc @f(",
        );
    let mut m = sir::parse_module(&src).unwrap();
    let f = m.funcs.iter_mut().find(|f| f.name == "f").unwrap();
    assert!(sir::unswitch::unswitch_loops(f).is_empty());
}
