// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The passes that find out more about addresses, one at a time: what each changes, and that the
//! function still computes the same. Expected words are those of `int` and `unsigned` in C
//! (C11 §6.2.5p9, §6.5.6p8).

use super::*;
use crate::interp::Val;

// TRLC-LINKS: REQ-TC-053
/// `f` of `src` after `pass`, compared with the original for each of `args`; `None` if the
/// pass found nothing.
fn after(src: &str, pass: fn(&mut Function) -> bool, args: &[&[u32]]) -> Option<Function> {
    let before = crate::parse_module(src).unwrap();
    let mut m = before.clone();
    let changed = pass(&mut m.funcs[0]);
    crate::verify_module(&m).unwrap_or_else(|e| panic!("{e}\n{m}"));
    for a in args {
        let vals: Vec<Val> = a.iter().map(|x| Val::W(*x)).collect();
        let run = |m| crate::Interp::new(m).call("f", &vals).unwrap();
        assert_eq!(run(&before), run(&m), "{a:?}\n{m}");
    }
    changed.then(|| m.funcs.remove(0))
}

// TRLC-LINKS: REQ-TC-053
/// A function that reads `@g`, 40 different words, with this body.
fn with_table(function: &str) -> String {
    let words: Vec<String> = (0..40).map(|k| (2 * k + 3).to_string()).collect();
    format!("global @g: dm 40 = [{}]\n{function}", words.join(", "))
}

// TRLC-LINKS: REQ-TC-053
/// How often `op` stands in `f`.
fn count(f: &Function, op: Opcode) -> usize {
    let all = f.blocks.iter().flat_map(|b| &b.insts);
    all.filter(|i| i.op == op).count()
}

// TRLC-LINKS: REQ-TC-053
/// The memory accesses of block `b` in their order.
fn accesses(f: &Function, b: usize) -> Vec<Opcode> {
    let ops = f.blocks[b].insts.iter().map(|i| i.op);
    ops.filter(|o| matches!(o, Opcode::Load | Opcode::Store))
        .collect()
}

// TRLC-LINKS: REQ-TC-053
#[test]
fn an_integer_becomes_one_pointer() {
    let src = "func @f(u32, i32) -> i32 export {
bb0(%0: u32, %1: i32):
  %2: ptr.dm = bitcast %0
  %3: ptr.dm = bitcast %0
  %4: i32 = const 1
  %5: ptr.dm = ptradd %2, %4
  %6: ptr.dm = ptradd %3, %1
  %7: i32 = ptrdiff %5, %6
  %8: ptr.pm = bitcast %0
  ret %7
}
";
    let f = after(src, onepointer::one_pointer, &[&[100, 7], &[0, 0]]).unwrap();
    // One for each memory.
    assert_eq!(count(&f, Opcode::Bitcast), 2, "{f}");
}

// TRLC-LINKS: REQ-TC-053
/// `for (d = 0; d < 4; d++) { g[16] = x; x = x * g[STEP * d]; }` and the value of `g[16]`.
fn walk(step: u32, test: &str) -> String {
    with_table(&format!(
        "func @f(i32) -> i32 export {{
bb0(%0: i32):
  %1: i32 = const 0
  %2: i32 = const 4
  %3: i32 = const 1
  %4: i32 = const {step}
  %5: ptr.dm = addr @g
  %6: ptr.dm = addr @g+16
  br bb1(%1, %0)
bb1(%7: i32, %8: i32):
  %9: i1 = cmp.{test} %7, %2
  cbr %9, bb2(), bb3()
bb2():
  store %6, %8
  %10: i32 = mul %7, %4
  %11: ptr.dm = ptradd %5, %10
  %12: i32 = load %11
  %13: i32 = mul %8, %12
  %14: i32 = add %7, %3
  br bb1(%14, %13)
bb3():
  %15: i32 = load %6
  %16: i32 = add %15, %8
  ret %16
}}
"
    ))
}

// TRLC-LINKS: REQ-TC-144
#[test]
fn a_load_passes_a_store_that_its_counter_keeps_apart() {
    let args: &[&[u32]] = &[&[1], &[10]];
    // The counter stays below 5, so the words 0 to 12.
    let f = after(&walk(3, "lt"), loadearly::load_early, args).unwrap();
    assert_eq!(accesses(&f, 2), [Opcode::Load, Opcode::Store], "{f}");
    // 4 * 4 is the stored word; without an upper end every word may be.
    assert!(after(&walk(4, "lt"), loadearly::load_early, args).is_none());
    assert!(after(&walk(3, "ne"), loadearly::load_early, args).is_none());
    // The backend knows the range of a mask.
    let masked = walk(3, "lt").replace("mul %7, %4", "and %7, %4");
    assert!(after(&masked, loadearly::load_early, args).is_none());
}

// TRLC-LINKS: REQ-TC-053
#[test]
fn an_offset_of_mixed_integers_is_computed_as_int() {
    let src = "func @f(i32, u32) -> i32 export {
bb0(%0: i32, %1: u32):
  %2: u32 = conv %0
  %3: u32 = const 2
  %4: u32 = mul %2, %3
  %5: u32 = add %4, %1
  %6: i32 = conv %5
  %7: ptr.dm = addr @g+8
  %8: ptr.dm = ptradd %7, %6
  %9: i32 = load %8
  ret %9
}
";
    let args: &[&[u32]] = &[&[1, 2], &[-4i32 as u32, 1], &[3, -9i32 as u32]];
    let mut f = after(&with_table(src), offsets::int_offsets, args).unwrap();
    dce(&mut f);
    let all = f.blocks[0].insts.iter();
    let muls: Vec<_> = all.filter(|i| i.op == Opcode::Mul).collect();
    assert!(
        muls.len() == 1 && muls[0].ty == Some(Type::I32) && muls[0].args[0] == Value(0),
        "{f}"
    );
    // Without an `int` in it there is nothing to gain.
    let plain = src
        .replace("conv %0\n", "bitcast %1\n")
        .replace("bitcast %1", "add %1, %1");
    assert!(after(&with_table(&plain), offsets::int_offsets, &[]).is_none());
}

// TRLC-LINKS: REQ-TC-053
#[test]
fn a_term_that_may_be_zero_makes_the_sum_conditional() {
    for choice in ["select %3, %1, %2", "select %3, %2, %1"] {
        let src = format!(
            "func @f(i32, i32) -> i32 export {{
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %3: i1 = cmp.lt %0, %2
  %4: i32 = {choice}
  %5: i32 = add %0, %4
  ret %5
}}
"
        );
        let args: &[&[u32]] = &[&[3, 7], &[-3i32 as u32, 7], &[0, 1], &[1 << 31, 1 << 31]];
        let f = after(&src, condsum::conditional_sums, args).unwrap();
        let last = f.blocks[0].insts.last().unwrap();
        assert!(
            last.op == Opcode::Select && last.args.contains(&Value(0)),
            "{f}"
        );
        // A term that something else needs too stays.
        let shared = src.replace("ret %5", "%6: i32 = mul %5, %4\n  ret %6");
        assert!(after(&shared, condsum::conditional_sums, args).is_none());
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
#[test]
fn a_step_known_at_run_time_moves_a_pointer() {
    let src = "func @f(i32, i32) -> i32 export {
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 16
  %4: i32 = const 2
  %5: ptr.dm = addr @g
  br bb1(%0, %2)
bb1(%6: i32, %7: i32):
  %8: i1 = cmp.lt %6, %3
  cbr %8, bb2(), bb3()
bb2():
  %9: i32 = mul %6, %4
  %10: ptr.dm = ptradd %5, %9
  %11: i32 = load %10
  %12: i32 = mul %7, %4
  %13: i32 = add %12, %11
  %14: i32 = add %6, %1
  br bb1(%14, %13)
bb3():
  ret %7
}
";
    let args: &[&[u32]] = &[&[0, 1], &[1, 3], &[0, 16], &[16, 5]];
    let reduce = |f: &mut Function| {
        strength_reduce(f);
        true
    };
    let f = after(&with_table(src), reduce, args).unwrap();
    let pointer = |p: &&Value| matches!(f.ty(**p), Type::Ptr(_));
    assert_eq!(f.blocks[1].params.iter().filter(pointer).count(), 1, "{f}");
}
