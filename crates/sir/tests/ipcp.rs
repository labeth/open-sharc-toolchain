// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Call-site specialisation (`sir::opt::specialize_calls`): a `noinline` function whose every
//! call passes the same constant, global address or private argument block gets a copy for
//! those arguments; a function called with different values keeps its original; results equal
//! the original's through the interpreter.

use sir::interp::Val;
use sir::{Imm, Module, Opcode};

/// `@scale(p, k, n)`: `out[i] = buf[p + i] * k` for `i < n`, `noinline`. `@run` calls it with
/// the arguments `args` (text of three values defined in `@run`'s entry block).
fn src(args: &[(&str, &str, &str)]) -> String {
    let mut calls = String::new();
    for (p, k, n) in args {
        calls += &format!("  call @scale({p}, {k}, {n})\n");
    }
    format!(
        "global @buf: dm 64
global @out: dm 64
func @scale(i32, i32, i32) noinline {{
bb0(%0: i32, %1: i32, %2: i32):
  %3: i32 = const 0
  %4: ptr.dm = addr @buf
  %5: ptr.dm = addr @out
  br bb1(%3)
bb1(%6: i32):
  %7: i1 = cmp.lt %6, %2
  cbr %7, bb2(), bb3()
bb2():
  %8: i32 = add %0, %6
  %9: ptr.dm = ptradd %4, %8
  %10: i32 = load %9
  %11: i32 = mul %10, %1
  %12: ptr.dm = ptradd %5, %6
  store %12, %11
  %13: i32 = const 1
  %14: i32 = add %6, %13
  br bb1(%14)
bb3():
  ret
}}
func @run(i32) export {{
bb0(%0: i32):
  %1: i32 = const 3
  %2: i32 = const 8
  %3: i32 = const 5
{calls}  ret
}}
"
    )
}

// TRLC-LINKS: REQ-TC-696
/// The `@out` words after `@run(x)`, `@buf` holding `100 + i` at word `i`.
fn run(m: &Module, x: u32) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    let buf = it.addr_of("buf").unwrap();
    for i in 0..64 {
        it.mem(sir::Space::Dm).write(buf + i, 100 + i);
    }
    it.call("run", &[Val::W(x)]).unwrap();
    it.read_global("out", 64).unwrap()
}

// TRLC-LINKS: REQ-TC-696
/// The source and its specialised form (verified, equal results for several inputs), with
/// the number of copies made.
fn specialised(src: &str) -> (Module, usize) {
    let m0 = sir::parse_module(src).unwrap();
    let mut m1 = m0.clone();
    let made = sir::opt::specialize_calls(&mut m1);
    sir::verify_module(&m1).unwrap();
    for x in [0, 1, 7] {
        assert_eq!(run(&m0, x), run(&m1, x), "x = {x}\n{m1}");
    }
    (m1, made)
}

// TRLC-LINKS: REQ-TC-696
/// The callees of the direct calls in `@run`.
fn callees(m: &Module) -> Vec<String> {
    let f = m.func("run").unwrap();
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|i| i.op == Opcode::Call)
        .filter_map(|i| match &i.imm {
            Imm::Sym(n, _) => Some(n.clone()),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-696
#[test]
fn same_constants_at_every_call_make_a_copy() {
    let (m, made) = specialised(&src(&[("%0", "%1", "%2"), ("%0", "%1", "%2")]));
    assert_eq!(made, 1);
    assert_eq!(callees(&m), ["scale.cp", "scale.cp"]);
    // k and n are known in the copy: two parameters fewer.
    let cp = m.func("scale.cp").unwrap();
    assert_eq!(cp.blocks[0].params.len(), 1, "{m}");
    assert!(!cp.attrs.export);
}

// TRLC-LINKS: REQ-TC-696
#[test]
fn differing_arguments_keep_the_original() {
    let (m, made) = specialised(&src(&[("%0", "%1", "%2"), ("%0", "%3", "%1")]));
    assert_eq!(made, 0);
    assert_eq!(callees(&m), ["scale", "scale"]);
}

// TRLC-LINKS: REQ-TC-696
#[test]
fn only_the_shared_constant_is_specialised() {
    // n differs between the calls, k is the same: the copy keeps p and n.
    let (m, made) = specialised(&src(&[("%0", "%1", "%2"), ("%0", "%1", "%3")]));
    assert_eq!(made, 1);
    let cp = m.func("scale.cp").unwrap();
    assert_eq!(cp.blocks[0].params.len(), 2, "{m}");
}

// TRLC-LINKS: REQ-TC-696, REQ-TC-869
/// A copy keeps the parameters of a function with a reserve, whose fact names one by position.
#[test]
fn a_reserve_still_names_its_object() {
    let text = "global @d: dm 16
func @init(ptr.dm noalias 12, i32) noinline init reserve %0 8 4 {
bb0(%0: ptr.dm, %1: i32):
  store %0, %1
  ret
}
func @run(i32) export {
bb0(%0: i32):
  %1: ptr.dm = addr @d
  %2: i32 = const 48000
  call @init(%1, %2)
  ret
}
";
    let mut m = sir::parse_module(text).unwrap();
    assert_eq!(sir::opt::specialize_calls(&mut m), 1);
    sir::verify_module(&m).unwrap();
    let copy = m.func("init.cp").unwrap();
    let object = copy.blocks[0].params[copy.attrs.reserve.unwrap().param as usize];
    assert_eq!(copy.ty(object), sir::Type::Ptr(sir::Space::Dm), "{m}");
    assert_eq!(copy.blocks[0].params.len(), 2, "{m}");
}

// TRLC-LINKS: REQ-TC-696
/// A two-word store to an argument block changes its second word as well: the constant stored
/// there before is not what the second call passes.
#[test]
fn a_two_word_store_ends_what_is_known_of_both_words() {
    let text = "global @out: dm 64
func @second(ptr.dm) -> i32 noinline {
bb0(%0: ptr.dm):
  %1: i32 = const 1
  %2: ptr.dm = ptradd %0, %1
  %3: i32 = load %2
  ret %3
}
func @run(i32) export {
bb0(%0: i32):
  %1: ptr.dm = stack 2
  %2: i32 = const 1
  %3: ptr.dm = ptradd %1, %2
  %4: i32 = const 5
  store %3, %4
  %5: i32 = call @second(%1)
  %6: i64 = conv %0
  %7: i64 = mul %6, %6
  store %1, %7
  %8: i32 = call @second(%1)
  %9: ptr.dm = addr @out
  store %9, %5
  %10: ptr.dm = ptradd %9, %2
  store %10, %8
  ret
}
";
    let mut m = sir::parse_module(text).unwrap();
    sir::opt::specialize_calls(&mut m);
    sir::verify_module(&m).unwrap();
    let mut it = sir::Interp::new(&m);
    it.call("run", &[Val::W(0x3_0000)]).unwrap();
    assert_eq!(it.read_global("out", 2).unwrap(), [5, 9], "{m}");
}
