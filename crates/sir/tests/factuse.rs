// SPDX-License-Identifier: GPL-3.0-or-later
//! The optimiser's use of producer facts (sir::noalias, sir::freq): loop words kept in
//! registers under `noalias` without run-time tests, none for an escaping parameter or a word
//! outside the extent, words of cold blocks (`cbr.pN`) left in memory; every variant computes
//! what the source computes.

use sir::{Opcode, Space, Val};

/// A loop over `n` samples: `s[1] += k` and `out[k] = s[1]` every sample, `s[2] += 1` in an
/// event block (`cbr.p50`) every eighth sample. `na`: the `noalias` text of `%0`; `pre`:
/// extra instructions in the entry block.
fn src(na: &str, pre: &str) -> String {
    format!(
        "global @st: dm 4
global @out: dm 16
func @f(ptr.dm{na}, ptr.dm, i32) export {{
bb0(%0: ptr.dm, %1: ptr.dm, %2: i32):
  %3: i32 = const 0
  %4: i32 = const 1
  %5: ptr.dm = ptradd %0, %4
  %6: i32 = const 2
  %7: ptr.dm = ptradd %0, %6
  %8: i32 = const 7
{pre}  br bb1(%3, %1)
bb1(%10: i32, %11: ptr.dm):
  %12: i1 = cmp.lt %10, %2
  cbr %12, bb2(), bb5()
bb2():
  %13: i32 = load %5
  %14: i32 = add %13, %10
  store %5, %14
  store %11, %14
  %20: i32 = and %10, %8
  %15: i1 = cmp.eq %20, %3
  cbr.p50 %15, bb3(), bb4()
bb3():
  %16: i32 = load %7
  %17: i32 = add %16, %4
  store %7, %17
  br bb4()
bb4():
  %18: i32 = add %10, %4
  %19: ptr.dm = ptradd %11, %4
  br bb1(%18, %19)
bb5():
  ret
}}
"
    )
}

/// Accesses of `@f`'s blocks `bs` through the word pointers `%5` (word 1) and `%7` (word 2).
fn word_accesses(m: &sir::Module, bs: &[usize]) -> (usize, usize) {
    let f = m.func("f").unwrap();
    let at = |w: u32| {
        bs.iter()
            .flat_map(|b| &f.blocks[*b].insts)
            .filter(|i| matches!(i.op, Opcode::Load | Opcode::Store))
            .filter(|i| i.args[0] == sir::Value(w))
            .count()
    };
    (at(5), at(7))
}

/// `@f` on `n` samples (state and output buffer in globals), with the fact checks on:
/// the final state and output words.
fn run(m: &sir::Module, n: u32) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    it.enable_fact_checks();
    let (st, out) = (it.addr_of("st").unwrap(), it.addr_of("out").unwrap());
    for k in 0..4 {
        it.mem(Space::Dm).write(st + k, 10 * k + 3);
    }
    it.call("f", &[Val::W(st), Val::W(out), Val::W(n)]).unwrap();
    let mut v = it.read_global("st", 4).unwrap();
    v.extend(it.read_global("out", 16).unwrap());
    v
}

/// The source and its promoted form; the two compute the same for several trip counts.
fn promoted(src: &str) -> sir::Module {
    let m0 = sir::parse_module(src).unwrap();
    let mut m1 = m0.clone();
    let fi = m1.funcs.iter().position(|f| f.name == "f").unwrap();
    sir::opt::promote_loop_memory(&mut m1.funcs[fi]);
    sir::verify_module(&m1).unwrap();
    for n in [0, 1, 9, 16] {
        assert_eq!(run(&m0, n), run(&m1, n), "n = {}\n{}", n, m1);
    }
    m1
}

// TRLC-LINKS: REQ-TC-154, REQ-TC-437
#[test]
fn noalias_keeps_a_struct_word_in_a_register_and_cold_words_in_memory() {
    let m = promoted(&src(" noalias 4", ""));
    // Word 1 left the loop body; word 2 stays in the event block.
    assert_eq!(word_accesses(&m, &[2, 4]), (0, 0), "{}", m);
    assert_eq!(word_accesses(&m, &[3]), (0, 2), "{}", m);
}

// TRLC-LINKS: REQ-TC-154
#[test]
fn no_promotion_without_a_usable_noalias() {
    // No fact; the parameter escapes into memory; the word lies outside the extent.
    let escape = "  store %1, %0\n";
    for (na, pre) in [("", ""), (" noalias 4", escape), (" noalias 1", "")] {
        let m = promoted(&src(na, pre));
        assert_eq!(word_accesses(&m, &[2]).0, 2, "{:?}\n{}", (na, pre), m);
    }
}

// TRLC-LINKS: REQ-TC-437
#[test]
fn without_hints_cold_words_are_promoted_too() {
    let m = promoted(&src(" noalias 4", "").replace("cbr.p50", "cbr"));
    assert_eq!(word_accesses(&m, &[2, 3, 4]), (0, 0), "{}", m);
}

// TRLC-LINKS: REQ-TC-437, REQ-TC-438
#[test]
fn block_frequencies_follow_the_probabilities() {
    let m = sir::parse_module(&src(" noalias 4", "")).unwrap();
    let fr = sir::freq::block_freq(m.func("f").unwrap());
    assert_eq!(fr, vec![1000, 1000, 1000, 50, 1000, 1000]);
    let plain = sir::parse_module(&src(" noalias 4", "").replace("cbr.p50", "cbr")).unwrap();
    assert!(sir::freq::block_freq(plain.func("f").unwrap())
        .iter()
        .all(|x| *x == 1000));
}
