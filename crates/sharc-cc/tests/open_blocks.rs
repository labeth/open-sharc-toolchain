// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! A reachable block that nobody ended (`sir::Term::Open`: a pass forgot an edge) is a
//! compile error; `__builtin_unreachable`, `for (;;);` and the idle builtin, which the source
//! asks for, compile.

use sharc_cc::driver::{to_asm, Opts};
use sir::Term;

const LOOP: &str = "int f(int n) { int i, s = 0; for (i = 0; i < n; i++) s += i * i; return s; }";

fn asm(src: &str) -> String {
    to_asm(src, "ob.c", &Opts::default()).unwrap()
}

// TRLC-LINKS: REQ-TC-1602
#[test]
fn every_reachable_block_needs_an_end() {
    let m = sharc_cc::c_to_sir(LOOP, "ob.c", &Opts::default()).unwrap();
    sharc_cc::compile(&m).unwrap();
    for b in m.funcs[0].rpo() {
        let mut broken = m.clone();
        broken.funcs[0].block_mut(b).term = Term::Open;
        let e = sharc_cc::compile(&broken).unwrap_err().to_string();
        assert!(e.contains("without a terminator"), "{b}: {e}");
    }
}

// TRLC-LINKS: REQ-TC-1602
#[test]
fn an_open_block_of_sir_input_is_refused() {
    let src = "func @f() export {\nbb0():\n  open\n}\n";
    let e = to_asm(src, "ob.sir", &Opts::default()).unwrap_err();
    assert!(e.contains("without a terminator"), "{e}");
}

// TRLC-LINKS: REQ-TC-1602
/// The verifier refuses such a block first; instruction selection has no code for it either.
#[test]
fn instruction_selection_has_no_code_for_an_open_block() {
    let m = sir::text::parse_module("func @f() export {\nbb0():\n  open\n}\n").unwrap();
    let e = sharc_cc::isel::select(&m, &m.funcs[0]).err().unwrap();
    assert!(e.0.contains("bb0 has no terminator"), "{}", e.0);
}

// TRLC-LINKS: REQ-TC-1602
#[test]
fn a_block_that_nothing_reaches_may_stay_open() {
    let src = "func @f() export {\nbb0():\n  ret\nbb1():\n  open\n}\n";
    let a = to_asm(src, "ob.sir", &Opts::default()).unwrap();
    assert!(!a.contains("IDLE;"), "{a}");
}

// TRLC-LINKS: REQ-TC-1602
#[test]
fn unreachable_of_the_source_compiles() {
    let promised = "int f(int x) { switch (x) { case 1: return 5; case 2: return 9; \
                    default: __builtin_unreachable(); } }";
    assert_eq!(asm(promised).matches("IDLE;").count(), 1);
    // What follows it is dead: the function does not fall into it.
    let followed =
        "int g(void); int f(int x) { if (x) { __builtin_unreachable(); g(); } return 1; }";
    let a = asm(followed);
    assert!(!a.contains("CJUMP"), "{a}");
}

// TRLC-LINKS: REQ-TC-1602
#[test]
fn endless_loops_and_idle_of_the_source_compile() {
    let spin = asm("void f(void) { for (;;) ; }");
    assert!(spin.contains("JUMP") && !spin.contains("IDLE;"), "{spin}");
    let wait = asm("void f(volatile int *p) { while (1) *p = 1; }");
    assert!(wait.contains("JUMP") && !wait.contains("IDLE;"), "{wait}");
    let idle = asm("void f(void) { for (;;) __builtin_idle(); }");
    assert_eq!(idle.matches("IDLE;").count(), 1, "{idle}");
}

// TRLC-LINKS: REQ-TC-1602, REQ-TC-1606
/// A main program that waits for interrupts for ever, after work that ends and behind a test.
#[test]
fn a_main_program_may_wait_for_ever() {
    let work = "extern volatile int p[4]; static void init(int n) { int i; for (i = 0; i < n; i++) p[i] = i; }";
    for wait in [
        "for (;;) __builtin_idle();",
        "if (p[0]) for (;;) __builtin_idle();",
    ] {
        let a = asm(&format!(
            "{work} int main(void) {{ init(4); {wait} return 0; }}"
        ));
        assert_eq!(a.matches("IDLE;").count(), 1, "{wait}: {a}");
    }
}
