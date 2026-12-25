// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Values that a loop keeps from the round before, used under a condition on the value of this
//! round (`u < 10 ? p : 0`, then `p = u`). The condition says nothing about the kept value, so an
//! index made from it can reach any word. Every comparison, kept values one to three rounds old,
//! the index written as `?:`, `if` and through a second variable, the word that it meets loaded
//! before or after the store. The reference is the interpreter on the unoptimised IR.

mod outrun;
mod simrun;

use outrun::{check, BOTH};

const PRELUDE: &str = r#"
typedef unsigned int u;
struct s { int before[4]; int buf[256]; int after[4]; } d;
int in[12] = { 100, 5, 7, 200, 3, 100, 9, 1, 255, 2, 100, 4 };
u out[OUT];
"#;

/// The builds that run every kernel.
const BUILDS: [&[&str]; 3] = [BOTH[0], BOTH[1], &["-Os"]];

/// Ways to say "`s` is `p` if `u` compares so with 10, else 0"; `@` is the comparison.
const INDEX: [&str; 4] = [
    "int s = u @ 10 ? p : 0;",
    "int s = 0; if (u @ 10) s = p;",
    "int s = u @ 10 ? (p < 128 ? p : p - 128) : 0;",
    "int t = p; int s = 10 @ u ? 0 : t;",
];

/// What meets the store: a word of the array beside it, which a loop might keep in a register.
const MEET: [&str; 3] = [
    "d.buf[s] = i + 1; acc += d.buf[100];",
    "acc += d.buf[100]; d.buf[s] += i + 1;",
    "d.buf[100] += i; acc += d.buf[s]; d.buf[7]++;",
];

/// The kernels for comparison `cond`: each index with each meeting and age of the kept value.
fn program(cond: &str) -> String {
    let (mut kernels, mut calls) = (String::new(), String::new());
    let combos = (0..INDEX.len() * MEET.len() * 3).map(|c| (c % 4, c / 4 % 3, c / 12));
    for (c, (index, meet, age)) in combos.enumerate() {
        let index = INDEX[index].replace('@', cond);
        let keep = ["p = u;", "p = q; q = u;", "p = q; q = r; r = u;"][age];
        let meet = MEET[meet];
        kernels += &format!(
            "__attribute__((noinline)) int f{c}(int n)\n{{\nint p = 0, q = 0, r = 0, acc = 0;\n\
             for (int i = 0; i < n; i++) {{ int u = in[i] & 255; {index} {meet} {keep} }}\n\
             return acc + q + r;\n}}\n"
        );
        calls += &format!("run(f{c});\n");
    }
    format!(
        "{PRELUDE}{kernels}static void run(int (*f)(int))\n{{\nstatic u at;\nfor (int n = 0; n <= 12; n += 3) {{\n\
         for (u i = 0; i < 256; i++) d.buf[i] = 0;\nu h = f(n);\n\
         for (u i = 0; i < 256; i++) h = h * 31u + d.buf[i];\nout[at % OUT] = out[at % OUT] * 31u + h;\nat++;\n}}\n}}\n\
         int main(void)\n{{\n{calls}return 7;\n}}\n"
    )
}

// TRLC-LINKS: REQ-TC-144
#[test]
fn a_condition_says_nothing_about_the_value_of_the_round_before() {
    for cond in ["<", "<=", ">", ">=", "==", "!="] {
        check(cond, &program(cond), &BUILDS);
    }
}
