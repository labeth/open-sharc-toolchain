// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! How often a counted loop runs: first values and bounds that are constants or arguments,
//! signed and unsigned, below zero, above the bound, and around the values where the signed and
//! the unsigned order part; loops behind a test that proves their bound positive or nearly does;
//! loops whose counter is used in the body, after it, or not at all. The reference is the
//! interpreter on the unoptimised IR.

mod outrun;
mod simrun;

use outrun::{check, opts, BOTH};
use sharc_cc::driver::to_asm;

/// Most iterations of a loop whose first value and bound are arguments.
const DRIVER: &str = r#"
typedef unsigned int u;
#define MOST 20u
u out[OUT], nout, p[16];
volatile u seen;
static void note(u h)
{
    for (u i = 0; i < 16; i++)
        h = (h ^ p[i]) * 16777619u;
    out[nout % OUT] = out[nout % OUT] * 31u + h;
    nout++;
}
u ends[][2] = {
    { 0, 0 }, { 0, 1 }, { 0, 2 }, { 0, 7 }, { 0, 8 }, { 0, 9 }, { 1, 0 }, { 5, 3 }, { 3, 4 }, { 4, 13 },
    { -3, 2 }, { -2, -1 }, { -1, -4 }, { -9, 0 }, { 2, -5 }, { 0x7ffffffdu, 0x7fffffffu },
    { 0x7ffffffeu, 0x80000001u }, { 0x80000000u, 0x80000003u }, { 0x80000002u, 0x7fffffffu },
    { 0xfffffffcu, 0xffffffffu }, { 0xffffffffu, 0xffffffffu }, { 0x80000000u, 0x80000000u },
};
"#;

/// What a loop does with its counter `i`.
const BODIES: [(&str, &str); 3] = [
    ("h = h * 31u + 7u;", "h"),
    ("p[(u)i & 15u] += 3u;", "0u"),
    ("seen; h += 5u;", "h ^ (u)i"),
];

/// The function `name` with the loop `head` around body `body`, `before` it `test`.
fn function(name: &str, (test, head): (&str, &str), body: usize) -> String {
    let (step, result) = BODIES[body];
    format!("__attribute__((noinline)) u {name}(u a, u n)\n{{\nu h = 1u;\n{test}\n{head} {{ {step} }}\nreturn {result};\n}}\n")
}

/// A program of the loops `loops` (type of the counter, test, head, first value, whether the
/// bound belongs to the loop), each with every body and all of `ends` that it can run.
fn program(loops: &[(&str, &str, String, &str, bool)]) -> String {
    let (mut functions, mut calls) = (String::new(), String::new());
    for (j, (ty, test, head, first, inclusive)) in loops.iter().enumerate() {
        let decl = format!("{ty} i;\n{test}");
        let long = if *inclusive {
            format!("({ty})n == ({ty})MAX_{ty} ||")
        } else {
            String::new()
        };
        calls +=
            &format!("if (!({long} (({ty})({first}) < ({ty})n && n - (u)({first}) > MOST))) {{\n");
        for b in 0..BODIES.len() {
            let name = format!("f{j}_{b}");
            functions += &function(&name, (&decl, head), b);
            calls += &format!("note({name}(a, n));\n");
        }
        calls += "}\n";
    }
    format!(
        "{DRIVER}#define MAX_u 0xffffffffu\n#define MAX_int 0x7fffffff\n{functions}int main(void)\n{{\n\
         for (u c = 0; c < sizeof ends / sizeof ends[0]; c++) {{\nu a = ends[c][0], n = ends[c][1];\n\
         {calls}}}\nreturn 7;\n}}\n"
    )
}

// TRLC-LINKS: REQ-TC-053
/// First values that are constants or the argument `a`; the bound is the argument `n`.
#[test]
fn bounds_that_are_arguments() {
    for ty in ["u", "int"] {
        for (order, inclusive) in [("<", false), ("<=", true)] {
            let head = |first| format!("for (i = {first}; i {order} ({ty})n; i++)");
            let firsts = ["0", "1", "3", "a", "a ? 0 : 2"];
            let loops = firsts.map(|f| (ty, "", head(f), f, inclusive));
            check(&format!("{ty} {order}"), &program(&loops), &BOTH);
        }
    }
}

/// The conditional jumps in front of the hardware loop `head`, with `test` before it; the bound
/// `n` and another argument `m` have the type `ty`.
fn skips(ty: &str, (test, head): (&str, &str), cpu: &[&str]) -> Vec<String> {
    let src = format!(
        "volatile int seen; unsigned f({ty} n, {ty} m) {{ unsigned h = 1u; {ty} i; {test} \
         for ({head}; i++) h = h * 31u + 7u; return h; }}"
    );
    let asm = to_asm(&src, "skips.c", &opts(cpu)).unwrap();
    let before = asm.split_once("LCNTR = ").expect("a hardware loop").0;
    let jumps = before.lines().filter(|l| l.contains("IF "));
    jumps.map(|l| l.trim()[..5].to_string()).collect()
}

/// The loop head that counts from 0 to `n`.
const FROM_0: &str = "i = 0; i < n";

// TRLC-LINKS: REQ-TC-053
/// An unsigned bound with the highest bit set is no reason to skip the loop: only 0 is. Read off
/// the code, because such a loop runs two thousand million times.
#[test]
fn an_unsigned_bound_skips_the_loop_for_zero_only() {
    for cpu in BOTH {
        assert_eq!(skips("unsigned", ("", FROM_0), cpu), ["IF EQ"]);
        assert_eq!(skips("int", ("", FROM_0), cpu), ["IF LE"]);
    }
}

// TRLC-LINKS: REQ-TC-053
/// Constants that are equal make a loop of no rounds: it is jumped over, not run 0 times.
#[test]
fn a_loop_between_equal_constants_is_skipped() {
    for cpu in BOTH {
        for ty in ["unsigned", "int"] {
            let jumps = skips(ty, ("", "i = 5; i < 5"), cpu);
            assert_eq!(jumps, ["IF GE"], "{ty} {cpu:?}");
        }
    }
}

// TRLC-LINKS: REQ-TC-621
/// A test that lets no bound but 1 to 0x7ffffffe through saves the test of the loop. One that
/// lets 0 or a bound below zero through, that is about another value or that a path goes round
/// does not.
#[test]
fn a_test_that_proves_the_bound_saves_the_one_of_the_loop() {
    let tests = [
        ("if ((unsigned)n - 1u >= 8u) return 0u;", 1),
        ("if ((unsigned)n - 1u >= 0x7ffffffeu) return 0u;", 1),
        ("if ((unsigned)n - 1u >= 0x80000002u) return 0u;", 2),
        ("if ((unsigned)n - 1u >= 0xfffffff0u) return 0u;", 2),
        ("if ((unsigned)n - 0x80000000u >= 8u) return 0u;", 2),
        ("if ((unsigned)n - 1u < 8u) return 0u;", 2),
        ("if ((unsigned)m - 1u >= 8u) return 0u;", 2),
        ("if ((unsigned)n - 1u >= 8u) { if (m) return 0u; seen; }", 3),
        ("if ((unsigned)n - 1u < 8u) seen; else if (m) return 0u;", 3),
    ];
    for cpu in BOTH {
        for (test, jumps) in tests {
            let found = skips("int", (test, FROM_0), cpu);
            assert_eq!(found.len(), jumps, "{test} {cpu:?}: {found:?}");
        }
    }
}

// TRLC-LINKS: REQ-TC-621
/// Loops from 0 behind a test of the bound: some prove it positive, some leave 0 or a bound
/// below zero through.
#[test]
fn bounds_with_a_test_before_the_loop() {
    let tests = [
        "if (n - 1u >= 8u) return 0u;",
        "if (n - 1u > 8u) return 0u;",
        "if (n - 2u >= 8u) return 0u;",
        "if (n >= 9u) return 0u;",
        "if ((int)n >= 9) return 0u;",
        "if (n + 1u >= 9u) return 0u;",
        "if (n - 1u >= 0xfffffff0u) return 0u;",
        "if (a - 1u >= 8u) return 0u;",
    ];
    for ty in ["u", "int"] {
        let head = format!("for (i = 0; i < ({ty})n; i++)");
        let loops = tests.map(|t| (ty, t, head.clone(), "0", false));
        check(ty, &program(&loops), &BOTH);
    }
}

// TRLC-LINKS: REQ-TC-053
/// First value and bound are constants: the count is known, or known to be none.
#[test]
fn bounds_that_are_constants() {
    let ends = [
        ("u", "0", "40"),
        ("u", "5", "46"),
        ("u", "46", "5"),
        ("u", "0xfffffff0u", "5"),
        ("u", "5", "5"),
        ("u", "0x7ffffff0u", "0x80000018u"),
        ("u", "0xffffffd0u", "0xffffffffu"),
        ("int", "-20", "21"),
        ("int", "-50", "-9"),
        ("int", "20", "-21"),
        ("int", "(-0x7fffffff - 1)", "-0x7fffffd8"),
        ("int", "a ? 0 : 2", "40"),
        ("int", "0x7fffffd0", "0x7fffffff"),
    ];
    let head = |(ty, first, bound): (&'static str, &str, &str)| {
        (
            ty,
            "",
            format!("for (i = {first}; i < {bound}; i++)"),
            "n",
            false,
        )
    };
    check("constants", &program(&ends.map(head)), &BOTH);
}

// TRLC-LINKS: REQ-TC-053
/// Counters that go down or by steps of more than one, and a bound that the loop changes.
#[test]
fn other_ways_to_count() {
    let heads = [
        ("u", "for (i = n - a; i > 0; i--)"),
        ("u", "for (i = n - a; i-- > 0;)"),
        ("u", "for (i = a; i != n; i++)"),
        ("u", "for (i = a; i < n; i += 3)"),
        ("int", "for (i = a; i < (int)n; i += 2)"),
        ("int", "for (i = (int)(n - a) - 1; i >= 0; i--)"),
        ("u", "for (i = a; i < n; i++, n -= h & 1u)"),
    ];
    let test = "if ((int)n < (int)a || n - a > MOST || n + 4u < a) return 0u;";
    let loops = heads.map(|(ty, head)| (ty, test, head.to_string(), "n", false));
    check("other", &program(&loops), &BOTH);
}
