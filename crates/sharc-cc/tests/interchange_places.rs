// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Interchanged cascades (`sir::interchange`) wherever their arrays lie: the output, the input and
//! the state of the sections move, one at a time, word by word over all the others and over the
//! word that holds the number of sections, for zero to five samples and zero to three sections.
//! The kernels differ in the first sample and section, in the offsets of the two streams and in
//! how the number of sections is given. The values are integers of three bits, so that a number
//! of sections overwritten by the output stays small. The reference is the interpreter on the
//! unoptimised IR.

mod outrun;
mod simrun;

use outrun::{check, opts, with_out, BOTH};
use sir::opt::OptEvent;

/// First sample, first section, and the offsets of the input and of the output.
const FORMS: [(&str, u32, i32, i32); 8] = [
    ("0", 0, 0, 0),
    ("1", 0, 0, 0),
    ("0", 1, 0, 0),
    ("3", 2, 1, -1),
    ("-2", 0, 2, 3),
    ("from", 0, 0, 0),
    ("from", 1, -1, 1),
    ("0", 0, 1, 0),
];

/// The number of sections as the kernels read it: again for every section, or an argument.
const SECTIONS: [&str; 2] = ["*ns", "sections"];

/// The kernels of [`FORMS`] with the number of sections written `sections`.
fn kernels(sections: &str) -> String {
    let kernel = |(j, (first, k0, i, o)): (usize, &(&str, u32, i32, i32))| {
        format!(
            "void c{j}(const int *ns, int sections, const int *c, int *z, const int *in, int *to, int n)\n{{\n\
             for (int i = {first}; i < n; i++) {{\nint x = in[i + {i}];\n\
             for (int k = {k0}; k < {sections}; k++) {{\n\
             int y = (c[3 * k] * x + z[2 * k]) & 7;\n\
             z[2 * k] = (c[3 * k + 1] * x + z[2 * k + 1]) & 7;\n\
             z[2 * k + 1] = (c[3 * k + 2] * x - y) & 7;\nx = y;\n}}\nto[i + {o}] = x;\n}}\n}}\n"
        )
    };
    FORMS.iter().enumerate().map(kernel).collect()
}

/// `at` gives the places of the input, the state and the output; `moved` is the one that moves.
/// The number of sections is at word 6, the coefficients are at word 20.
const DRIVER: &str = r#"
typedef unsigned int u;
int mem[88], from, at[3];
u out[OUT], nout;
static void fill(int sections)
{
    u v = 5u;
    for (int i = 0; i < 88; i++) {
        v = v * 1664525u + 1013904223u;
        mem[i] = (int)(v >> 29);
    }
    mem[6] = sections;
}
static void note(void)
{
    u h = 2166136261u;
    for (int i = 0; i < 88; i++)
        h = (h ^ (u)mem[i]) * 16777619u;
    out[nout % OUT] = out[nout % OUT] * 31u + h;
    nout++;
}
#define CALL(f, k, n) fill(k); f(mem + 6, k, mem + 20, mem + at[1], mem + at[0], mem + at[2], n); note();
"#;

/// The program that moves array `moved` over the others and runs every kernel at each place.
fn program(sections: &str, moved: usize) -> String {
    let calls: String = (0..FORMS.len())
        .map(|j| format!("CALL(c{j}, k, n)\n"))
        .collect();
    format!(
        "{DRIVER}{}int main(void)\n{{\nfor (int c = 0; c < 20; c++) {{\n\
         int n = c % 5 + (c % 5 == 4), k = c % 4;\nfrom = c / 5;\n\
         for (int d = 4; d <= 44; d++) {{\nat[0] = 34; at[1] = 10; at[2] = 46;\n\
         at[{moved}] = d;\n{calls}}}\n}}\nreturn 7;\n}}\n",
        kernels(sections)
    )
}

/// The functions of `src` that the pass changed.
fn interchanged(src: &str) -> Vec<String> {
    let mut m = sharc_cc::c_lower(&with_out(src), "ip.c", &opts(&[])).unwrap();
    let mut hit = Vec::new();
    let mut seen = |e: &OptEvent| {
        if let OptEvent::Function {
            pass: "interchange_cascades",
            before,
            after,
            ..
        } = e
        {
            if before != after {
                hit.push(after.name.clone());
            }
        }
    };
    sir::opt::optimize_observed(&mut m, Some(&mut seen));
    hit
}

// TRLC-LINKS: REQ-TC-211
#[test]
fn every_kernel_is_interchanged() {
    for sections in SECTIONS {
        let hit = interchanged(&program(sections, 2));
        for j in 0..FORMS.len() {
            assert!(hit.contains(&format!("_c{j}")), "{sections} {j}: {hit:?}");
        }
    }
}

// TRLC-LINKS: REQ-TC-211
#[test]
fn an_input_anywhere() {
    for s in SECTIONS {
        check(s, &program(s, 0), &BOTH);
    }
}

// TRLC-LINKS: REQ-TC-211
#[test]
fn a_state_anywhere() {
    for s in SECTIONS {
        check(s, &program(s, 1), &BOTH);
    }
}

// TRLC-LINKS: REQ-TC-211
#[test]
fn an_output_anywhere() {
    for s in SECTIONS {
        check(s, &program(s, 2), &BOTH);
    }
}
