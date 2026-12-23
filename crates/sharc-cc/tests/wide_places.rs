// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Paired loops of 40-bit values (`crate::simd`, `mixed`) wherever their arrays lie: a stream
//! moves value by value over the others, for zero to eight iterations. The kernels store one or
//! two values an iteration, step up, down, by two and against each other, load after a store,
//! and read what one of the two iterations before stored. The arrays are in the default form
//! (two words a value) and native 40-bit objects. The reference is the interpreter on the
//! unoptimised IR.

mod outrun;
mod simrun;

use outrun::{check, opts, with_out, BOTH};
use sharc_cc::driver::to_asm;

/// The bodies of the kernels: `x` is read, `y` and `z` are written or read.
const BODIES: [&str; 10] = [
    "D v = x[i]; y[i] = F(v, k);",
    "D v = x[i]; y[i] = F(v, k); z[i] = F(k, v) - v;",
    "D v = x[2 * i]; y[2 * i] = F(v, k); y[2 * i + 1] = F(k, v);",
    "D v = x[-i]; y[-i] = F(v, k);",
    "D v = x[i]; y[-i] = F(v, k);",
    "D v = x[i]; y[i] = F(v, k); D w = z[i]; z[i] = F(w, v);",
    "D v = x[i], w = x[i + 1]; y[i] = F(v, w) * k;",
    "D v = y[i]; y[i + 1] = F(v, k);",
    "y[i + 1] = F(x[i], k); z[i] = F(y[i], k);",
    "D v = y[i]; y[i + 2] = F(v, k);",
];

/// `at` gives the places of `x`, `y` and `z` in values.
const DRIVER: &str = r#"
typedef unsigned int u;
typedef double D;
#define F(a, b) ((a) * ((b) + (a) * ((D)-0.25f + (a) * ((D)0.125f + (a) * (b)))) - (b))
D Q mem[72];
D kept[72];
volatile D factor = 0.75f;
u out[OUT], nout;
__attribute__((noinline)) static void fill(void)
{
    u v = 5u;
    for (int i = 0; i < 72; i++) {
        v = v * 1664525u + 1013904223u;
        mem[i] = (D)((int)(v >> 20) - 2048) * (D)0x1p-11f + (D)(int)(v & 255u) * (D)0x1p-31f;
    }
}
__attribute__((noinline)) static void note(void)
{
    u h = 2166136261u;
    for (int i = 0; i < 72; i++)
        kept[i] = mem[i];
    for (u i = 0; i < 2 * 72; i++)
        h = (h ^ ((u *)kept)[i]) * 16777619u;
    out[nout % OUT] = out[nout % OUT] * 31u + h;
    nout++;
}
"#;

/// The program that moves stream `moved` (0 to 2) over the others for every kernel.
fn program(native: bool, moved: usize) -> String {
    let (mut kernels, mut calls) = (String::new(), String::new());
    for (j, body) in BODIES.iter().enumerate() {
        kernels += &format!(
            "__attribute__((noinline)) void w{j}(const D Q *x, D Q *y, D Q *z, D k, int n)\n{{\n\
             for (int i = 0; i < n; i++) {{ {body} }}\n}}\n"
        );
        calls +=
            &format!("fill(); w{j}(mem + at[0], mem + at[1], mem + at[2], factor, n); note();\n");
    }
    let space = if native { "__dm40" } else { "" };
    format!(
        "#define Q {space}\n{DRIVER}{kernels}int main(void)\n{{\nfor (int n = 0; n <= 8; n++)\n\
         for (int d = 10; d <= 46; d++) {{\nint at[3] = {{ 20, 28, 37 }};\nat[{moved}] = d;\n{calls}}}\n\
         return 7;\n}}\n"
    )
}

/// The option sets: both processors, `double` in 40 bits.
fn wide() -> [Vec<&'static str>; 2] {
    BOTH.map(|cpu| [&["-fdouble=40"], cpu].concat())
}

/// Checks the kernels with every stream moved in turn.
fn anywhere(native: bool) {
    for moved in 0..3 {
        for flags in wide() {
            let name = format!("stream {moved}");
            check(&name, &program(native, moved), &[&flags]);
        }
    }
}

// TRLC-LINKS: REQ-TC-1592, REQ-TC-1594, REQ-TC-1595
#[test]
fn streams_anywhere_in_the_default_form() {
    anywhere(false);
}

// TRLC-LINKS: REQ-TC-1592, REQ-TC-1594, REQ-TC-1595
#[test]
fn streams_anywhere_as_native_objects() {
    anywhere(true);
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1591
/// The tests above run paired loops: the code that `main` calls exchanges values between the
/// processing elements. Kernel 4 steps against itself, 7 and 8 need the value of the iteration
/// before; 2 and 9 gain only in some of the forms.
#[test]
fn the_kernels_are_paired() {
    let paired = |native, flags: &Vec<&str>| {
        let asm = to_asm(&with_out(&program(native, 0)), "wide.c", &opts(flags)).unwrap();
        let exchanges = |j: &usize| kernel(&asm, *j).contains("<->");
        (0..BODIES.len()).filter(exchanges).collect::<Vec<_>>()
    };
    let [first, second] = wide();
    assert_eq!(paired(false, &first), [0, 1, 3, 5, 6]);
    assert_eq!(paired(false, &second), [0, 1, 3, 5, 6, 9]);
    assert_eq!(paired(true, &first), [0, 1, 2, 3, 5, 6, 9]);
    assert_eq!(paired(true, &second), [0, 1, 2, 3, 5, 6, 9]);
}

/// The code that `main` calls for kernel `j`: a copy for its constant arguments, if there is one.
fn kernel(asm: &str, j: usize) -> &str {
    let code = asm
        .split_once(&format!("\n_w{j}.cp:"))
        .or_else(|| asm.split_once(&format!("\n_w{j}:")));
    code.unwrap().1.split("\n_").next().unwrap()
}
