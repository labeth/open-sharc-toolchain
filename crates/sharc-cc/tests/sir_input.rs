// SPDX-License-Identifier: GPL-3.0-or-later
//! `.sir` inputs get what the command line gives C inputs (sharc_cc::sirin).

use sharc_cc::driver::{parse_args, to_sir};

const MIN: &str = "\
extern func @_fminf(f32, f32) -> f32
extern func @_sinf(f32) -> f32
func @_k(f32, f32) -> f32 export {
bb0(%0: f32, %1: f32):
  %2: f32 = call @_fminf(%0, %1)
  %3: f32 = div %2, %1
  %4: f32 = call @_sinf(%3)
  ret %4
}
";

fn compiled(flags: &[&str]) -> sir::Module {
    let mut args: Vec<String> = flags.iter().map(|s| s.to_string()).collect();
    args.push("k.sir".into());
    let o = parse_args(&args).unwrap();
    to_sir(MIN, "k.sir", &o).unwrap()
}

fn ops(m: &sir::Module) -> String {
    m.func("_k").unwrap().to_string()
}

// TRLC-LINKS: REQ-TC-151
#[test]
fn libm_calls_mean_what_math_h_makes_them() {
    // -O2: fminf with C's NaN rules (no library call, no MIN); sinf stays a call
    let o2 = ops(&compiled(&["-O2"]));
    assert!(!o2.contains("@_fminf") && !o2.contains(" min "), "{}", o2);
    // sinf stays a call; <math.h> declares it `const`, so the call touches no program memory
    // (`call.nomem`, cfront headers.rs since the loop-state-across-libm-calls change).
    assert!(o2.contains("call.nomem @_sinf("), "{}", o2);
    assert!(!o2.contains("div.fast"), "{}", o2);
    // -ffast-math: one MIN, and the division is the fast one, as for C
    let fast = ops(&compiled(&["-O2", "-ffast-math"]));
    assert!(
        fast.contains("= min ") && fast.contains("div.fast"),
        "{}",
        fast
    );
    // -Os reaches the function
    let os = compiled(&["-Os"]);
    assert!(os.func("_k").unwrap().attrs.opt_size);
}

// TRLC-LINKS: REQ-TC-151
#[test]
fn reserved_prec_is_refused() {
    let src = MIN.replace(") -> f32 export {", ") -> f32 export prec f40 {");
    let o = parse_args(&["-O2".into(), "k.sir".into()]).unwrap();
    let e = to_sir(&src, "k.sir", &o).unwrap_err();
    assert!(e.contains("reserved"), "{}", e);
}

// TRLC-LINKS: REQ-TC-521, REQ-TC-522
/// A Faust-shaped chain of fmaxf/fminf calls (more sites than the inlining budget's 64
/// larger copies would cover at five inlines each): at -O2 no call of a wrapper, of the
/// header's fmaxf/fminf or of their bit casts is left, and none of those functions is
/// emitted any more.
#[test]
fn header_helpers_inline_at_every_site() {
    let mut src = String::from(
        "extern func @_fmaxf(f32, f32) -> f32\nextern func @_fminf(f32, f32) -> f32\n\
         func @_k(f32, f32) -> f32 export {\nbb0(%0: f32, %1: f32):\n",
    );
    for k in 0..40 {
        let f = if k % 2 == 0 { "_fmaxf" } else { "_fminf" };
        let x = if k == 0 { 0 } else { k + 1 };
        src += &format!("  %{}: f32 = call @{}(%{}, %1)\n", k + 2, f, x);
    }
    src += "  ret %41\n}\n";
    let o = parse_args(&["-O2".to_string(), "k.sir".to_string()]).unwrap();
    let m = to_sir(&src, "k.sir", &o).unwrap();
    let names: Vec<&str> = m.funcs.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["_k"]);
    assert!(!ops(&m).contains("call"), "{}", ops(&m));
}
