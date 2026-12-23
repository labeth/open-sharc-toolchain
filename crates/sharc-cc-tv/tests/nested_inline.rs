// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Nested inlining under `-fvalidate`: `<math.h>`'s inline `fminf`/`fmaxf` call the header's
//! bit-cast helpers, which `inline_calls` inlines in the same step; the check expands calls
//! as deep as they nest, so the step is proven (one level left the helpers opaque: UNKNOWN).

use repo_policy::needs::{have, SOLVERS};

const SRC: &str = r#"
#include <math.h>
float clamp(float x, float lo, float hi) { return fminf(fmaxf(x, lo), hi); }
"#;

// TRLC-LINKS: REQ-TC-523
#[test]
fn nested_header_helpers_are_proven() {
    if !have(sir_smt::solver::available(), SOLVERS) {
        return;
    }
    let v = sharc_cc_tv::install();
    let args: Vec<String> = ["-fvalidate", "-O2", "-S", "clamp.c"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let o = sharc_cc::driver::parse_args(&args).unwrap();
    let asm = sharc_cc::driver::to_asm(SRC, "clamp.c", &o).expect("validated build");
    let body = asm.split("_clamp:").nth(1).unwrap_or("");
    assert!(!body.contains("CJUMP"), "inlined:\n{}", asm);
    let st = v.stats.lock().unwrap();
    assert!(st.cex.is_empty(), "{:?}", st.cex);
    let ic = &st.passes["inline_calls"];
    assert!(ic.proven >= 1 && ic.unknown == 0, "{:?}", ic);
}

// TRLC-LINKS: REQ-TC-523
#[test]
fn call_depth_counts_nested_defined_calls() {
    let m = sir::parse_module(
        "func @a() -> i32 {\nbb0():\n  %0: i32 = const 1\n  ret %0\n}\n\
         func @b() -> i32 {\nbb0():\n  %0: i32 = call @a()\n  ret %0\n}\n\
         func @c() -> i32 {\nbb0():\n  %0: i32 = call @b()\n  ret %0\n}\n\
         func @r() -> i32 {\nbb0():\n  %0: i32 = call @r()\n  ret %0\n}\n",
    )
    .unwrap();
    assert_eq!(sharc_cc_tv::call_depth(&m), sharc_cc_tv::EXPAND_MAX);
    let mut m2 = m.clone();
    m2.funcs.retain(|f| f.name != "r");
    assert_eq!(sharc_cc_tv::call_depth(&m2), 2);
}
