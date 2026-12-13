// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! A validator finding in a variant the compiler finishes only to compare it (sharc-cc
//! `FnCompiler::with_streams`: frame stream variants, kept only when estimated cheaper)
//! fails the compilation: the seeded bug `fstream_wrong_step` exists only in those variants.

use sharc_cc::driver::parse_args;

// TRLC-LINKS: REQ-TC-468
/// A loop that reads sixty spilled invariants once per iteration, in order (a frame
/// stream applies).
fn source() -> String {
    let consts: String = (0..60)
        .map(|k| format!("    float c{k} = k[{k}] * k[{}];\n", k + 1))
        .collect();
    let steps: String = (0..30)
        .map(|k| format!("        y = y * c{} + c{};\n", 2 * k, 2 * k + 1))
        .collect();
    format!(
        "void run(float *out, const float *in, const float *k, int n)\n{{\n{consts}\
         \x20   for (int i = 0; i < n; i++) {{\n        float y = in[i];\n{steps}\
         \x20       out[i] = y;\n    }}\n}}\n"
    )
}

// TRLC-LINKS: REQ-TC-468
#[test]
fn a_wrong_stream_step_is_a_counterexample() {
    std::env::set_var("SIR_TV_STAGE", "fstream");
    sharc_cc_tv::install();
    // SISD: with SIMD on, the loop is iteration-paired (REQ-TC-711) and reads its invariants
    // from the pair pool, where no frame stream applies.
    let args: Vec<String> = ["-fvalidate", "-O2", "-ffast-math", "-fno-simd", "-S", "t.c"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let o = parse_args(&args).unwrap();
    sharc_cc::hooks::inject::set("fstream_wrong_step", true);
    let r = sharc_cc::driver::to_asm(&source(), "t.c", &o);
    sharc_cc::hooks::inject::set("fstream_wrong_step", false);
    let e = r.expect_err("validation must reject the seeded stream step");
    assert!(
        e.contains("after pass fstream") && e.contains("COUNTEREXAMPLE"),
        "{e}"
    );
}
