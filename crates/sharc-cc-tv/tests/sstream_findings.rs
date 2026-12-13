// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Struct streams (sharc-cc sstream.rs) are validated at stage `sstream`: a struct stream
//! variant validates, and the seeded bug `sstream_wrong_step` (the last read stepping one word
//! too far) is a counterexample that fails the compilation (REQ-TC-468), although the variant
//! is only finished to compare it.

use sharc_cc::driver::parse_args;

// TRLC-LINKS: REQ-TC-468, REQ-TC-535
/// A loop that updates twelve fields of a state struct per iteration, all beyond a six-bit
/// offset, at steps of 1, 2, 5 and 12 words and back by 48 (a modify register); the struct's
/// own buffer, indexed by the loop counter, may alias every field, so the fields stay in the
/// struct (a struct stream applies).
fn struct_source() -> String {
    let offs = (0..12).map(|k| 40 + [0, 1, 3, 8][k % 4] + 20 * (k / 4));
    let steps: String = offs
        .map(|o| format!("        t = s->w[{o}]; y = y * t + 0.5f; s->w[{o}] = y * 0.25f;\n"))
        .collect();
    format!(
        "struct st {{ float w[128]; }};\n\
         void run(struct st *s, int n)\n{{\n\
         \x20   for (int i = 0; i < n; i++) {{\n        float y = s->w[i & 127], t;\n{steps}\
         \x20       s->w[(i + 1) & 127] = y;\n    }}\n}}\n"
    )
}

// TRLC-LINKS: REQ-TC-468, REQ-TC-535
#[test]
fn a_wrong_struct_stream_step_is_a_counterexample() {
    std::env::set_var("SIR_TV_STAGE", "sstream");
    sharc_cc_tv::install();
    let args: Vec<String> = ["-fvalidate", "-O2", "-ffast-math", "-S", "t.c"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let o = parse_args(&args).unwrap();
    let ok = sharc_cc::driver::to_asm(&struct_source(), "t.c", &o);
    assert!(ok.is_ok(), "{ok:?}");
    sharc_cc::hooks::inject::set("sstream_wrong_step", true);
    let r = sharc_cc::driver::to_asm(&struct_source(), "t.c", &o);
    sharc_cc::hooks::inject::set("sstream_wrong_step", false);
    let e = r.expect_err("validation must reject the seeded struct stream step");
    assert!(
        e.contains("after pass sstream") && e.contains("COUNTEREXAMPLE"),
        "{e}"
    );
}
