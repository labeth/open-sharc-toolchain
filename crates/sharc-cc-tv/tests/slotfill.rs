// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Slot filling (sharc-cc `slotfill`) under the machine-IR check: the filled code of a
//! program with frame spills, pointer stores and renamed loads is PROVEN, and the two
//! seeded misplacements of `sharc_cc::hooks::inject` are COUNTEREXAMPLEs:
//!
//! * `slotfill_ignore_memory`: memory dependences ignored, so a load moves above a store
//!   through another pointer that may write its word;
//! * `slotfill_rename_live`: a load renamed into a register whose old value is still read
//!   after the run.

use sharc_cc::driver::parse_args;
use std::sync::OnceLock;

/// Loads after pointer stores, more live values than registers (frame spills), and loads
/// right before their use that only renaming lets move up. Ten carried values keep the
/// hot loop's registers busy, so a renamed load's candidate registers include live ones
/// (with fewer, the allocation leaves only dead ones and `slotfill_rename_live` cannot fire).
const SRC: &str = r#"
struct st { float a[40]; float k[8]; };
float run(struct st *s, float *out, const float *in, int n)
{
    float acc = 0.0f, z1 = s->a[0], z2 = s->a[1], z3 = s->a[2], z4 = s->a[3];
    float z5 = s->a[10], z6 = s->a[11], z7 = s->a[12], z8 = s->a[13];
    float z9 = s->a[22], z10 = s->a[23];
    for (int i = 0; i < n; i++) {
        float x = in[i];
        float y = x * s->k[0] + z1 * s->k[1];
        out[2 * i] = y;
        float w = s->a[5] * y + s->a[6] * z2;
        z1 = z2 * s->k[2] - w;
        out[2 * i + 1] = w;
        z2 = s->a[7] * z3 + y * s->k[3];
        z3 = z4 * s->k[4] + s->a[8] * x;
        z4 = w * s->k[5] - y * s->k[6] + s->a[9];
        z5 = z6 * s->a[14] + z7 * s->a[15] + x;
        z6 = z7 * s->a[16] - z8 * s->a[17] + w;
        z7 = z8 * s->a[18] + z5 * s->a[19];
        z8 = z5 * s->a[20] - z6 * s->a[21] + y;
        z9 = z10 * s->a[24] + z9 * s->a[25] + x;
        z10 = z9 * s->a[26] - z10 * s->a[27] + w;
        acc = acc + z1 * z2 + z3 * z4 + s->k[7] * w + z5 * z8 + z6 * z7 + z9 * z10;
    }
    s->a[0] = z1; s->a[1] = z2; s->a[2] = z3; s->a[3] = z4;
    s->a[10] = z5; s->a[11] = z6; s->a[12] = z7; s->a[13] = z8;
    s->a[22] = z9; s->a[23] = z10;
    return acc;
}
"#;

fn install() {
    static V: OnceLock<()> = OnceLock::new();
    V.get_or_init(|| {
        // Allocation order: in least-recently-freed order (REQ-TC-220) a renamed load's
        // candidate registers are all dead and `slotfill_rename_live` cannot fire.
        std::env::set_var("SHARC_CC_LRU_DATA", "0");
        sharc_cc_tv::install();
    });
}

fn compile(src: &str) -> Result<String, String> {
    install();
    let args: Vec<String> = ["-fvalidate", "-S", "t.c"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let o = parse_args(&args).unwrap();
    sharc_cc::driver::to_asm(src, "t.c", &o)
}

/// Compiles `SRC` with the switch `name` on; the result must be a slotfill counterexample.
fn rejected(name: &str) {
    sharc_cc::hooks::inject::set(name, true);
    let r = compile(SRC);
    sharc_cc::hooks::inject::set(name, false);
    let e = r.expect_err("validation must reject the injected slot filling bug");
    assert!(
        e.contains("after pass slotfill") && e.contains("COUNTEREXAMPLE"),
        "{}",
        e
    );
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-337
#[test]
fn filled_code_validates() {
    compile(SRC).unwrap();
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-337
#[test]
fn ignored_memory_dependence_is_a_counterexample() {
    rejected("slotfill_ignore_memory");
}

// TRLC-LINKS: REQ-TC-333, REQ-TC-337
#[test]
fn renamed_live_register_is_a_counterexample() {
    rejected("slotfill_rename_live");
}
