// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Slot filling (`sharc_cc::slotfill`): a filter bank with more state than registers
//! (frame spills), stores through output pointers and loads right before their uses. The
//! filled build computes the same words as the unfilled one in mirsim and has fewer
//! instructions; moves really land in computations away from their place.

use sharc_cc::driver::Opts;

const SRC: &str = r#"
struct st { float a[40]; float k[8]; };
struct st S;
float in[64], out[128], res[4];

__attribute__((noinline)) float run(struct st *s, float *o, const float *x0, int n)
{
    float acc = 0.0f, z1 = s->a[0], z2 = s->a[1], z3 = s->a[2], z4 = s->a[3];
    for (int i = 0; i < n; i++) {
        float x = x0[i];
        float y = x * s->k[0] + z1 * s->k[1];
        o[2 * i] = y;
        float w = s->a[5] * y + s->a[6] * z2;
        z1 = z2 * s->k[2] - w;
        o[2 * i + 1] = w;
        z2 = s->a[7] * z3 + y * s->k[3];
        z3 = z4 * s->k[4] + s->a[8] * x;
        z4 = w * s->k[5] - y * s->k[6] + s->a[9];
        acc = acc + z1 * z2 + z3 * z4 + s->k[7] * w;
    }
    s->a[0] = z1; s->a[1] = z2; s->a[2] = z3; s->a[3] = z4;
    return acc;
}

int main(void)
{
    for (int i = 0; i < 40; i++) S.a[i] = 0.01f * (float)(i % 7) - 0.02f;
    for (int i = 0; i < 8; i++) S.k[i] = 0.1f * (float)(i + 1) - 0.35f;
    for (int i = 0; i < 64; i++) in[i] = (float)((i * 37) % 19) * 0.05f - 0.4f;
    for (int r = 0; r < 4; r++) res[r] = run(&S, out, in, 64);
    return 0;
}
"#;

/// The words of `out` and `res` after `main`, and the instruction count of `run`.
fn build(fill: bool) -> (Vec<u32>, usize) {
    sharc_cc::slotfill::with_slotfill(fill, || {
        let m = sharc_cc::c_to_sir(SRC, "sf.c", &Opts::default()).unwrap();
        let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
        let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        s.fuel = 20_000_000;
        s.call("_main", &[], &[]).unwrap();
        let mut words = s.read_global("_out", 128).unwrap();
        words.extend(s.read_global("_res", 4).unwrap());
        let run = funcs.iter().find(|f| f.name == "_run").unwrap();
        (words, run.insts.len())
    })
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-333
#[test]
fn filled_build_is_bit_identical_and_shorter() {
    // Allocation order: the least-recently-freed order (REQ-TC-220) already keeps freed
    // registers apart, which leaves slot filling nothing to fill in this kernel.
    std::env::set_var("SHARC_CC_LRU_DATA", "0");
    let (plain, n_plain) = build(false);
    let (filled, n_filled) = build(true);
    assert_eq!(plain, filled);
    assert!(n_filled < n_plain, "{} -> {}", n_plain, n_filled);
}
