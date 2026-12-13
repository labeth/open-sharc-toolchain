// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Multiplier/ALU pairs scheduled in straight-line code (crate::mfpair): a two-band state
//! variable filter and an envelope follower per sample, whose multiplications and
//! additions, subtractions and absolute values belong to independent chains. Checked bit
//! for bit: interpreter against mirsim and the `sharc` simulator at `-O2` and `-Os`, with
//! signed zeros, infinities and NaN among the inputs; multiplier/ALU instructions must
//! appear in the filter's assembly.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
float st[8];
float co[8] = {0.25f, 0.5f, 0.125f, 0.75f, 0.0625f, 0.375f, 0.875f, 0.3f};
float xs[64];
float out[256];
int nout;

#include <math.h>

/* Two SVF bands and an envelope: the chains are independent, so a multiplication of one
   band can share an instruction with an addition of the other. A call in the loop keeps it
   from being modulo scheduled, so its body stays straight-line code. */
__attribute__((noinline)) void note(float v) { out[nout++ & 255] = v; }

__attribute__((noinline)) void svf2(float *s, const float *c, const float *x, int n)
{
    for (int i = 0; i < n; i++) {
        float in = x[i];
        float hp0 = in - s[0] - c[0] * s[1];
        float bp0 = c[1] * hp0 + s[1];
        float lp0 = c[1] * bp0 + s[0];
        float hp1 = in - s[2] - c[2] * s[3];
        float bp1 = c[3] * hp1 + s[3];
        float lp1 = c[3] * bp1 + s[2];
        float e = fabsf(in - s[4]) * c[4] + s[5] * c[5];
        float g = fabsf(lp0 - lp1) * c[6] - s[6] * c[7];
        /* Extra independent band-mix envelope keeps the loop compute-bound even after
           slotfill eviction chains pack DM moves into single-operation slots. */
        float h = fabsf(bp0 - bp1) * c[4] + (hp0 + hp1) * c[5];
        e = e + h * c[0];
        s[0] = lp0; s[1] = bp0; s[2] = lp1; s[3] = bp1;
        s[4] = in; s[5] = e; s[6] = g;
        note(lp0 * c[6] + lp1 * c[7] + e - g);
    }
}

unsigned seed = 7u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

int main(void)
{
    union { unsigned u; float f; } sp[6] = {{0x80000000u}, {0x7F800000u}, {0xFF800000u},
                                            {0x7FC00000u}, {0x00000000u}, {0x7F7FFFFFu}};
    for (int i = 0; i < 64; i++)
        xs[i] = rnd();
    svf2(st, co, xs, 64);
    for (int k = 0; k < 6; k++)
        xs[10 * k + 3] = sp[k].f;
    svf2(st, co, xs, 64);
    return 3;
}
"#;

fn interp() -> Vec<u32> {
    let tu = cfront::parse(SRC, "mf.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", 256).unwrap()
}

// TRLC-LINKS: REQ-TC-340, REQ-TC-341, REQ-TC-342, REQ-TC-343
#[test]
fn mf_pairs_bit_exact() {
    let want = interp();
    let m = sharc_cc::c_to_sir(SRC, "mf.c", &Opts::default()).unwrap();
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 50_000_000;
    s.call("_main", &[], &[]).unwrap();
    assert_eq!(s.read_global("_out", 256).unwrap(), want, "mirsim");
    for (name, o) in [
        ("-O2", Opts::default()),
        (
            "-Os",
            Opts {
                opt_size: true,
                ..Default::default()
            },
        ),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("mf.c", SRC)], &o).unwrap();
        assert_eq!(code, 3, "{}", name);
        let at = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..256).map(|k| s.read_dm32(at + k).unwrap()).collect();
        assert_eq!(got, want, "{}", name);
    }
}

// TRLC-LINKS: REQ-TC-340, REQ-TC-341, REQ-TC-343
#[test]
fn mf_pairs_in_assembly() {
    let m = sharc_cc::c_to_sir(SRC, "mf.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let rest = &asm[asm.find("_svf2:").unwrap()..];
    let body = &rest[..rest.find(".size").unwrap_or(rest.len())];
    // `Fm = F.. * F.., Fa = ..` (multiplier first, PGR 11-92).
    let pair = |l: &str| {
        let mut parts = l.trim().split(", ");
        let mul = parts.next().is_some_and(mul_half);
        mul && parts.next().is_some_and(alu_half)
    };
    let pairs: Vec<&str> = body.lines().filter(|l| pair(l)).collect();
    assert!(pairs.len() >= 2, "{}", body);
    // An absolute value as the ALU half, and a pair that also moves data.
    assert!(pairs.iter().any(|l| l.contains("ABS")), "{}", body);
    assert!(pairs.iter().any(|l| l.contains("DM(")), "{}", body);
}

/// A float multiplication.
fn mul_half(p: &str) -> bool {
    p.starts_with('F') && p.contains(" * ")
}

/// A float ALU operation of a multiplier/ALU instruction: addition, subtraction or ABS.
fn alu_half(p: &str) -> bool {
    let op = [" + ", " - ", "ABS"].iter().any(|o| p.contains(o));
    p.starts_with('F') && op
}
