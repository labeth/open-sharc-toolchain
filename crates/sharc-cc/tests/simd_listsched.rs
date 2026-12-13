// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! End-to-end verification of pressure-bounded SHARC+ list scheduling inside SIMD regions
//! (`REQ-TC-680`): two independent 2-lane 4-tap Hermite cubic interpolators sharing 4 live-in
//! coefficients plus 2 per-chain fractions in one straight-line loop body stay within the
//! 16-register R budget on `adsp-2156x` (instead of blowing up to 18 > 16 under unconstrained
//! critical-path hoisting), keeping the SIMD region stack-free, passing `racheck` and
//! `SHARC_CC_SLP_TV_STRICT=1`, and running bit-exact at `-O2` and `-Os`.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

const SRC: &str = r#"
float out[256];
int nout;
static void put(float v) { out[nout++] = v; }

unsigned seed = 29u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

/* Two independent 2-lane 4-tap cubic Hermite chains sharing 4 live-in coefficients (c0..c3)
 * plus 2 per-chain fractions (f0, f1) in one straight-line block: original R pressure is <= 13,
 * while unconstrained critical-path list scheduling hoists both chains together past 16 R-regs. */
void dual_hermite(const float *d0, const float *d1, const float *k, float *y, int n)
{
    float c0 = k[0], c1 = k[1], c2 = k[2], c3 = k[3];
    for (int i = 0; i < n; i++) {
        float f0 = k[4] + (float)i * 0.01f;
        float f1 = k[5] + (float)i * 0.02f;
        int o = i * 8;

        float a0 = d0[o + 0], b0 = d0[o + 1];
        float a1 = d0[o + 2], b1 = d0[o + 3];
        float a2 = d0[o + 4], b2 = d0[o + 5];
        float a3 = d0[o + 6], b3 = d0[o + 7];
        float u0 = c0 * (a2 - a1) + c1 * (a0 - a3);
        float u1 = (u0 * f0 + a3 + c2 * a1) - (c3 * a2 + c1 * a0);
        float r0 = a2 + f0 * (f0 * u1 + c1 * (a1 - a3));
        float v0 = c0 * (b2 - b1) + c1 * (b0 - b3);
        float v1 = (v0 * f0 + b3 + c2 * b1) - (c3 * b2 + c1 * b0);
        float r1 = b2 + f0 * (f0 * v1 + c1 * (b1 - b3));

        float p0 = d1[o + 0], q0 = d1[o + 1];
        float p1 = d1[o + 2], q1 = d1[o + 3];
        float p2 = d1[o + 4], q2 = d1[o + 5];
        float p3 = d1[o + 6], q3 = d1[o + 7];
        float w0 = c0 * (p2 - p1) + c1 * (p0 - p3);
        float w1 = (w0 * f1 + p3 + c2 * p1) - (c3 * p2 + c1 * p0);
        float r2 = p2 + f1 * (f1 * w1 + c1 * (p1 - p3));
        float z0 = c0 * (q2 - q1) + c1 * (q0 - q3);
        float z1 = (z0 * f1 + q3 + c2 * q1) - (c3 * q2 + c1 * q0);
        float r3 = q2 + f1 * (f1 * z1 + c1 * (q1 - q3));

        y[i * 4 + 0] = r0;
        y[i * 4 + 1] = r1;
        y[i * 4 + 2] = r2;
        y[i * 4 + 3] = r3;
    }
}

float d0_buf[128], d1_buf[128], kv[6], ybuf[64];

int main(void)
{
    for (int i = 0; i < 128; i++) {
        d0_buf[i] = rnd();
        d1_buf[i] = rnd();
    }
    kv[0] = 1.5f;
    kv[1] = 0.5f;
    kv[2] = 2.0f;
    kv[3] = 2.5f;
    kv[4] = 0.25f;
    kv[5] = 0.35f;
    dual_hermite(d0_buf, d1_buf, kv, ybuf, 16);
    for (int i = 0; i < 64; i++) put(ybuf[i]);
    return nout;
}
"#;

// TRLC-LINKS: REQ-TC-680
fn interp() -> (u32, Vec<u32>) {
    let tu = cfront::parse(SRC, "simd_listsched.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    let n = it.read_global("_nout", 1).unwrap()[0];
    (n, it.read_global("_out", 256).unwrap())
}

// TRLC-LINKS: REQ-TC-680
fn sim_out(o: &Opts, n: u32) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("simd_listsched.c", SRC)], o).unwrap();
    assert_eq!(code, n);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..n).map(|i| s.read_dm32(base + i).unwrap()).collect()
}

// TRLC-LINKS: REQ-TC-680
fn fn_asm(cpu: Cpu) -> String {
    let o = Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(SRC, "simd_listsched.c", &o).unwrap();
    let start = asm.find("_dual_hermite:").unwrap();
    asm[start..].split(".size").next().unwrap().to_string()
}

// TRLC-LINKS: REQ-TC-680
fn assert_simd_stack_free(asm: &str, cpu: Cpu) {
    let mut in_simd = false;
    let mut regions = 0usize;
    for line in asm.lines() {
        if line.contains("BIT SET MODE1") && line.contains("200000") {
            in_simd = true;
            regions += 1;
            continue;
        }
        if line.contains("BIT CLR MODE1") && line.contains("200000") {
            in_simd = false;
            continue;
        }
        if in_simd {
            assert!(
                !line.contains("I6") && !line.contains("I7"),
                "{cpu:?}: stack access inside SIMD region: {line}\n{asm}"
            );
        }
    }
    assert!(
        regions >= 1,
        "{cpu:?}: expected multi-chain SIMD region preserved:\n{asm}"
    );
}

// TRLC-LINKS: REQ-TC-680
fn check_mode_outputs((cpu, opt_size): (Cpu, bool), n: u32, want: &[u32]) {
    let o = Opts {
        cpu,
        opt_size,
        ..Default::default()
    };
    let got = sim_out(&o, n);
    let mode = if opt_size { "-Os" } else { "-O2" };
    for (i, (g, w)) in got.iter().zip(want).enumerate() {
        assert_eq!(g, w, "{cpu:?} {mode}: out[{i}]");
    }
}

// TRLC-LINKS: REQ-TC-680
#[test]
fn simd_multi_chain_region_preserved_on_sharc_plus() {
    std::env::set_var("SHARC_CC_CHECK_RA", "1");
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let (n, want) = interp();
    assert_eq!(n, 64);
    let asm = fn_asm(Cpu::Adsp2156x);
    assert_simd_stack_free(&asm, Cpu::Adsp2156x);
    check_mode_outputs((Cpu::Adsp2156x, false), n, &want);
    check_mode_outputs((Cpu::Adsp2156x, true), n, &want);
}
