// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! End-to-end verification of SIMD-region preservation in register allocation
//! (`REQ-TC-670`, `REQ-TC-671`): a straight-line stereo SIMD region under heavy live-through
//! SISD scalar pressure (18 live-through values) and high-pressure live-out SISD tails keeps
//! its `SimdOn..SimdOff` region free of stack accesses, passes `racheck`, and runs bit-exact
//! on both `adsp-2146x` and `adsp-2156x`.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

const SRC: &str = r#"
float out[512];
int nout;
static void put(float v) { out[nout++] = v; }

unsigned seed = 13u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

/* 18 live-through SISD scalars across an interleaved 2-lane SVF region, plus a
 * high-pressure SISD consumer after the region that forces live-out SIMD outputs to spill. */
void bank_pressured(float *s, const float *k, const float *x, float *y, int n)
{
    for (int i = 0; i < n; i++) {
        float t0 = k[0] + x[i] * 0.01f;
        float t1 = k[1] + t0 * 0.5f;
        float t2 = k[2] - t1 * 0.25f;
        float t3 = k[3] + t2 * 0.125f;
        float t4 = k[4] - t3 * 0.5f;
        float t5 = k[5] + t4 * 0.25f;
        float t6 = k[6] - t5 * 0.125f;
        float t7 = k[7] + t6 * 0.5f;
        float t8 = k[8] - t7 * 0.25f;
        float t9 = k[9] + t8 * 0.125f;
        float t10 = k[10] - t9 * 0.5f;
        float t11 = k[11] + t10 * 0.25f;
        float t12 = k[12] - t11 * 0.125f;
        float t13 = k[13] + t12 * 0.5f;
        float t14 = k[14] - t13 * 0.25f;
        float t15 = k[15] + t14 * 0.125f;
        float t16 = k[16] - t15 * 0.5f;
        float t17 = k[17] + t16 * 0.25f;

        float xi = x[i] * 0.5f;
        float c1 = s[0], c2 = s[2];
        float v3 = xi - c2;
        float v1 = s[6] * c1 + s[8] * v3;
        float v2 = c2 + s[8] * c1 + s[10] * v3;
        float d1 = s[1], d2 = s[3];
        float w3 = xi - d2;
        float w1 = s[7] * d1 + s[9] * w3;
        float w2 = d2 + s[9] * d1 + s[11] * w3;
        s[0] = 2.0f * v1 - c1;
        s[2] = 2.0f * v2 - c2;
        float e0 = s[4] * 0.999f + v2 * v2;
        s[1] = 2.0f * w1 - d1;
        s[3] = 2.0f * w2 - d2;
        float e1 = s[5] * 0.999f + w2 * w2;
        s[4] = e0;
        s[5] = e1;

        float sum = t0 + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8
            + t9 + t10 + t11 + t12 + t13 + t14 + t15 + t16 + t17;
        float mix = (e0 > e1 ? v2 - w2 * 0.25f : w2 + v2 * 0.25f);
        y[i] = mix + sum * 0.0625f + (t0 - t17) * 0.125f + (t4 + t11) * 0.03125f;
    }
}

float st[12], kv[18], xin[32], buf[32];

int main(void)
{
    for (int i = 0; i < 32; i++) xin[i] = rnd();
    for (int i = 0; i < 18; i++) kv[i] = rnd() * 0.25f;
    for (int k = 0; k < 2; k++) {
        float g = 0.06f * (float)(k + 1);
        st[6 + k] = 1.0f / (1.0f + g * (g + 1.4f));
        st[8 + k] = g * st[6 + k];
        st[10 + k] = g * st[8 + k];
    }
    bank_pressured(st, kv, xin, buf, 24);
    for (int i = 0; i < 24; i++) put(buf[i]);
    for (int k = 0; k < 6; k++) put(st[k]);
    return nout;
}
"#;

// TRLC-LINKS: REQ-TC-670, REQ-TC-671
fn interp() -> (u32, Vec<u32>) {
    let tu = cfront::parse(SRC, "simd_regalloc.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    let n = it.read_global("_nout", 1).unwrap()[0];
    (n, it.read_global("_out", 512).unwrap())
}

// TRLC-LINKS: REQ-TC-670, REQ-TC-671
fn sim_out(o: &Opts, n: u32) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("simd_regalloc.c", SRC)], o).unwrap();
    assert_eq!(code, n);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..n).map(|i| s.read_dm32(base + i).unwrap()).collect()
}

// TRLC-LINKS: REQ-TC-670, REQ-TC-671
fn fn_asm(cpu: Cpu) -> String {
    let o = Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(SRC, "simd_regalloc.c", &o).unwrap();
    let start = asm.find("_bank_pressured:").unwrap();
    asm[start..].split(".size").next().unwrap().to_string()
}

// TRLC-LINKS: REQ-TC-670, REQ-TC-671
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
        "{cpu:?}: expected SIMD region preserved under 18 live-through scalars:\n{asm}"
    );
}

// TRLC-LINKS: REQ-TC-670, REQ-TC-671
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

// TRLC-LINKS: REQ-TC-670, REQ-TC-671
#[test]
fn simd_region_preserved_under_heavy_live_through_pressure() {
    std::env::set_var("SHARC_CC_CHECK_RA", "1");
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let (n, want) = interp();
    assert_eq!(n, 30);
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let asm = fn_asm(cpu);
        assert_simd_stack_free(&asm, cpu);
        check_mode_outputs((cpu, false), n, &want);
        check_mode_outputs((cpu, true), n, &want);
    }
}
