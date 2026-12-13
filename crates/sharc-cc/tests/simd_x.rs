// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! SIMD loops at their resource bound and paired bodies that need more registers than the
//! register file has (research note compiler-ideas/simd X1, X2, X6):
//!
//! - lane-paired recurrences scheduled at II 3 (the carried copy coalesced, the M4 stride of
//!   the SIMD region known to the dependence test, two-word accesses in the alias checks);
//! - an in-place loop whose pointer step closed a recurrence through the whole body
//!   (post-modify split into an offset access and a MODIFY);
//! - two cascaded SVF bands per pass whose 13 invariants are re-loaded from a pool;
//! - overlapping pointers one word apart, where a SIMD access's second word meets another
//!   access (the alias checks must fall back).
//!
//! Every kernel is checked bit for bit: interpreter against mirsim and the `sharc`
//! simulator at `-O2` and `-Os` (`-ffast-math`: within 1e-5), trip counts 0 to 5, 16 and
//! 33. The pairing validator runs in strict mode.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
float out[2048];
int nout;
static void put(float v) { out[nout++] = v; }
unsigned seed = 99u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

/* Stereo one-pole and gain ramp, interleaved: paired, II 3. */
float st[2], gn[2];
void stage(const float *x, float *y, int n, float a, float b, float dg)
{
    float sl = st[0], sr = st[1], gl = gn[0], gr = gn[1];
    for (int i = 0; i < n; i++) {
        sl = a * x[2 * i] + b * sl;
        sr = a * x[2 * i + 1] + b * sr;
        gl += dg; gr += dg;
        y[2 * i] = gl * sl;
        y[2 * i + 1] = gr * sr;
    }
    st[0] = sl; st[1] = sr; gn[0] = gl; gn[1] = gr;
}

/* In place: the pointer's post-modify feeds the next load. */
float lp[2];
void op_st(float *x, int n, float a, float b, float g)
{
    float l = lp[0], r = lp[1];
    for (int i = 0; i < n; i++) {
        l = a * x[2 * i] + b * l;
        r = a * x[2 * i + 1] + b * r;
        x[2 * i] = l * g; x[2 * i + 1] = r * g;
    }
    lp[0] = l; lp[1] = r;
}

/* Two bands of two cascaded SVFs: more lane-pair invariants than registers. */
typedef struct { float a1, a2, a3, ic1, ic2; } svf_t;
svf_t f1[2], f2[2];
void band2(svf_t *s, svf_t *t, const float *in, float *o, int n)
{
    float a1 = s[0].a1, a2 = s[0].a2, a3 = s[0].a3, c1 = s[0].ic1, c2 = s[0].ic2;
    float b1 = t[0].a1, b2 = t[0].a2, b3 = t[0].a3, d1 = t[0].ic1, d2 = t[0].ic2;
    float A1 = s[1].a1, A2 = s[1].a2, A3 = s[1].a3, C1 = s[1].ic1, C2 = s[1].ic2;
    float B1 = t[1].a1, B2 = t[1].a2, B3 = t[1].a3, D1 = t[1].ic1, D2 = t[1].ic2;
    for (int i = 0; i < n; i++) {
        float xi = in[i];
        float v3 = xi - c2, v1 = a1 * c1 + a2 * v3, v2 = c2 + a2 * c1 + a3 * v3;
        float V3 = xi - C2, V1 = A1 * C1 + A2 * V3, V2 = C2 + A2 * C1 + A3 * V3;
        c1 = 2.0f * v1 - c1; c2 = 2.0f * v2 - c2;
        C1 = 2.0f * V1 - C1; C2 = 2.0f * V2 - C2;
        float w3 = v2 - d2, w1 = b1 * d1 + b2 * w3, w2 = d2 + b2 * d1 + b3 * w3;
        float W3 = V2 - D2, W1 = B1 * D1 + B2 * W3, W2 = D2 + B2 * D1 + B3 * W3;
        d1 = 2.0f * w1 - d1; d2 = 2.0f * w2 - d2;
        D1 = 2.0f * W1 - D1; D2 = 2.0f * W2 - D2;
        o[2 * i] = w2; o[2 * i + 1] = W2;
    }
    s[0].ic1 = c1; s[0].ic2 = c2; t[0].ic1 = d1; t[0].ic2 = d2;
    s[1].ic1 = C1; s[1].ic2 = C2; t[1].ic1 = D1; t[1].ic2 = D2;
}

float xin[80], buf[200];

int main(void)
{
    int ns[8] = {0, 1, 2, 3, 4, 5, 16, 33};
    for (int i = 0; i < 80; i++) xin[i] = rnd();
    for (int k = 0; k < 2; k++) {
        float g = 0.01f * (float)(k + 1);
        f1[k].a1 = 1.0f / (1.0f + g * (g + 1.5f)); f1[k].a2 = g * f1[k].a1; f1[k].a3 = g * f1[k].a2;
        f2[k].a1 = 1.0f / (1.0f + g * (g + 0.7f)); f2[k].a2 = g * f2[k].a1; f2[k].a3 = g * f2[k].a2;
    }
    st[0] = 0.1f; st[1] = -0.2f; gn[0] = 0.5f; gn[1] = 0.25f;
    for (int c = 0; c < 8; c++) {
        int n = ns[c];
        /* separate buffers */
        for (int i = 0; i < 200; i++) buf[i] = 0.0f;
        stage(xin, buf, n, 0.3f, 0.7f, 1e-3f);
        for (int i = 0; i < 2 * n + 1; i++) put(buf[i]);
        /* output one word above the input (overlap: the second SIMD word meets) */
        for (int i = 0; i < 80; i++) buf[i] = xin[i];
        stage(buf, buf + 1, n < 33 ? n : 30, 0.3f, 0.7f, 1e-3f);
        for (int i = 0; i < 70; i++) put(buf[i]);
        /* output two words below the input */
        for (int i = 0; i < 80; i++) buf[i + 2] = xin[i];
        stage(buf + 2, buf, n < 33 ? n : 30, 0.5f, 0.25f, -1e-3f);
        for (int i = 0; i < 70; i++) put(buf[i]);
        /* in place */
        for (int i = 0; i < 80; i++) buf[i] = xin[i];
        op_st(buf, n < 33 ? n : 30, 0.3f, 0.7f, 0.99f);
        for (int i = 0; i < 70; i++) put(buf[i]);
        /* filter bank pair */
        for (int i = 0; i < 200; i++) buf[i] = 0.0f;
        band2(f1, f2, xin, buf, n);
        for (int i = 0; i < 2 * n + 1; i++) put(buf[i]);
    }
    put(st[0]); put(st[1]); put(gn[0]); put(gn[1]); put(lp[0]); put(lp[1]);
    put(f1[0].ic1); put(f2[1].ic2);
    return nout;
}
"#;

fn interp() -> (u32, Vec<u32>) {
    let tu = cfront::parse(SRC, "simdx.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    let n = it.read_global("_nout", 1).unwrap()[0];
    (n, it.read_global("_out", 2048).unwrap())
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070, REQ-TC-147, REQ-TC-054, REQ-TC-146
#[test]
fn simd_extensions_bit_exact() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let (n, want) = interp();
    assert!(n > 1000 && n < 2048, "{n}");
    assert_eq!(mirsim_out(), want, "mirsim");
    let fast = Opts {
        fast_math: true,
        ..Default::default()
    };
    let small = Opts {
        opt_size: true,
        ..Default::default()
    };
    for (name, o) in [
        ("-O2", Opts::default()),
        ("-Os", small),
        ("-ffast-math", fast),
    ] {
        let got = sim_out(&o, n);
        for (i, (g, w)) in got.iter().zip(&want).enumerate() {
            assert!(
                same(name, *g, *w),
                "{name}: out[{i}] {g:#x}, interpreter {w:#x}"
            );
        }
    }
}

/// `out[]` of the compiled machine IR run in mirsim.
fn mirsim_out() -> Vec<u32> {
    let m = sharc_cc::c_to_sir(SRC, "simdx.c", &Opts::default()).unwrap();
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 50_000_000;
    s.call("_main", &[], &[]).unwrap();
    s.read_global("_out", 2048).unwrap()
}

/// The first `n` words of `out[]` of the program built with `o`, run in the simulator.
fn sim_out(o: &Opts, n: u32) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("simdx.c", SRC)], o).unwrap();
    assert_eq!(code, n);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..n).map(|i| s.read_dm32(base + i).unwrap()).collect()
}

/// Equal words; with `-ffast-math` (reassociated sums) within 1e-5.
fn same(set: &str, got: u32, want: u32) -> bool {
    let (g, w) = (f32::from_bits(got), f32::from_bits(want));
    got == want || (set == "-ffast-math" && (g - w).abs() <= 1e-5 * (1.0 + w.abs()))
}

/// The kernel loops of a function: (instructions of each DO body), from the assembly.
fn do_bodies(asm: &str, f: &str) -> Vec<usize> {
    let start = asm.find(&format!("{}:", f)).unwrap();
    let rest = &asm[start..];
    let body = &rest[..rest.find(".size").unwrap_or(rest.len())];
    let lines: Vec<&str> = body.lines().map(str::trim).collect();
    let mut out = Vec::new();
    for (k, l) in lines.iter().enumerate() {
        let Some(p) = l.find("DO ") else { continue };
        let label = l[p + 3..].split_whitespace().next().unwrap();
        let end = lines[k..]
            .iter()
            .position(|x| x.starts_with(&format!("{}:", label)))
            .unwrap();
        // Instructions between the DO and the label, plus the one after the label.
        out.push(
            lines[k + 1..k + end]
                .iter()
                .filter(|x| !x.ends_with(':'))
                .count()
                + 1,
        );
    }
    out
}

/// The paired recurrences run at their multiplier bound (three multiplications, II 3), the
/// in-place one too (II 2: two), and the SVF band pair is paired (SIMD region) at all.
// TRLC-LINKS: REQ-TC-052, REQ-TC-420, REQ-TC-054
#[test]
fn paired_loops_reach_their_bound() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let m = sharc_cc::c_to_sir(SRC, "simdx.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let stage = do_bodies(&asm, "_stage");
    assert!(stage.contains(&3), "stage kernels {:?}", stage);
    let op = do_bodies(&asm, "_op_st");
    assert!(op.iter().any(|x| *x <= 3), "op_st kernels {:?}", op);
    // PEYEN | BDCST1 or PEYEN | BDCST9: the input is a broadcast load, on the PM bus (I9)
    // when the lanes load only through the DM bus (REQ-TC-420).
    let start = asm.find("_band2:").unwrap();
    let band2 = asm[start..].split(".size").next().unwrap();
    assert!(
        ["BIT SET MODE1 0xA00000", "BIT SET MODE1 0x600000"]
            .iter()
            .any(|m| band2.contains(m)),
        "band2 not paired"
    );
}

/// The validator rejects a pool written with the lanes swapped.
// TRLC-LINKS: REQ-TC-053, REQ-TC-147
#[test]
fn validator_rejects_swapped_pool() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let r = std::thread::spawn(|| {
        sharc_cc::hooks::inject::set("slp_pool_swapped", true);
        let m = sharc_cc::c_to_sir(SRC, "simdx.c", &Opts::default()).unwrap();
        sharc_cc::compile(&m).map(|_| ())
    })
    .join();
    let msg = match r {
        Err(e) => e
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_else(|| "panic".into()),
        Ok(_) => panic!("swapped pool not rejected"),
    };
    assert!(msg.contains("not validated"), "{}", msg);
}

/// A pair of lanes whose loads go through computed addresses (a table lookup per lane) is
/// a gather: never paired, and the diagnostics say why.
// TRLC-LINKS: REQ-TC-148, REQ-TC-149
#[test]
fn gathers_stay_scalar_with_a_reason() {
    let src = r#"
void lookup2(const int *idx, const float *t, float *y, int n)
{
    for (int i = 0; i < n; i++) {
        y[2 * i] = t[idx[2 * i]];
        y[2 * i + 1] = t[idx[2 * i + 1]];
    }
}
"#;
    sharc_cc::slp::take_refusals();
    let m = sharc_cc::c_to_sir(src, "g.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    assert!(!asm.contains("BIT SET MODE1 0x"), "gather paired:\n{asm}");
    let why = sharc_cc::slp::take_refusals();
    assert!(
        why.iter()
            .any(|w| w.contains("_lookup2") && w.contains("gather")),
        "{why:?}"
    );
}
