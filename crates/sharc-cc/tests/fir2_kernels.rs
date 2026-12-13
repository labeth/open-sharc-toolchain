// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The rest of the FIR family (research asm-vs-c: amp_os_down, eng_ramp, rv_damp_ring): a
//! ring's fallback loop stays unpipelined (REQ-TC-426), an in-place loop needs no alias test
//! when both of its pointers are copies of one value (REQ-TC-427), and a deinterleave steps
//! its input pointer by post-modify in every access instead of a MODIFY (REQ-TC-428); the
//! paired oversampler chooses between its paired and original loops once (REQ-TC-495) and
//! records that choice for timing analysis (REQ-TC-496).
//! Checked bit for bit (interpreter of the unoptimised module against the optimised module,
//! mirsim and the simulator at -O2) and by the code's shape.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
__attribute__((noinline)) void ramp(float *p, unsigned n, float g, float dg)
{
    for (unsigned k = 0; k < n; k++) { p[k] = p[k] * g; g += dg; }
}

/* Two pointers that may overlap: the alias test stays. */
__attribute__((noinline)) void scale(float *d, const float *s, unsigned n, float g)
{
    for (unsigned k = 0; k < n; k++) d[k] = s[k] * g + 1.0f;
}

/* amp_os_down's shape: one input pointer read at offsets 0 and 1, outputs through struct
 * pointers, then the FIR and the history shift. */
typedef struct os { float *cd, *he, *ho; unsigned n; float half; } os;
__attribute__((noinline)) void down(os *o, const float *x, float *y)
{
    float *e = o->he + 2, *od = o->ho + 2;
    unsigned i, m, n = o->n;
    for (i = 0; i < n; i++) {
        e[8 + i] = x[2u * i];
        od[8 + i] = x[2u * i + 1u];
    }
    for (i = 0; i < n; i++) {
        const float *p = od + 8 + i - 1u;
        float acc = 0.0f;
        for (m = 0; m < 8; m++)
            acc += o->cd[m] * p[-(int)m];
        y[i] = acc + o->half * e[8 + i - 4];
    }
    for (m = 0; m < 8; m++) { e[m] = e[m + n]; od[m] = od[m + n]; }
}

__attribute__((noinline)) void damp(const float *buf, unsigned len, unsigned p, float *v, unsigned n,
                                    float *dp)
{
    float a = dp[0], b = dp[1], g = dp[2], lp = dp[3];
    for (unsigned i = 0; i < n; i++) {
        lp = a * buf[p] + b * lp;
        v[i] = lp * g;
        p = p + 1u < len ? p + 1u : 0u;
    }
    dp[3] = lp;
}

float out[2048];
int nout;
static void put(float v) { out[nout++ & 2047] = v; }
unsigned seed = 5u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}
float xs[96], ev[48], ov[48], ring[37], dp[4], he[64], ho[64], cd[8];

int main(void)
{
    for (int k = 0; k < 96; k++) xs[k] = rnd();
    for (int k = 0; k < 37; k++) ring[k] = rnd();
    for (unsigned n = 0; n < 6; n++) {
        ramp(xs, 5 * n, 1.0f - 0.01f * n, -0.0003f);
        scale(xs + 1, xs, 4 * n, 0.5f);
        scale(xs, xs + 2, 3 * n, -0.25f);
        for (int k = 0; k < 40; k++) put(xs[k]);
        os o;
        o.cd = cd; o.he = he; o.ho = ho; o.n = 5 * n; o.half = 0.5f;
        for (int k = 0; k < 8; k++) cd[k] = xs[k + 50];
        down(&o, xs, ev);
        o.he = xs + 40;
        down(&o, xs, ov);
        for (int k = 0; k < 40; k++) { put(ev[k]); put(ov[k]); put(he[k]); put(ho[k]); }
        dp[0] = 0.6f; dp[1] = 0.4f; dp[2] = 0.93f; dp[3] = 0.25f;
        damp(ring, 37u, 30u + n, ev, 9 * n, dp);
        damp(ring, 37u, 40u + n, ov, 5, dp);
        for (int k = 0; k < 40; k++) { put(ev[k]); put(ov[k]); }
        put(dp[3]);
    }
    return 7;
}
"#;

fn interp_unoptimised() -> Vec<u32> {
    let tu = cfront::parse(SRC, "fk2.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    run_interp(&m)
}

fn run_interp(m: &sir::Module) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", 2048).unwrap()
}

fn first_diff(got: &[u32], want: &[u32]) -> Option<usize> {
    (0..want.len()).find(|i| got[*i] != want[*i])
}

/// The assembly of function `name` in `asm`.
fn body<'a>(asm: &'a str, name: &str) -> &'a str {
    let start = asm.find(&format!("{}:", name)).unwrap();
    let rest = &asm[start..];
    &rest[..rest.find(".size").unwrap_or(rest.len())]
}

/// The first hardware loop body of `f`: from its DO to its end instruction.
fn first_loop(f: &str) -> &str {
    let start = f.find(" DO ").unwrap();
    let rest = &f[start..];
    let end = rest[1..].find(".L").unwrap() + 1;
    // The end label marks the last instruction: up to its semicolon.
    let last = rest[end..].find(';').map_or(rest.len(), |k| end + k + 1);
    &rest[..last]
}

// TRLC-LINKS: REQ-TC-426, REQ-TC-427, REQ-TC-428, REQ-TC-429, REQ-TC-495
#[test]
fn fir2_family_keeps_results() {
    let want = interp_unoptimised();
    let m = sharc_cc::c_to_sir(SRC, "fk2.c", &Opts::default()).unwrap();
    assert_eq!(first_diff(&run_interp(&m), &want), None, "optimised sir");
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 50_000_000;
    s.call("_main", &[], &[]).unwrap();
    let got = s.read_global("_out", 2048).unwrap();
    assert_eq!(first_diff(&got, &want), None, "mirsim");
    let (code, _, s, exe) =
        simrun::run_c_program_opts(&[("fk2.c", SRC)], &Opts::default()).unwrap();
    assert_eq!(code, 7);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let got: Vec<u32> = (0..2048).map(|k| s.read_dm32(base + k).unwrap()).collect();
    assert_eq!(first_diff(&got, &want), None, "simulator");
}

// TRLC-LINKS: REQ-TC-426, REQ-TC-427, REQ-TC-428, REQ-TC-495, REQ-TC-496
#[test]
fn fir2_family_code_shape() {
    let m = sharc_cc::c_to_sir(SRC, "fk2.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    // In place: no window test (ABS of the pointer difference) before the pipelined loop.
    let ramp = body(&asm, "_ramp");
    assert!(!ramp.contains("ABS"), "{}", ramp);
    let scale = body(&asm, "_scale");
    assert!(scale.contains("ABS"), "{}", scale);
    // The deinterleave reads both words by post-modify: no MODIFY in its loop.
    let down = body(&asm, "_down");
    assert!(!first_loop(down).contains("MODIFY"), "{}", down);
    // The jam's alias test is chosen once at the entry, recorded as a disjoint guard whose
    // fallback (the original loop, entered by falling through) keeps its label.
    let guard = |l: &str| l.contains(".word .L_down_") && l.trim_end().ends_with(", 2;");
    assert!(asm.lines().any(guard), "{}", asm);
    // The ring version's loop is pipelined, the fallback is not: one pipelining guard.
    let damp = body(&asm, "_damp");
    assert!(damp.contains("L4 = "), "{}", damp);
    assert_eq!(damp.matches(" DO ").count(), 3, "{}", damp);
}
