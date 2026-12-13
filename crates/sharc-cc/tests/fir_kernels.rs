// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The FIR family of the firmware's kernels (research asm-vs-c: amp_fir, amp_os_up/down,
//! eng_ramp) at hand-assembly speed: the paired FIR takes its broadcast coefficients from
//! the PM bus (REQ-TC-420) after one alias test at the loop entry (REQ-TC-421), the history
//! shift `k + 1 < taps` is a hardware loop (REQ-TC-208), compare-and-wrap loops pipeline
//! (REQ-TC-423), a ramp keeps its multiplier
//! and ALU operations apart (REQ-TC-424) and outer loops around inner ones are hardware
//! loops (REQ-TC-425). Checked bit for bit (interpreter of the unoptimised module against
//! the optimised module, mirsim and the simulator at -O2 and -Os) and by the code's shape.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
typedef struct fir { const float *h; float *hist; unsigned taps; unsigned n; } fir;
__attribute__((noinline)) void fir_run(fir *f, const float *x, float *y)
{
    float *b = f->hist;
    unsigned t, k, taps = f->taps, n = f->n;
    for (t = 0; t < n; t++)
        b[taps - 1u + t] = x[t];
    for (t = 0; t < n; t++) {
        const float *p = b + taps - 1u + t;
        float acc = 0.0f;
        for (k = 0; k < taps; k++)
            acc += f->h[k] * p[-(int)k];
        y[t] = acc;
    }
    for (k = 0; k + 1u < taps; k++)
        b[k] = b[k + n];
}

/* amp_os_up's shape: a store before the inner loop, outputs at stride 2. */
__attribute__((noinline)) void up(const float *c, const float *x, float *y, unsigned n)
{
    for (unsigned i = 0; i < n; i++) {
        float acc = 0.0f;
        y[2 * i] = x[i + 4];
        for (unsigned m = 0; m < 8; m++)
            acc += c[m] * x[i + 8 - m];
        y[2 * i + 1] = acc;
    }
}

__attribute__((noinline)) void ramp(float *p, unsigned n, float g, float dg)
{
    for (unsigned k = 0; k < n; k++) { p[k] = p[k] * g; g += dg; }
}

__attribute__((noinline)) float dot(const float *a, const float *b, unsigned n)
{
    float s = 0.0f;
    for (unsigned k = 0; k < n; k++)
        s += a[k] * b[k];
    return s;
}

/* rv_read_mod's wraps: compares and conditional subtractions in the loop. */
__attribute__((noinline)) void wrap(const float *buf, unsigned len, unsigned base, float *dst, unsigned n)
{
    for (unsigned i = 0; i < n; i++) {
        unsigned p = base + i * 3u;
        if (p >= len) p -= len;
        if (p >= len) p -= len;
        unsigned q = p == 0 ? len - 1u : p - 1u;
        dst[i] = buf[p] - buf[q];
    }
}

float out[1024];
int nout;
static void put(float v) { out[nout++ & 1023] = v; }
unsigned seed = 11u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}
float hc[24], hist[64], xin[48], yv[64];

static void one(float *y, unsigned taps, unsigned n)
{
    fir f;
    f.h = hc; f.hist = hist; f.taps = taps; f.n = n;
    fir_run(&f, xin, y);
    for (int k = 0; k < 64; k++) put(hist[k]);
    for (int k = 0; k < 32; k++) put(yv[k]);
}

int main(void)
{
    for (int k = 0; k < 24; k++) hc[k] = rnd();
    for (int k = 0; k < 64; k++) hist[k] = rnd();
    for (int k = 0; k < 48; k++) xin[k] = rnd();
    one(yv, 8, 9);
    one(yv, 1, 1);
    one(yv, 5, 0);
    one(hist + 10, 6, 7);
    one(hc + 2, 6, 5);
    for (unsigned n = 0; n < 5; n++) {
        up(hc, xin, yv, 3 * n);
        for (int k = 0; k < 32; k++) put(yv[k]);
        ramp(yv, 7 * n, 1.0f - 0.01f * n, -0.0003f);
        for (int k = 0; k < 40; k++) put(yv[k]);
        put(dot(xin, hc, 4 * n + 1));
        wrap(xin, 41u, 37u + n, yv, 9 * n);
        for (int k = 0; k < 48; k++) put(yv[k]);
    }
    return 7;
}
"#;

fn interp_unoptimised() -> Vec<u32> {
    let tu = cfront::parse(SRC, "fk.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    run_interp(&m)
}

fn run_interp(m: &sir::Module) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", 1024).unwrap()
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

// TRLC-LINKS: REQ-TC-420, REQ-TC-421, REQ-TC-423, REQ-TC-424, REQ-TC-425
#[test]
fn fir_family_keeps_results() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let want = interp_unoptimised();
    let m = sharc_cc::c_to_sir(SRC, "fk.c", &Opts::default()).unwrap();
    assert_eq!(first_diff(&run_interp(&m), &want), None, "optimised sir");
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 50_000_000;
    s.call("_main", &[], &[]).unwrap();
    let got = s.read_global("_out", 1024).unwrap();
    assert_eq!(first_diff(&got, &want), None, "mirsim");
    let os = Opts {
        opt_size: true,
        ..Default::default()
    };
    for (name, o) in [("-O2", Opts::default()), ("-Os", os)] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("fk.c", SRC)], &o).unwrap();
        assert_eq!(code, 7, "{}", name);
        let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..1024).map(|k| s.read_dm32(base + k).unwrap()).collect();
        assert_eq!(first_diff(&got, &want), None, "{}", name);
    }
}

// TRLC-LINKS: REQ-TC-420, REQ-TC-421, REQ-TC-208, REQ-TC-425
#[test]
fn fir_family_code_shape() {
    let m = sharc_cc::c_to_sir(SRC, "fk.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let fir = body(&asm, "_fir_run");
    // Broadcast coefficients through I9 from PM (BDCST9 with PEYEN: MODE1 0x600000).
    assert!(fir.contains("BIT SET MODE1 0x600000"), "{}", fir);
    assert!(fir.contains("PM(I9, M14)"), "{}", fir);
    // The tap loop: one instruction (both loads, multiply and add).
    assert!(
        fir.lines().any(|l| l.contains(" * ")
            && l.contains(" + ")
            && l.contains("DM(")
            && l.contains("PM(")),
        "{}",
        fir
    );
    // Every loop of the FIR is a hardware loop, the history shift included.
    assert!(fir.matches(" DO ").count() >= 4, "{}", fir);
    let up = body(&asm, "_up");
    assert!(up.matches(" DO ").count() >= 2, "{}", up);
}
