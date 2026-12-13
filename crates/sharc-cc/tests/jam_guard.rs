// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Unroll-and-jam with a run-time alias test (`sir::jam`, `jamdep`): a FIR whose output,
//! history and coefficient pointers come from a struct (the firmware's `amp_fir` shape)
//! pairs two outputs per pass only after a test that the output word of iteration `o` is
//! outside every word iteration `o + 1` reads early; otherwise that pass runs one output as
//! the original code. Checked bit for bit, interpreter (unoptimised) against the optimised
//! module, mirsim and the `sharc` simulator, with the output beside, inside the history and
//! inside the coefficients; the test switch `jam_no_alias_test` (test left out) must change
//! the results of the overlapping cases. Also a jam with stores in the inner loop (two rows
//! of interleaved pairs, `o[2 * i + k]`), proved apart statically.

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

/* One-poles of interleaved channels, two per pass: stores in the inner loop. */
float st2[8], ga[8], px[64], po[64];
__attribute__((noinline)) void poles(int nk, int n)
{
    for (int k = 0; k < nk; k++) {
        float s = st2[k];
        for (int i = 0; i < n; i++) {
            s = ga[k] * px[2 * i + k] + 0.5f * s;
            po[2 * i + k] = s;
        }
        st2[k] = s;
    }
}

float out[1024];
int nout;
static void put(float v) { out[nout++ & 1023] = v; }
unsigned seed = 5u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}
float hc[24], hist[64], xin[32], yv[32];

static void one(float *y, unsigned taps, unsigned n)
{
    fir f;
    f.h = hc; f.hist = hist; f.taps = taps; f.n = n;
    fir_run(&f, xin, y);
    for (int k = 0; k < 64; k++) put(hist[k]);
    for (int k = 0; k < 24; k++) put(hc[k]);
    for (int k = 0; k < 32; k++) put(yv[k]);
}

int main(void)
{
    for (int k = 0; k < 24; k++) hc[k] = rnd();
    for (int k = 0; k < 64; k++) { hist[k] = rnd(); px[k] = rnd(); }
    for (int k = 0; k < 32; k++) xin[k] = rnd();
    one(yv, 8, 9);
    one(yv, 5, 0);
    one(yv, 1, 1);
    one(yv, 4, 6);
    /* Output inside the history the next outputs read. */
    one(hist + 10, 6, 7);
    one(hist + 3, 4, 8);
    /* Output inside the coefficients. */
    one(hc + 2, 6, 5);
    one(yv, 0, 4);
    for (int k = 0; k < 8; k++) ga[k] = rnd();
    for (int n = 0; n < 6; n++) {
        poles(2, n + 1);
        poles(1, n);
        for (int k = 0; k < 24; k++) put(po[k]);
        for (int k = 0; k < 3; k++) put(st2[k]);
    }
    return 7;
}
"#;

fn interp_unoptimised() -> Vec<u32> {
    let tu = cfront::parse(SRC, "jg.c", &cfront::Options::default()).unwrap();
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

fn optimised(inject: bool) -> sir::Module {
    sir::opt::inject::set("jam_no_alias_test", inject);
    let m = sharc_cc::c_to_sir(SRC, "jg.c", &Opts::default()).unwrap();
    sir::opt::inject::set("jam_no_alias_test", false);
    m
}

fn first_diff(got: &[u32], want: &[u32]) -> Option<usize> {
    (0..want.len()).find(|i| got[*i] != want[*i])
}

// TRLC-LINKS: REQ-TC-240, REQ-TC-241
#[test]
fn jam_alias_test_keeps_results() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let want = interp_unoptimised();
    let m = optimised(false);
    assert_eq!(first_diff(&run_interp(&m), &want), None, "optimised sir");
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 50_000_000;
    s.call("_main", &[], &[]).unwrap();
    assert_eq!(
        first_diff(&s.read_global("_out", 1024).unwrap(), &want),
        None,
        "mirsim"
    );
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
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("jg.c", SRC)], &o).unwrap();
        assert_eq!(code, 7, "{}", name);
        let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..1024).map(|k| s.read_dm32(base + k).unwrap()).collect();
        assert_eq!(first_diff(&got, &want), None, "{}", name);
    }
}

// TRLC-LINKS: REQ-TC-240
#[test]
fn jam_without_alias_test_is_wrong() {
    let want = interp_unoptimised();
    let bad = run_interp(&optimised(true));
    assert!(
        first_diff(&bad, &want).is_some(),
        "the overlapping cases do not exercise the test"
    );
}

// TRLC-LINKS: REQ-TC-240, REQ-TC-241
#[test]
fn jammed_kernels_run_in_simd() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let asm = sharc_cc::compile(&optimised(false)).unwrap();
    for name in ["_fir_run:", "_poles:"] {
        let start = asm.find(name).unwrap();
        let rest = &asm[start..];
        let body = &rest[..rest.find(".size").unwrap_or(rest.len())];
        assert!(
            body.contains("BIT SET MODE1"),
            "{} not paired:\n{}",
            name,
            body
        );
    }
}
