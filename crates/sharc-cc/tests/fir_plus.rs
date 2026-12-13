// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! SHARC+ four-way unroll-and-jam (REQ-TC-561) and counted hardware outer loops for jammed
//! nests (REQ-TC-562): verifies bit-exact results across edge trip counts (0..9), signed
//! negative starts, and distance-1/2/3 alias overlaps, plus the two-instruction four-output
//! SHARC+ FIR kernel and outer hardware DO loop code shape.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

const SRC: &str = r#"
typedef struct fir { const float *h; float *hist; unsigned taps; unsigned n; } fir;
__attribute__((noinline)) void fir_run(fir *f, const float *x, float *y)
{
    float *b = f->hist + 2u;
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

/* Signed negative-start outer loop over separate globals (no runtime alias guard). */
float sh[16], sx[48], sy[48];
__attribute__((noinline)) void fir_signed(int lo, int hi)
{
    for (int t = lo; t < hi; t++) {
        const float *p = sx + 24 + t;
        float acc = 0.0f;
        for (int k = 0; k < 8; k++)
            acc += sh[k] * p[-k];
        sy[24 + t] = acc;
    }
}

float out[1024];
int nout;
static void put(float v) { out[nout++ & 1023] = v; }
unsigned seed = 17u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}
float hc[32], hist[96], xin[32], yv[32];

static void one(float *y, unsigned taps, unsigned n)
{
    fir f;
    f.h = hc; f.hist = hist; f.taps = taps; f.n = n;
    fir_run(&f, xin, y);
    for (int k = 0; k < 32; k++) put(yv[k]);
    for (int k = 0; k < 24; k++) put(hist[k]);
}

int main(void)
{
    for (int k = 0; k < 32; k++) hc[k] = rnd();
    for (int k = 0; k < 96; k++) hist[k] = rnd();
    for (int k = 0; k < 32; k++) xin[k] = rnd();
    for (int k = 0; k < 16; k++) sh[k] = rnd();
    for (int k = 0; k < 48; k++) sx[k] = rnd();
    /* Edge trip counts 0..9 and zero taps. */
    for (unsigned n = 0; n <= 9; n++)
        one(yv, 8, n);
    one(yv, 0, 8);
    one(yv, 1, 5);
    /* Overlapping cases: distance 1, 2, and 3 into history and coefficients. */
    one(hist + 8, 6, 8);
    one(hist + 7, 6, 8);
    one(hist + 6, 6, 8);
    one(hc + 1, 8, 8);
    one(hc + 3, 8, 8);
    /* Signed negative-start counted loop (0, 1, 3, 4, 7, 9 iterations). */
    fir_signed(3, 3);
    fir_signed(-5, -4);
    fir_signed(-5, -2);
    fir_signed(-5, -1);
    fir_signed(-5, 2);
    fir_signed(-5, 4);
    for (int k = 0; k < 48; k++) put(sy[k]);
    return 7;
}
"#;

fn interp_unoptimised() -> Vec<u32> {
    let tu = cfront::parse(SRC, "fp.c", &cfront::Options::default()).unwrap();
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

fn fn_body<'a>(asm: &'a str, name: &str) -> &'a str {
    let start = asm.find(&format!("{}:", name)).unwrap();
    let rest = &asm[start..];
    &rest[..rest.find(".size").unwrap_or(rest.len())]
}

fn check_cpu_opts(name: &str, o: &Opts, want: &[u32]) {
    let m = sharc_cc::c_to_sir(SRC, "fp.c", o).unwrap();
    assert_eq!(first_diff(&run_interp(&m), want), None, "{} sir", name);
    let (lm, funcs) = sharc_cc::target::with(o.cpu, || sharc_cc::compile_mir(&m)).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 50_000_000;
    s.call("_main", &[], &[]).unwrap();
    assert_eq!(
        first_diff(&s.read_global("_out", 1024).unwrap(), want),
        None,
        "{} mirsim",
        name
    );
}

// TRLC-LINKS: REQ-TC-561, REQ-TC-562
#[test]
fn fir_plus_four_way_and_counted_outer_keep_results() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let want = interp_unoptimised();
    let plus_o2 = Opts {
        cpu: Cpu::Adsp2156x,
        ..Default::default()
    };
    let plus_os = Opts {
        cpu: Cpu::Adsp2156x,
        opt_size: true,
        ..Default::default()
    };
    check_cpu_opts("2146x -O2", &Opts::default(), &want);
    check_cpu_opts("SHARC+ -O2", &plus_o2, &want);
    check_cpu_opts("SHARC+ -Os", &plus_os, &want);
    // Simulator end-to-end check on 2146x (-O2).
    let (code, _, sim, exe) =
        simrun::run_c_program_opts(&[("fp.c", SRC)], &Opts::default()).unwrap();
    assert_eq!(code, 7);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let got: Vec<u32> = (0..1024)
        .map(|k| sim.read_dm32(base + k).unwrap())
        .collect();
    assert_eq!(first_diff(&got, &want), None, "2146x simulator");
}

// TRLC-LINKS: REQ-TC-561, REQ-TC-562
#[test]
fn fir_plus_code_shape_has_four_way_simd_and_hw_outer_loops() {
    let plus = Opts {
        cpu: Cpu::Adsp2156x,
        ..Default::default()
    };
    let m = sharc_cc::c_to_sir(SRC, "fp.c", &plus).unwrap();
    let asm = sharc_cc::compile_opts(&m, &plus).unwrap();
    let fir = fn_body(&asm, "_fir_run");
    // SHARC+ 4-way jammed FIR: two independent SIMD accumulator pairs -> two FromS read-backs
    // and two DM+PM/DM MAC lines in the inner tap loop, plus outer hardware DO loops.
    assert!(fir.contains("BIT SET MODE1 0x600000"), "{}", fir);
    assert!(fir.contains("PM(I9, M14)"), "{}", fir);
    let mac_dm = fir
        .lines()
        .filter(|l| l.contains(" * ") && l.contains(" + ") && l.contains("DM("))
        .count();
    assert!(
        mac_dm >= 2,
        "expected 2 MAC+DM slots in 4-way loop:\n{}",
        fir
    );
    assert!(fir.matches(" DO ").count() >= 5, "{}", fir);
    let signed = fn_body(&asm, "_fir_signed");
    assert!(signed.contains("BIT SET MODE1 0x600000"), "{}", signed);
    assert!(signed.matches(" DO ").count() >= 2, "{}", signed);
    // 2146x counted outer hardware DO loop on fir_signed too.
    let m2146 = sharc_cc::c_to_sir(SRC, "fp.c", &Opts::default()).unwrap();
    let asm2146 = sharc_cc::compile(&m2146).unwrap();
    let signed2146 = fn_body(&asm2146, "_fir_signed");
    assert!(signed2146.matches(" DO ").count() >= 2, "{}", signed2146);
}
