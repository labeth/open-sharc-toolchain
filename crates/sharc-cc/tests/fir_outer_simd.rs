// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Outer hardware-loop SIMD hoisting, SHARC+ rotated 4-way MAC pipelining (REQ-TC-600),
//! software-pipelined DM+PM dual-move SIMD pair copy (REQ-TC-601), and compact hoisted jam
//! alias guards (REQ-TC-602): verifies bit-exact execution across edge tap counts (0..64),
//! edge block lengths (0..32), overlapping FIR and copy buffers, and generated assembly shape.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

const SRC: &str = r#"
typedef struct fir { const float *h; float *hist; unsigned taps; unsigned n; } fir;

__attribute__((noinline)) void fir_f_run(fir *f, const float *x, float *y)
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

__attribute__((noinline)) void copy_f(float *dst, const float *src, unsigned n)
{
    for (unsigned i = 0; i < n; i++)
        dst[i] = src[i];
}

float out[2048];
int nout;
static void put(float v) { out[nout++ & 2047] = v; }
unsigned seed = 31u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

float hc[64], hist[160], xin[32], yv[32], cbuf[48];

static void one_fir(float *y, unsigned taps, unsigned n)
{
    fir f;
    f.h = hc; f.hist = hist; f.taps = taps; f.n = n;
    fir_f_run(&f, xin, y);
    for (unsigned k = 0; k < n && k < 16u; k++) put(y[k]);
    for (unsigned k = 0; k < 8u; k++) put(hist[k + 2u]);
}

static void one_copy(int off, unsigned n)
{
    for (int k = 0; k < 48; k++) cbuf[k] = rnd();
    copy_f(cbuf + 8 + off, cbuf + 8, n);
    for (int k = 4; k < 32; k++) put(cbuf[k]);
}

int main(void)
{
    for (int k = 0; k < 64; k++) hc[k] = rnd();
    for (int k = 0; k < 160; k++) hist[k] = rnd();
    for (int k = 0; k < 32; k++) xin[k] = rnd();

    /* Edge tap counts including dynamic pipe boundary (0..10, 16, 64). */
    unsigned taps_list[] = {0u, 1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u, 9u, 10u, 16u, 64u};
    for (unsigned i = 0; i < 13u; i++) {
        one_fir(yv, taps_list[i], 12u);
        one_fir(yv, taps_list[i], 7u);
    }

    /* Edge block lengths including single-group and multi-group outer loops. */
    unsigned n_list[] = {0u, 1u, 2u, 3u, 4u, 5u, 7u, 8u, 9u, 12u, 32u};
    for (unsigned i = 0; i < 11u; i++)
        one_fir(yv, 64u, n_list[i]);

    /* Aliasing FIR outputs with history and coefficients. */
    one_fir(hist + 10, 8u, 12u);
    one_fir(hist + 11, 8u, 12u);
    one_fir(hist + 12, 8u, 12u);
    one_fir(hc + 1, 8u, 12u);
    one_fir(hc + 3, 8u, 12u);

    /* Overlapping forward and backward copy distances (-2..=5) across odd/even lengths. */
    unsigned cn_list[] = {0u, 1u, 2u, 3u, 4u, 5u, 7u, 8u, 9u, 15u, 16u};
    for (int off = -2; off <= 5; off++) {
        for (unsigned i = 0; i < 11u; i++)
            one_copy(off, cn_list[i]);
    }
    return 11;
}
"#;

fn run_interp(m: &sir::Module) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 80_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", 2048).unwrap()
}

fn interp_unoptimised() -> Vec<u32> {
    let tu = cfront::parse(SRC, "fos.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    run_interp(&m)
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
    let m = sharc_cc::c_to_sir(SRC, "fos.c", o).unwrap();
    assert_eq!(first_diff(&run_interp(&m), want), None, "{} sir", name);
    let (lm, funcs) = sharc_cc::target::with(o.cpu, || sharc_cc::compile_mir(&m)).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 80_000_000;
    s.call("_main", &[], &[]).unwrap();
    let got = s.read_global("_out", 2048).unwrap();
    assert_eq!(first_diff(&got, want), None, "{} mirsim", name);
}

fn check_sim_cpu(name: &str, o: &Opts, want: &[u32]) {
    let (code, _, sim, exe) = simrun::run_c_program_opts(&[("fos.c", SRC)], o).unwrap();
    assert_eq!(code, 11, "{} exit code", name);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let got: Vec<u32> = (0..2048)
        .map(|k| sim.read_dm32(base + k).unwrap())
        .collect();
    assert_eq!(first_diff(&got, want), None, "{} simulator", name);
}

// TRLC-LINKS: REQ-TC-600, REQ-TC-601, REQ-TC-602
#[test]
fn fir_outer_simd_and_dual_copy_bit_exact() {
    let want = interp_unoptimised();
    let o2_2146 = Opts::default();
    let os_2146 = Opts {
        opt_size: true,
        ..Default::default()
    };
    let o2_2156 = Opts {
        cpu: Cpu::Adsp2156x,
        ..Default::default()
    };
    let os_2156 = Opts {
        cpu: Cpu::Adsp2156x,
        opt_size: true,
        ..Default::default()
    };
    check_cpu_opts("2146x -O2", &o2_2146, &want);
    check_cpu_opts("2146x -Os", &os_2146, &want);
    check_cpu_opts("SHARC+ -O2", &o2_2156, &want);
    check_cpu_opts("SHARC+ -Os", &os_2156, &want);
    check_sim_cpu("2146x -O2", &o2_2146, &want);
    check_sim_cpu("SHARC+ -O2", &o2_2156, &want);
}

// TRLC-LINKS: REQ-TC-600, REQ-TC-601, REQ-TC-602
#[test]
fn fir_outer_simd_and_dual_copy_code_shape() {
    let plus = Opts {
        cpu: Cpu::Adsp2156x,
        ..Default::default()
    };
    let m = sharc_cc::c_to_sir(SRC, "fos.c", &plus).unwrap();
    let asm = sharc_cc::compile_opts(&m, &plus).unwrap();
    let fir = fn_body(&asm, "_fir_f_run");
    // Circular broadcast buffer L9/B9 hoisted and L9 restored to 0.
    assert!(fir.contains("L9 = "), "expected hoisted L9:\n{}", fir);
    assert!(fir.contains("L9 = 0"), "expected L9 = 0 restore:\n{}", fir);
    // Direct SIMD pair stores via DM(..., 2) or PM(..., M12).
    assert!(
        fir.contains("DM(I0, 2) = ") || fir.contains("PM(I13, M12) = "),
        "expected SIMD pair stores:\n{}",
        fir
    );
    // Dual-move DM+PM software-pipelined SIMD pair copy in copy_f.
    let cpy = fn_body(&asm, "_copy_f");
    assert!(
        cpy.contains("PM(") && cpy.contains("M12)"),
        "expected dual-move DM+PM copy:\n{}",
        cpy
    );
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-601
/// Regression: SIMD fill and dual-copy loops placed in `.exttext` (external memory, MODE1
/// effect latency 2, PGR Table A-11) must assemble cleanly with zero `sharc-as` MODE1 hazards
/// on both ADSP-2146x and SHARC+ (catches `bela_repeater` odd-tail `BTST` at step +2).
#[test]
fn external_section_simd_has_no_mode1_hazard() {
    let src = r#"
__attribute__((noinline, section(".exttext")))
void ext_fill(float *dst, int n) {
    for (int i = 0; i < n; i++) dst[i] = 0.0f;
}
__attribute__((noinline, section(".exttext")))
void ext_copy(float *dst, const float *src, int n) {
    for (int i = 0; i < n; i++) dst[i] = src[i];
}
"#;
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let o = Opts {
            cpu,
            ..Default::default()
        };
        let asm = sharc_cc::driver::to_asm(src, "ext.c", &o).unwrap();
        sharc_cc::driver::assemble(&asm, "ext.c", &o)
            .unwrap_or_else(|e| panic!("{:?} external SIMD hazard: {}\n{}", cpu, e, asm));
    }
}
