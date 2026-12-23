// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Programs with 40-bit `double` that random testing found (2026-12-23), run on the
//! simulator for both processors against the SIR interpreter:
//!
//! - `recursive` runs out of registers: two reloads of a spilled value came to lie side by
//!   side between a transfer to PX and the store from it, and the value on its way to memory
//!   was replaced by the reloaded one (crate::regalloc, `pxsafe`; wrong values on the
//!   ADSP-2156x, without a diagnostic in a release build);
//! - `butterfly` adds and subtracts the same operands beside a load from each data bus: the
//!   instruction was listed with immediate steps, which it cannot hold (crate::bundle), and
//!   the assembler refused it (ADSP-2146x);
//! - `filter` spills a value in the copy of its loop that runs when the count is too low for
//!   the pipelined one: the registers of that copy were new ones, without the mark of a
//!   40-bit value (crate::sched), and the spill kept 32 bits of it;
//! - `lanes` does the same to two values: the two stores to native 40-bit memory became one
//!   store in SIMD mode, which writes the first word only (crate::slpblock);
//! - `exact` negates and compares values just loaded from native 40-bit memory: a load was
//!   taken for a 32-bit value, for which these operations need no rounding mode, and they
//!   ran in the 32-bit one (crate::rndmode).

mod simrun;

use sharc_cc::driver::{self, FloatFormat, Opts};
use sharc_isa::target::Cpu;

const SRC: &str = r#"
#include <sharc40.h>
double A[110], H[84], io[4], out[160];
double DOUBLE_DM L[60];
double DOUBLE_DM R[60];
double DOUBLE_DM K[84];
float W[20];
double g[2] = { 0.33, -0.41 };
volatile int n = 12;
__attribute__((noinline)) static void recursive(double *l, const double *k, double g0, double g1, double *io, int m)
{
    double a = io[0], b = io[1];
    for (int i = 0; i < m; i++) {
        double sv = k[0] * g0 + g1;
        double a0 = a - (-0.375) * a, b0 = b - (-0.375) * b;
        l[0] = a0;
        l[1] = b0;
        double a1 = l[0] * a + a * 0.25, b1 = l[1] * b + b * 0.25;
        double a2 = a - g0 * l[2], b2 = b - g0 * l[3];
        double a3 = (-0.375) * a2 + a, b3 = (-0.375) * b2 + b;
        double a5 = a2 * g0 + a1 * 0.25, b5 = b2 * g0 + b1 * 0.25;
        l[0] = a5;
        l[1] = b5;
        double a6 = a5 * 0.5 + a1 * 0.25, b6 = b5 * 0.5 + b1 * 0.25;
        double a7 = a3 - sv * a5, b7 = b3 - sv * b5;
        double a8 = (-0.375) * a7 + a1, b8 = (-0.375) * b7 + b1;
        double a9 = a6 * a8 + a * 0.25, b9 = b6 * b8 + b * 0.25;
        l[2] = a8;
        l[3] = b8;
        a = a9 * 0.5;
        b = b9 * 0.5;
        l += 4;
        k += 1;
    }
    io[0] = a;
    io[1] = b;
}
__attribute__((noinline)) static void butterfly(double DOUBLE_DM *restrict l, double DOUBLE_DM *restrict r, const double DOUBLE_DM *restrict k, const float *restrict w, double g0, double g1, int m)
{
    for (int i = 0; i < m; i++) {
        double sv = k[0] * g0 + g1;
        double a0 = w[i] * l[0] + l[0];
        l[1] = a0;
        double a1 = l[1] + (-0.375);
        double a3 = (l[1] - (-0.375)) * 0.5;
        double a4 = w[i] * a1 + a0;
        double a5 = a3 * k[0] + a4 * 0.25;
        l[0] = a5;
        double a8 = (l[1] - sv) * 0.5;
        double a9 = k[1] * a8 + a8;
        l[0] = a9;
        double b0 = w[i] * r[0] + r[0];
        r[1] = b0;
        double b1 = r[1] + (-0.375);
        double b3 = (r[1] - (-0.375)) * 0.5;
        double b4 = w[i] * b1 + b0;
        double b5 = b3 * k[0] + b4 * 0.25;
        r[0] = b5;
        double b8 = (r[1] - sv) * 0.5;
        double b9 = k[1] * b8 + b8;
        r[0] = b9;
        l += 2;
        r += 2;
        k += 3;
    }
}
int main(void)
{
    for (int i = 0; i < 110; i++) { double s = i - 54; A[i] = s * 0.0093; }
    for (int i = 0; i < 60; i++) { double s = 27 - i; L[i] = s * 0.0171; }
    for (int i = 0; i < 60; i++) { double s = i - 31; R[i] = s * 0.0131; }
    for (int i = 0; i < 84; i++) { double s = 40 - i; H[i] = s * 0.0113; }
    for (int i = 0; i < 84; i++) { double s = 40 - i; K[i] = s * 0.0127; }
    for (int i = 0; i < 20; i++) W[i] = i * 0.03125f;
    for (int i = 0; i < 4; i++) { double s = i + 1; io[i] = s * 0.171; }
    recursive(A + 4, H, g[0], g[1], io, n);
    butterfly(L, R, K, W, g[0], g[1], n);
    for (int i = 0; i < 60; i++) out[i] = A[i];
    for (int i = 0; i < 48; i++) out[60 + i] = L[i];
    for (int i = 0; i < 48; i++) out[108 + i] = R[i];
    for (int i = 0; i < 4; i++) out[156 + i] = io[i];
    return 0;
}
"#;

const SPILLED_LOOP: &str = r#"
#include <sharc40.h>
double DOUBLE_DM A[110];
double DOUBLE_DM B[60];
double DOUBLE_DM K[84];
float W[20];
double g[2] = { 0.33, -0.41 }, io[4], out[104];
volatile int n = 1;
__attribute__((noinline)) static void filter(double DOUBLE_DM *restrict l, double DOUBLE_DM *restrict r, const double DOUBLE_DM *restrict k, const float *restrict w, double g0, double g1, double *restrict io, int m)
{
    double c0_0 = io[0], c0_1 = io[1], c1_0 = io[2], c1_1 = io[3];
    for (int i = 0; i < m; i++) {
        double t0_0 = c1_0-k[0]*l[0];
        double t0_1 = c1_1-k[0]*r[0];
        double t1_0 = (-0.375)*c1_0+t0_0;
        double t1_1 = (-0.375)*c1_1+t0_1;
        double t2_0 = g0*c0_0+c1_0;
        double t2_1 = g0*c0_1+c1_1;
        double t3_0 = l[1]-(-0.375)*l[0];
        double t3_1 = r[1]-(-0.375)*r[0];
        double t4_0 = t2_0+t2_0;
        double t4_1 = t2_1+t2_1;
        l[0] = t4_0;
        r[0] = t4_1;
        double t5_0 = c0_0-0.5*t4_0;
        double t5_1 = c0_1-0.5*t4_1;
        double t6_0 = t5_0*k[0]+t5_0*0.25;
        double t6_1 = t5_1*k[0]+t5_1*0.25;
        double t7_0 = k[0]*t2_0+t5_0;
        double t7_1 = k[0]*t2_1+t5_1;
        l[0] = t7_0;
        r[0] = t7_1;
        double t8_0 = (-0.375)*l[1]+t5_0;
        double t8_1 = (-0.375)*r[1]+t5_1;
        double t9_0 = g0*t4_0+l[1];
        double t9_1 = g0*t4_1+r[1];
        double t10_0 = t4_0-g0*l[1];
        double t10_1 = t4_1-g0*r[1];
        double t11_0 = g1*t3_0+c1_0;
        double t11_1 = g1*t3_1+c1_1;
        double t12_0 = t7_0-k[0]*t1_0;
        double t12_1 = t7_1-k[0]*t1_1;
        double t13_0 = t10_0-(-0.375)*t2_0;
        double t13_1 = t10_1-(-0.375)*t2_1;
        double t14_0 = t4_0*t6_0+t8_0*0.25;
        double t14_1 = t4_1*t6_1+t8_1*0.25;
        l[1] = t11_0;
        r[1] = t11_1;
        c0_0 = t14_0;
        c0_1 = t14_1;
        c1_0 = t13_0;
        c1_1 = t13_1;
        l += 2;
        r += 2;
        k += 3;
    }
    io[0] = c0_0;
    io[1] = c0_1;
    io[2] = c1_0;
    io[3] = c1_1;
}
int main(void)
{
    for (int i = 0; i < 110; i++) { double s = i - 54; A[i] = s * 0.0093; }
    for (int i = 0; i < 60; i++) { double s = 27 - i; B[i] = s * 0.0171; }
    for (int i = 0; i < 84; i++) { double s = 40 - i; K[i] = s * 0.0127; }
    for (int i = 0; i < 20; i++) W[i] = i * 0.03125f;
    for (int i = 0; i < 4; i++) { double s = i + 1; io[i] = s * 0.171; }
    filter(A + 4, B + 4, K, W, g[0], g[1], io, n);
    for (int i = 0; i < 50; i++) out[i] = A[i];
    for (int i = 0; i < 50; i++) out[50 + i] = B[i];
    for (int i = 0; i < 4; i++) out[100 + i] = io[i];
    return 0;
}
"#;

const PAIRED_STORES: &str = r#"
#include <sharc40.h>
double DOUBLE_DM X[2];
double DOUBLE_DM Y[2];
double P[3] = { 0.1, 0.2, 0.3 }, out[2];
__attribute__((noinline)) void lanes(double DOUBLE_DM *restrict y, const double DOUBLE_DM *restrict x, double p, double q, double r)
{
    double a = x[0], b = x[1];
    double a1 = a * p + q, b1 = b * p + q;
    double a2 = a1 * a + r, b2 = b1 * b + r;
    double a3 = a2 * a1 - p, b3 = b2 * b1 - p;
    double a4 = a3 * a + q, b4 = b3 * b + q;
    double a5 = a4 * a2 - r, b5 = b4 * b2 - r;
    double a6 = a5 * a + p, b6 = b5 * b + p;
    double a7 = a6 * a3 + a4, b7 = b6 * b3 + b4;
    double a8 = a7 * a5 - a6, b8 = b7 * b5 - b6;
    y[0] = a8;
    y[1] = b8;
}
void (*volatile call)(double DOUBLE_DM *restrict, const double DOUBLE_DM *restrict, double, double, double) = lanes;
int main(void)
{
    for (int i = 0; i < 2; i++) { double s = i + 1; X[i] = s * 0.171; }
    call(Y, X, P[0] / 3, P[1] / 3, P[2] / 7);
    out[0] = Y[0];
    out[1] = Y[1];
    return 0;
}
"#;

const LOADED_VALUES: &str = r#"
#include <math.h>
#include <sharc40.h>
double DOUBLE_DM X[5];
double DOUBLE_DM Y[5];
double out[5];
__attribute__((noinline)) void exact(double DOUBLE_DM *y, const double DOUBLE_DM *x, double p)
{
    y[0] = -x[0];
    y[1] = fabs(x[1]);
    y[2] = x[2] > p ? x[2] : p;
    y[3] = x[3] < p ? p : x[3];
    y[4] = -x[4];
}
int main(void)
{
    for (int i = 0; i < 5; i++) { double s = i + 1; X[i] = s * 0.171; }
    exact(Y, X, 0.1);
    for (int i = 0; i < 5; i++) out[i] = Y[i];
    return 0;
}
"#;

/// Compiles `src` for `cpu` and compares every word of its `out`, `len` values, with the
/// interpreter's.
fn check((src, len): (&str, u32), cpu: Cpu) {
    let o = Opts {
        cpu,
        double: FloatFormat::F40,
        ..Default::default()
    };
    let m = driver::to_sir(src, "k.c", &o).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.call("_main", &[]).unwrap();
    let want = it.read_global("_out", 2 * len).unwrap();

    let asm = driver::to_asm(src, "k.c", &o).unwrap();
    let obj = driver::assemble(&asm, "k.c", &o).unwrap();
    let exe = driver::link(vec![("k.c".into(), obj)], &o).unwrap().exe;
    let sym = |s: &str| exe.symbols.iter().find(|x| x.name == s).unwrap().value;
    let mut sim = simrun::load(&exe).unwrap();
    sim.core.pc = sym("_start");
    let mut steps = 0;
    while !sim.core.idle {
        steps += 1;
        assert!(steps < 2_000_000, "timeout");
        sim.step(&mut sharc::NullBus).unwrap();
    }
    let read = |k| simrun::read_dm32(&mut sim, sym("_out") + k).unwrap();
    let got: Vec<u32> = (0..2 * len).map(read).collect();
    assert_eq!(got, want, "{cpu:?}");
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-1566
#[test]
fn reloads_side_by_side_and_dual_adds_2146x() {
    check((SRC, 160), Cpu::Adsp2146x);
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-1566
#[test]
fn reloads_side_by_side_and_dual_adds_2156x() {
    check((SRC, 160), Cpu::Adsp2156x);
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-1608
#[test]
fn spilled_loop_copy_keeps_40_bits_2146x() {
    check((SPILLED_LOOP, 104), Cpu::Adsp2146x);
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-1608
#[test]
fn spilled_loop_copy_keeps_40_bits_2156x() {
    check((SPILLED_LOOP, 104), Cpu::Adsp2156x);
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-1609
#[test]
fn native_stores_are_no_lanes_2146x() {
    check((PAIRED_STORES, 2), Cpu::Adsp2146x);
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-1609
#[test]
fn native_stores_are_no_lanes_2156x() {
    check((PAIRED_STORES, 2), Cpu::Adsp2156x);
}

// TRLC-LINKS: REQ-TC-1541
#[test]
fn loaded_values_keep_40_bits_in_exact_operations_2146x() {
    check((LOADED_VALUES, 5), Cpu::Adsp2146x);
}

// TRLC-LINKS: REQ-TC-1541
#[test]
fn loaded_values_keep_40_bits_in_exact_operations_2156x() {
    check((LOADED_VALUES, 5), Cpu::Adsp2156x);
}
