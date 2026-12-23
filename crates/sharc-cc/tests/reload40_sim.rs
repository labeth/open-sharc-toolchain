// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Two programs with 40-bit `double` that random testing found (2026-12-23), run on the
//! simulator for both processors against the SIR interpreter:
//!
//! - `recursive` runs out of registers: two reloads of a spilled value came to lie side by
//!   side between a transfer to PX and the store from it, and the value on its way to memory
//!   was replaced by the reloaded one (crate::regalloc, `pxsafe`; wrong values on the
//!   ADSP-2156x, without a diagnostic in a release build);
//! - `butterfly` adds and subtracts the same operands beside a load from each data bus: the
//!   instruction was listed with immediate steps, which it cannot hold (crate::bundle), and
//!   the assembler refused it (ADSP-2146x).

mod simrun;

use sharc_cc::driver::{self, FloatFormat, Opts};
use sharc_isa::target::Cpu;

/// The values of `out`.
const OUT: u32 = 160;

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

/// Compiles [`SRC`] for `cpu` and compares every word of `out` with the interpreter's.
fn check(cpu: Cpu) {
    let o = Opts {
        cpu,
        double: FloatFormat::F40,
        ..Default::default()
    };
    let m = driver::to_sir(SRC, "k.c", &o).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.call("_main", &[]).unwrap();
    let want = it.read_global("_out", 2 * OUT).unwrap();

    let asm = driver::to_asm(SRC, "k.c", &o).unwrap();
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
    let got: Vec<u32> = (0..2 * OUT).map(read).collect();
    assert_eq!(got, want, "{cpu:?}");
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-1566
#[test]
fn reloads_side_by_side_and_dual_adds_2146x() {
    check(Cpu::Adsp2146x);
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-1566
#[test]
fn reloads_side_by_side_and_dual_adds_2156x() {
    check(Cpu::Adsp2156x);
}
