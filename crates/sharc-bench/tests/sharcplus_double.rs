// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
// SPDX-License-Identifier: GPL-3.0-or-later
//! The `double` kernel `kernels/dp_biquad.c` (low-frequency biquads and a DC blocker in
//! double, `-fdouble64`) on the simulator's SHARC+ core: compiled for SHARC+ its 64-bit
//! operations are inline (sharc-cc `dp.rs`), scheduled for the 2146x they are calls to the
//! run-time helpers (`sharcplus/dp.s` on this core). Both must give the IEEE binary64 result of
//! a host model bit for bit (the kernel's values stay normal, where the hardware rules and IEEE
//! agree), and the inline code must take well under half the cycles.

use sharc_bench::sim::run_on_sharc_plus;
use sharc_isa::target::Cpu;

const SRC: &str = include_str!("../kernels/dp_biquad.c");
const N: usize = 32;
const NS: usize = 4;
const WORDS: u32 = (N + 2 * NS + 1) as u32;

/// The coefficients of the kernel (b0, b1, b2, a1, a2).
const COEF: [[f64; 5]; NS] = [
    [
        1.7103058908716714e-06,
        3.4206117817433428e-06,
        1.7103058908716714e-06,
        -1.9962976017691223,
        0.9963044429926857,
    ],
    [
        6.828594198269291e-06,
        1.3657188396538582e-05,
        6.828594198269291e-06,
        -1.992595228750302,
        0.992622543127095,
    ],
    [
        2.7213807988313326e-05,
        5.442761597662665e-05,
        2.7213807988313326e-05,
        -1.9851906578962613,
        0.9852995131282146,
    ],
    [
        0.00010805808154678029,
        0.00021611616309356058,
        0.00010805808154678029,
        -1.9703828983741987,
        0.9708151307003857,
    ],
];

struct Rnd(u32);
impl Rnd {
    fn next(&mut self) -> f32 {
        self.0 = self.0.wrapping_mul(1664525).wrapping_add(1013904223);
        ((self.0 >> 21) as i32 - 1024) as f32 * (1.0 / 1024.0)
    }
}

/// One transposed direct form II section over `x`; returns the final state.
fn section(c: &[f64; 5], (mut z1, mut z2): (f64, f64), x: &mut [f32]) -> (f64, f64) {
    for s in x.iter_mut() {
        let i = *s as f64;
        let y = c[0] * i + z1;
        z1 = c[1] * i - c[3] * y + z2;
        z2 = c[2] * i - c[4] * y;
        *s = y as f32;
    }
    (z1, z2)
}

/// `out` of `bench_init(); bench_run();` in IEEE binary64 on the host.
fn model() -> Vec<u32> {
    let mut r = Rnd(4242);
    let mut buf: Vec<f32> = (0..N).map(|_| r.next()).collect();
    let z: Vec<(f64, f64)> = (0..NS)
        .map(|_| (1e-3 * r.next() as f64, 1e-3 * r.next() as f64))
        .collect();
    let fin: Vec<(f64, f64)> = (0..NS).map(|k| section(&COEF[k], z[k], &mut buf)).collect();
    let (mut x1, mut y1) = (0.0f64, 0.25f64);
    let mut out: Vec<f32> = buf
        .iter()
        .map(|&s| {
            let v = s as f64;
            let y = v - x1 + 0.9995 * y1;
            (x1, y1) = (v, y);
            y as f32
        })
        .collect();
    for (a, b) in &fin {
        out.extend([(a * 1e3) as f32, (b * 1e3) as f32]);
    }
    out.push(y1 as f32);
    out.iter().map(|f| f.to_bits()).collect()
}

// TRLC-LINKS: REQ-TC-170, REQ-TC-095
#[test]
fn double_kernel_inline_on_sharc_plus() {
    let want = model();
    let run = |cpu| {
        let o = sharc_cc::driver::Opts {
            cpu,
            double: sharc_cc::driver::FloatFormat::F64,
            ..sharc_bench::Set::O2.opts()
        };
        let r = run_on_sharc_plus((SRC, "dp_biquad.c"), WORDS, &o).unwrap();
        assert_eq!(r.out, want, "scheduled for {cpu}");
        r.cycles
    };
    let (calls, inline) = (run(Cpu::Adsp2146x), run(Cpu::Adsp2156x));
    eprintln!("dp_biquad.c: helper calls {calls} cycles, inline {inline} cycles");
    assert!(2 * inline < calls, "inline {inline} against calls {calls}");
}
