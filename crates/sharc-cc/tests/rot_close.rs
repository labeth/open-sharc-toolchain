// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Close rotation choices decided on finished code (`SHARC_CC_ROT_CLOSE=1`): the
//! `faust_schroeder` benchmark kernel on the adsp-2156x estimates its two rotation windows
//! one unit apart with the simulator's cost terms (`SHARC_CC_COST_SIM=1`), and the one the
//! estimate takes finishes slower. With the setting both are finished: fewer cycles, the
//! interpreter's outputs bit for bit.

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

/// The simulator's outputs and cycles of `k` on the adsp-2156x with the cost terms on and
/// the setting `on`.
fn build(k: &sharc_bench::Kernel, on: bool) -> (Vec<u32>, u64) {
    std::env::set_var("SHARC_CC_COST_SIM", "1");
    std::env::set_var("SHARC_CC_ROT_CLOSE", if on { "1" } else { "0" });
    let o = Opts {
        cpu: Cpu::Adsp2156x,
        ..Default::default()
    };
    let run = sharc_bench::sim::run((k.src, k.file), (k.out, 0), &o).unwrap();
    std::env::remove_var("SHARC_CC_ROT_CLOSE");
    std::env::remove_var("SHARC_CC_COST_SIM");
    (run.out, run.cycles)
}

// TRLC-LINKS: REQ-TC-1332
#[test]
fn close_rotation_windows_are_finished() {
    let k = sharc_bench::kernel("faust_schroeder.c").unwrap();
    let want = sharc_bench::interp((k.src, k.file), k.out, (false, false)).unwrap();
    let (got, c0) = build(k, false);
    assert_eq!(sharc_bench::first_diff(&want, &got), None, "off");
    let (got, c1) = build(k, true);
    assert_eq!(sharc_bench::first_diff(&want, &got), None, "on");
    assert!(c1 < c0, "{c0} -> {c1} cycles");
}
