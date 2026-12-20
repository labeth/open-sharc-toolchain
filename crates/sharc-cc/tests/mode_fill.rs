// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Filled SIMD toggles (`SHARC_CC_MODE_FILL=1`, `sharc_cc::modefill`): the `piano_string`
//! benchmark kernel has SIMD regions next to pointer steps; with the setting a `MODIFY`
//! takes the NOP after a `BIT SET/CLR MODE1` and the instructions after it are reordered
//! (crate::dagdist). The simulator's outputs equal the interpreter's bit for bit on both
//! CPUs, with and without the setting, and `bench_run` takes no more cycles with it.

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

/// The listing, the simulator's outputs and its cycles, compiled for `cpu` with the setting
/// `on`.
fn build(k: &sharc_bench::Kernel, cpu: Cpu, on: bool) -> (String, Vec<u32>, u64) {
    // The tests of this file run on threads of one process, which share the environment.
    static ENV: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _env = ENV
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    std::env::set_var("SHARC_CC_MODE_FILL", if on { "1" } else { "0" });
    let o = Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(k.src, k.file, &o).unwrap();
    let run = sharc_bench::sim::run((k.src, k.file), (k.out, 0), &o).unwrap();
    std::env::remove_var("SHARC_CC_MODE_FILL");
    (asm, run.out, run.cycles)
}

/// SIMD toggles whose next instruction is not a NOP.
fn filled(asm: &str) -> usize {
    let lines: Vec<&str> = asm.lines().map(str::trim).collect();
    lines
        .windows(2)
        .filter(|w| w[0].starts_with("BIT SET MODE1 0x2") || w[0].starts_with("BIT CLR MODE1 0x2"))
        .filter(|w| w[1] != "NOP;")
        .count()
}

// TRLC-LINKS: REQ-TC-1280
#[test]
fn filled_toggles_agree_and_save_cycles() {
    let k = sharc_bench::kernel("piano_string.c").unwrap();
    let want = sharc_bench::interp((k.src, k.file), k.out, (false, false)).unwrap();
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (plain, got, c0) = build(k, cpu, false);
        assert_eq!(sharc_bench::first_diff(&want, &got), None, "{cpu:?} off");
        assert_eq!(filled(&plain), 0, "{cpu:?}");
        let (fill, got, c1) = build(k, cpu, true);
        assert_eq!(sharc_bench::first_diff(&want, &got), None, "{cpu:?} on");
        assert!(filled(&fill) > 0, "{cpu:?}");
        assert!(c1 <= c0, "{cpu:?}: {c0} -> {c1} cycles");
    }
}

// TRLC-LINKS: REQ-TC-1331
/// Kernels whose SIMD toggles follow a hardware loop's last instruction (`bq_block`: a
/// pointer step ends the loop right before `BIT CLR MODE1`): that instruction stays in the
/// loop, so the code assembles and the simulator's outputs equal the interpreter's on both
/// CPUs with the setting.
#[test]
fn a_loop_keeps_its_last_instruction() {
    for file in ["bq_block.c", "svf_voices.c", "lstm_cell.c"] {
        let k = sharc_bench::kernel(file).unwrap();
        let want = sharc_bench::interp((k.src, k.file), k.out, (false, false)).unwrap();
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let (_, got, _) = build(k, cpu, true);
            assert_eq!(sharc_bench::first_diff(&want, &got), None, "{file} {cpu:?}");
        }
    }
}
