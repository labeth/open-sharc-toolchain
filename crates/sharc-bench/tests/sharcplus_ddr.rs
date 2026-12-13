// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! SHARC+ DMC0 DDR3 (`.ext2`, `.exttext`) and L2 (`.ext`) execution in `sharc-bench`:
//! linking with `mem/adsp21569.mem`, loading into the simulator's `SysMem`, DMC0
//! initialisation, I-cache execution, bit-exact parity with ADSP-2146x and crash detection.

use sharc_bench::{crash::CodeMap, sim, simrun, Set};
use sharc_isa::target::Cpu;

const DDR_PROG: &str = r#"
__attribute__((section(".ext"))) int l2_init[4] = {10, 20, 30, 40};
__attribute__((section(".ext"))) int l2_buf[16];
__attribute__((section(".ext2"))) int ddr_init[4] = {100, 200, 300, 400};
__attribute__((section(".ext2"))) int ddr_big[300000];

__attribute__((noinline, section(".exttext"))) int far_compute(int n)
{
    int sum = 0;
    for (int i = 0; i < n; i++) {
        l2_buf[i & 15] = l2_init[i & 3] + i;
        ddr_big[i * 10000] = ddr_init[i & 3] + l2_buf[i & 15];
        sum += ddr_big[i * 10000];
    }
    return sum;
}

int main(void)
{
    return far_compute(16) + far_compute(8);
}
"#;

const DDR_KERNEL: &str = r#"
__attribute__((section(".ext"))) float l2_gain[4] = {0.25f, 0.5f, 0.75f, 1.0f};
__attribute__((section(".ext2"))) float ddr_delay[300000];
float out[8] __attribute__((section(".ext2")));

__attribute__((noinline, section(".exttext"))) void far_fill(void)
{
    for (int i = 0; i < 8; i++)
        ddr_delay[i * 30000] = (float)(i + 1) * l2_gain[i & 3];
}

void bench_init(void)
{
    far_fill();
}

void bench_run(void)
{
    for (int i = 0; i < 8; i++)
        out[i] = ddr_delay[i * 30000] + (float)i * 0.125f;
}
"#;

const WILD_FROM_EXTTEXT: &str = r#"
float out[1] __attribute__((section(".ext2")));
void bench_init(void) {}

__attribute__((noinline, section(".exttext"))) void far_bad(void)
{
    void (*f)(void) = (void (*)(void))0x4FFF00u;
    f();
}

void bench_run(void)
{
    far_bad();
    out[0] = 1.0f;
}
"#;

// TRLC-LINKS: REQ-TC-560
fn plus_opts() -> sharc_cc::driver::Opts {
    sharc_cc::driver::Opts {
        cpu: Cpu::Adsp2156x,
        ..Set::O2.opts()
    }
}

// TRLC-LINKS: REQ-TC-560
fn expected_ddr_prog() -> u32 {
    let f = |n: i32| -> i32 {
        let l2 = [10, 20, 30, 40];
        let ddr = [100, 200, 300, 400];
        (0..n)
            .map(|i| ddr[(i & 3) as usize] + l2[(i & 3) as usize] + i)
            .sum()
    };
    (f(16) + f(8)) as u32
}

// TRLC-LINKS: REQ-TC-560
/// `.ext` (L2), `.ext2` (> 1 MB in DMC0 DDR3) and `.exttext` (DDR3 ISA code) link, load and
/// run cleanly on SHARC+ with DMC0 initialised and crt0's I-cache active.
#[test]
fn ext_ext2_and_exttext_run_on_sharc_plus() {
    let (code, _, sim, exe) =
        simrun::run_c_program_opts(&[("ddr.c", DDR_PROG)], &plus_opts()).unwrap();
    assert_eq!(code, expected_ddr_prog());
    let sym = |n: &str| exe.symbols.iter().find(|s| s.name == n).unwrap().value;
    assert!((0x0800_0000..0x0803_F800).contains(&sym("_l2_init")));
    assert!((0x1018_0000..0x1800_0000).contains(&sym("_ddr_big")));
    assert!((0x40_0000..0x50_0000).contains(&sym("_far_compute")));
    let ps = sim.plus_state().expect("SHARC+ state");
    assert!(ps.dmc.initialised(), "DMC0 should be initialised");
    assert!(
        !sim.side.unimpl.iter().any(|m| m.contains("DMC0")),
        "unexpected DMC0 report: {:?}",
        sim.side.unimpl
    );
    let ic = ps.icache.as_ref().expect("I-cache enabled by crt0");
    assert!(ic.misses > 0, "expected I-cache misses on .exttext");
}

// TRLC-LINKS: REQ-TC-560
/// A kernel with `.ext`, > 1 MB `.ext2` (including `out[]`) and `.exttext` runs through
/// `sharc_bench::sim::run` on SHARC+ with the exact same words as ADSP-2146x.
#[test]
fn bench_run_ext2_and_exttext_matches_2146x() {
    let o46 = Set::O2.opts();
    let o56 = plus_opts();
    let r46 = sim::run((DDR_KERNEL, "ddr_k.c"), (8, 0), &o46).unwrap();
    let r56 = sim::run((DDR_KERNEL, "ddr_k.c"), (8, 0), &o56).unwrap();
    assert_eq!(r56.out, r46.out);
}

// TRLC-LINKS: REQ-TC-560, REQ-TC-527
/// `CodeMap` includes `.exttext` in DMC0 DDR3 and stops immediately on a jump to an
/// unmapped DMC0 ISA address outside `.exttext`, naming the `.exttext` culprit.
#[test]
fn crash_detection_handles_exttext_in_ddr3() {
    let o = plus_opts();
    let main = "void bench_run(void); int main(void) { bench_run(); return 7; }\n";
    let exe = sim::build(&[("wild.c", WILD_FROM_EXTTEXT), ("main.c", main)], &o).unwrap();
    let far = exe
        .symbols
        .iter()
        .find(|s| s.name == "_far_bad")
        .unwrap()
        .value;
    let map = CodeMap::of(&exe);
    assert!(map.contains(far));
    assert!(!map.contains(0x4F_FF00));
    let err = sim::run((WILD_FROM_EXTTEXT, "wild.c"), (1, 0), &o).unwrap_err();
    assert!(
        err.contains("crash: pc 0x4fff00 outside the program from"),
        "{err}"
    );
    assert!(err.contains("_far_bad+"), "{err}");
}
