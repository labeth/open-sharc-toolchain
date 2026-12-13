// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! No stack access in SIMD mode (agent/integ7 regression, found by agent plusasm on trk via
//! the SIR path): a sample loop that ends in a latch-copy block of 20 word pairs, which lane
//! pairing turns into one straight-line SIMD region. Scheduled for SHARC+, the list schedule
//! put all 20 loads before the stores, the final allocation spilled inside the region, and a
//! single-word spill store in SIMD mode also wrote the next word, the return address
//! (`DM(-2, I6) = R15` writes S15 to `DM(-1, I6)`): the program jumped to 0x21. Both schedules,
//! at -O2 and -ffast-math, must keep stack accesses out of SIMD mode and give the
//! interpreter's words (-O2) or the same words on both schedules (-ffast-math).

use sharc_bench::{first_diff, interp, Set};
use sharc_isa::target::Cpu;

const FILE: &str = "simdspill.c";
const WORDS: u32 = 64 + 80;

const SRC: &str = r#"
#define NK 20
struct st { float h[NK][4]; };
struct st S;
float xin[64], out[64 + 4 * NK];

#define STEP(k)                                                                       \
    {                                                                                 \
        float u = t->h[k][0] * (0.5f + 0.01f * k) + a;                                \
        float v = t->h[k][1] * (0.25f + 0.02f * k) - a;                               \
        t->h[k][2] = u;                                                               \
        t->h[k][3] = v;                                                               \
        acc += u * v;                                                                 \
    }
#define LATCH(k) t->h[k][0] = t->h[k][2]; t->h[k][1] = t->h[k][3];

void run(struct st *t, const float *x, float *y, int n)
{
    for (int i = 0; i < n; i++) {
        float a = x[i], acc = 0.0f;
        STEP(0) STEP(1) STEP(2) STEP(3) STEP(4) STEP(5) STEP(6) STEP(7) STEP(8) STEP(9)
        STEP(10) STEP(11) STEP(12) STEP(13) STEP(14) STEP(15) STEP(16) STEP(17) STEP(18) STEP(19)
        y[i] = acc;
        LATCH(0) LATCH(1) LATCH(2) LATCH(3) LATCH(4) LATCH(5) LATCH(6) LATCH(7) LATCH(8) LATCH(9)
        LATCH(10) LATCH(11) LATCH(12) LATCH(13) LATCH(14) LATCH(15) LATCH(16) LATCH(17) LATCH(18)
        LATCH(19)
    }
}

void bench_init(void)
{
    unsigned seed = 7u;
    for (int i = 0; i < 64; i++) {
        seed = seed * 1664525u + 1013904223u;
        xin[i] = (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
    }
    for (int k = 0; k < NK; k++)
        for (int j = 0; j < 4; j++)
            S.h[k][j] = 0.001f * (float)(k * 4 + j);
}

void bench_run(void)
{
    run(&S, xin, out, 64);
    for (int k = 0; k < NK; k++)
        for (int j = 0; j < 4; j++)
            out[64 + 4 * k + j] = S.h[k][j];
}
"#;

// TRLC-LINKS: REQ-TC-386
/// The stack accesses (`DM(.., I6)`, `DM(.., I7)`, `DM(I7, ..)`) between `BIT SET MODE1` and
/// `BIT CLR MODE1` of PEYEN in assembly text `asm` (program order: the regions here are
/// straight-line).
fn simd_stack_accesses(asm: &str) -> Vec<String> {
    let mut on = false;
    let mut out = Vec::new();
    for l in asm.lines().map(str::trim) {
        on = match l {
            "BIT SET MODE1 0x200000;" => true,
            "BIT CLR MODE1 0x200000;" => false,
            _ => on,
        };
        if on && ["I6)", "I7)", "(I7,"].iter().any(|p| l.contains(p)) {
            out.push(l.to_string());
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-385
/// `bench_run()`'s words of the kernel in flag set `set` scheduled for `cpu`, after checking
/// its assembly: a SHARC+ schedule runs on the SHARC+ core, a 2146x one on the 2146x core.
fn words(set: Set, cpu: Cpu) -> Vec<u32> {
    let o = sharc_cc::driver::Opts { cpu, ..set.opts() };
    let asm = sharc_cc::driver::to_asm(SRC, FILE, &o).unwrap();
    let bad = simd_stack_accesses(&asm);
    assert!(
        bad.is_empty(),
        "{set:?} {cpu}: stack accesses in SIMD mode: {bad:?}"
    );
    let run = match cpu {
        Cpu::Adsp2156x => sharc_bench::sim::run_on_sharc_plus((SRC, FILE), WORDS, &o),
        _ => sharc_bench::sim::run((SRC, FILE), (WORDS, 0), &o),
    };
    run.unwrap_or_else(|e| panic!("{set:?} {cpu}: {e}")).out
}

// TRLC-LINKS: REQ-TC-385, REQ-TC-386
#[test]
fn latch_copy_region_keeps_stack_accesses_out_of_simd_mode() {
    let o = sharc_cc::driver::Opts {
        cpu: Cpu::Adsp2146x,
        ..Set::O2.opts()
    };
    let asm = sharc_cc::driver::to_asm(SRC, FILE, &o).unwrap();
    assert!(
        asm.contains("BIT SET MODE1 0x200000"),
        "the latch copies are no SIMD region"
    );
    let want = interp((SRC, FILE), WORDS, (false, false)).unwrap();
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        if let Some(d) = first_diff(&want, &words(Set::O2, cpu)) {
            panic!("-O2 scheduled for {cpu}: {d}");
        }
    }
    let fast = words(Set::Fast, Cpu::Adsp2146x);
    if let Some(d) = first_diff(&fast, &words(Set::Fast, Cpu::Adsp2156x)) {
        panic!("-ffast-math SHARC+ against 2146x schedule: {d}");
    }
}
