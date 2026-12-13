// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Fast interrupt handlers (`interrupt("fast")`, docs/abi.md): the handler runs on the
//! alternate register files and saves nothing else; the interrupted code's registers must
//! survive. Run in the `sharc` simulator with the SFT0I vector pointing straight at the
//! handler (a hand-written vector, as the ABI asks for `interrupt` functions).

mod simrun;

use sharc::NullBus;

const SRC: &str = r#"
#include <sharc.h>
volatile int hits;
volatile unsigned mode_seen;
int buf[8];
int regs[48];

__attribute__((interrupt("fast"))) void fasth(void)
{
    int h = hits + 1;
    hits = h;
    for (int k = 0; k < 8; k++)
        buf[k] = buf[k] * 3 + k * h;
    float f = (float)h * 0.5f;
    buf[0] += (int)(f * 4.0f);
    mode_seen = __builtin_sysreg_read(SYSREG_MODE1);
}

int main(void)
{
    for (int k = 0; k < 8; k++)
        buf[k] = k + 1;
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 28); /* SFT0I, IRPTL bit 28 (PGR B-4) */
    /* Every register the handler could disturb holds a known value across the interrupt. */
    asm("R0 = 1; R1 = 2; R2 = 3; R3 = 4; R4 = 5; R5 = 6; R6 = 7; R7 = 8;\n"
        "R8 = 9; R9 = 10; R10 = 11; R11 = 12; R12 = 13; R13 = 14; R14 = 15; R15 = 16;\n"
        "I0 = 101; I1 = 102; I2 = 103; I3 = 104; I4 = 105; I5 = 106;\n"
        "M0 = 201; M1 = 202; M2 = 203; M3 = 204; M4 = 205;\n"
        "I8 = 301; I9 = 302; I10 = 303; I11 = 304; I12 = 305; I13 = 306; I14 = 307; I15 = 308;\n"
        "M8 = 401; M9 = 402; M10 = 403; M11 = 404; M12 = 405;\n"
        "MRF = 0; MRB = 0;\n"
        "BIT SET IRPTL 0x10000000; NOP; NOP; NOP; NOP; NOP;\n"
        "DM(_regs + 0) = R0; DM(_regs + 1) = R1; DM(_regs + 2) = R2; DM(_regs + 3) = R3;\n"
        "DM(_regs + 4) = R4; DM(_regs + 5) = R5; DM(_regs + 6) = R6; DM(_regs + 7) = R7;\n"
        "DM(_regs + 8) = R8; DM(_regs + 9) = R9; DM(_regs + 10) = R10; DM(_regs + 11) = R11;\n"
        "DM(_regs + 12) = R12; DM(_regs + 13) = R13; DM(_regs + 14) = R14; DM(_regs + 15) = R15;\n"
        "DM(_regs + 16) = I0; DM(_regs + 17) = I1; DM(_regs + 18) = I2; DM(_regs + 19) = I3;\n"
        "DM(_regs + 20) = I4; DM(_regs + 21) = I5;\n"
        "DM(_regs + 22) = M0; DM(_regs + 23) = M1; DM(_regs + 24) = M2; DM(_regs + 25) = M3;\n"
        "DM(_regs + 26) = M4;\n"
        "DM(_regs + 27) = I8; DM(_regs + 28) = I9; DM(_regs + 29) = I10; DM(_regs + 30) = I11;\n"
        "DM(_regs + 31) = I12; DM(_regs + 32) = I13; DM(_regs + 33) = I14; DM(_regs + 34) = I15;\n"
        "DM(_regs + 35) = M8; DM(_regs + 36) = M9; DM(_regs + 37) = M10; DM(_regs + 38) = M11;\n"
        "DM(_regs + 39) = M12;\n"
        "R0 = MR0F; DM(_regs + 40) = R0; R0 = MR0B; DM(_regs + 41) = R0;"
        : : : "R0", "R1", "R2", "R3", "R4", "R5", "R6", "R7", "R8", "R9", "R10", "R11",
              "R12", "R13", "R14", "R15", "I0", "I1", "I2", "I3", "I4", "I5", "M0", "M1",
              "M2", "M3", "I8", "I9", "I10", "I11", "I12", "I13", "I14", "I15", "M8", "M9",
              "M10", "M11", "M4", "M12", "MRF", "MRB");
    return hits;
}
"#;

// TRLC-LINKS: REQ-TC-060, REQ-TC-070
#[test]
fn fast_interrupt_handler_keeps_interrupted_registers() {
    let o = sharc_cc::driver::Opts::default();
    let asm = sharc_cc::driver::to_asm(SRC, "fast.c", &o).unwrap();
    assert!(asm.contains("BIT SET MODE1 0x104F4"), "{}", asm);
    let obj = sharc_cc::driver::assemble(&asm, "fast.c", &o).unwrap();
    let exe = sharc_cc::driver::link(vec![("fast.c".into(), obj)], &o)
        .unwrap()
        .exe;
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
    let mut s = simrun::load(&exe).unwrap();
    // SFT0I vector (38, PGR Table B-2): `JUMP _fasth;` (no status push: RTI of a software
    // interrupt pops only the PC stack, and the handler pushes and pops STS itself).
    let jump = sharc_cc::driver::assemble(
        &format!(
            "    .section .text;\n    JUMP 0x{:X};\n    NOP;\n",
            sym("_fasth")
        ),
        "v.s",
        &o,
    )
    .unwrap();
    let text = jump.sections.iter().find(|x| x.name == ".text").unwrap();
    s.load_pm48(sym("__sharc_ivt") + 4 * 38, &text.data)
        .unwrap();
    s.core.pc = sym("_start");
    let mut bus = NullBus;
    let mut steps = 0u64;
    while !s.core.idle {
        steps += 1;
        assert!(steps < 5_000_000, "timeout at pc {:#x}", s.core.pc);
        s.step(&mut bus)
            .unwrap_or_else(|e| panic!("stopped: {:?} at {:#x}", e, s.core.pc));
    }
    let rd = |a: u32| s.read_dm32(a).unwrap();
    assert_eq!(rd(sym("__sharc_exit_code")), 1, "handler ran once");
    let mode = rd(sym("_mode_seen"));
    assert_eq!(mode & 0x4F4, 0x4F4, "MODE1 in the handler {:#x}", mode);
    let buf: Vec<u32> = (0..8).map(|k| rd(sym("_buf") + k)).collect();
    let mut want: Vec<u32> = (0..8).map(|k| (k + 1) * 3 + k).collect();
    want[0] += 2;
    assert_eq!(buf, want);
    let regs: Vec<u32> = (0..42).map(|k| rd(sym("_regs") + k)).collect();
    let mut expect: Vec<u32> = (1..=16).collect();
    expect.extend(101..=106);
    expect.extend(201..=205);
    expect.extend(301..=308);
    expect.extend(401..=405);
    expect.extend([0, 0]);
    assert_eq!(regs, expect, "interrupted registers");
}

// TRLC-LINKS: REQ-TC-056
/// A fast handler cannot call functions (callees use the primary registers): an integer
/// division needs a run-time helper. A float division is inline at -O2 (its fix-up stub
/// uses only the result register), so it is accepted.
#[test]
fn fast_interrupt_handler_rejects_calls() {
    let o = sharc_cc::driver::Opts::default();
    let src = "volatile int q, d = 3;\n\
               __attribute__((interrupt(\"fast\"))) void h(void) { q = q / d; }\n";
    let e = sharc_cc::driver::to_asm(src, "c.c", &o).unwrap_err();
    assert!(e.contains("cannot call"), "{}", e);
    let src = "volatile float q, d = 3.0f;\n\
               __attribute__((interrupt(\"fast\"))) void h(void) { q = q / d; }\n";
    let asm = sharc_cc::driver::to_asm(src, "c.c", &o).unwrap();
    assert!(!asm.contains("__sharc_fdiv"), "{}", asm);
}
