// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Constant addresses plus constant offsets (MMIO registers, fixed arena bases): the folded
//! address keeps the offset (open question 26).

use sharc_cc::driver::{to_asm, Opts};

// TRLC-LINKS: REQ-TC-052
#[test]
fn constant_pointer_plus_offset() {
    let src = r#"
#define REG ((volatile unsigned *)0x30000)
void w(void) { REG[3] = 7u; }
unsigned *arena(void) { unsigned *base = (unsigned *)0x200000; return base + 16; }
int back(void) { return *((volatile int *)0x40010 - 2); }
"#;
    for opt_size in [false, true] {
        let o = Opts {
            opt_size,
            ..Default::default()
        };
        let asm = to_asm(src, "cp.c", &o).unwrap();
        for want in ["0x30003", "0x200010", "0x4000E"] {
            assert!(asm.contains(want), "no {} in\n{}", want, asm);
        }
    }
}
