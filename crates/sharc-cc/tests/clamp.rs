// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! A clamp of an integer to -n..n is MIN and MAX. The manual leaves open what CLIP makes of
//! 0x80000000 (docs/open-questions.md), and no run in the simulator could show a difference.

use sharc_cc::driver::{parse_args, to_asm};

const SRC: &str = "
int minmax(int x) { int y = x > 100 ? 100 : x; return y < -100 ? -100 : y; }
int maxmin(int x) { int y = x < -100 ? -100 : x; return y > 100 ? 100 : y; }
int product(int a, int b)
{
    int x = a * b;
    if (x > 32767) x = 32767;
    if (x < -32767) x = -32767;
    return x;
}
";

// TRLC-LINKS: REQ-TC-104
#[test]
fn a_clamp_is_no_clip() {
    for flags in [["-O2", "-fegraph"], ["-Os", "-fegraph"]] {
        let o = parse_args(&flags.map(String::from)).unwrap();
        let asm = to_asm(SRC, "clamp.c", &o).unwrap();
        assert!(!asm.contains("CLIP"), "{flags:?}\n{asm}");
        for op in ["MIN(", "MAX("] {
            let n = asm.matches(op).count();
            assert_eq!(n, 3, "{flags:?} {op}\n{asm}");
        }
    }
}
