// SPDX-License-Identifier: GPL-3.0-or-later
//! A two-word access (a SIMD pair or a long word) is one transfer on the 64-bit internal data
//! bus (PGR 7-39): where a DM access may meet the block instructions are fetched from, it
//! costs the one conflict cycle of a single-word access, not one per word. Bounds still cover
//! the simulator's cycles.

mod common;

use sharc_wcet::Config;

/// Calls `_f(_buf)` through the ABI call sequence, then idles.
const STUB: &str = r#"
    .section .data;
_buf: .space 16;
    .section .text;
    .global _start;
_start:
    M5 = 0; M6 = 1; M7 = -1; M13 = 0; M14 = 1; M15 = -1;
    L0 = 0; L1 = 0; L2 = 0; L3 = 0; L4 = 0; L5 = 0; L6 = 0; L7 = 0;
    L8 = 0; L9 = 0; L10 = 0; L11 = 0; L12 = 0; L13 = 0; L14 = 0; L15 = 0;
    I7 = __stack_end;
    MODIFY(I7, -17);
    I6 = I7;
    R4 = _buf;
    CJUMP _f (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
.Lh:
    IDLE;
    JUMP .Lh;
"#;

/// A single-word load, a SIMD pair load and a long-word load through the pointer argument
/// (an object anywhere in internal memory: each may meet the fetch block).
const LOADS: &str = r#"
    .section .text;
    .global _f;
    .global _one;
    .global _pair;
    .global _long;
_f:
    I0 = R4;
    NOP; NOP; NOP;
_one:
    R0 = DM(I0, M5);
    BIT SET MODE1 0x200000;
    NOP;
_pair:
    R1 = DM(I0, M5);
    BIT CLR MODE1 0x200000;
    NOP;
_long:
    R2 = DM(I0, M5) (LW);
    I12 = DM(-1, I6);
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
"#;

// TRLC-LINKS: REQ-TC-492
#[test]
fn two_word_access_costs_one_fetch_conflict() {
    let exe = common::link_asm(&[("f.s", LOADS), ("stub.s", STUB)]);
    let mut s = common::load(&exe);
    let f = common::sym(&exe, "_f");
    let calls = common::measure_calls(&mut s, (common::sym(&exe, "_start"), f), 100_000);
    let ann = "entry _f\n  arg 0 = obj internal\nend\n";
    let r = common::bound(&exe, ("_f", ann), &Config::default());
    common::check("two-word loads", &r, &calls);
    let cost = |name: &str| {
        let pc = common::sym(&exe, name);
        r.listing.iter().find(|x| x.0 == pc).map(|x| x.1)
    };
    let one = cost("_one").expect("listed");
    assert_eq!(one, 2, "a possible fetch-block conflict is charged");
    assert_eq!(cost("_pair"), Some(one));
    assert_eq!(cost("_long"), Some(one));
}
