// SPDX-License-Identifier: GPL-3.0-or-later
//! Constant streams (sharc-cc crate::cstream): a hardware loop reads one table in `.data` and
//! one in `.pmdata` through post-modify pointers, two reads per instruction (type 1), the last
//! read of an iteration stepping back to the table's start. The bound must hold, and must not
//! charge the reads as conflicts: the two tables lie in different blocks (ADR-TC-PMDATA-BLOCK)
//! and the loop is short enough for the instruction cache to hold every instruction whose
//! fetch a PM access competes with (the shared set rule, sharc_isa::icache).

mod common;

use sharc_wcet::Config;

/// Calls `_f` once through the ABI call sequence, then idles.
const STUB: &str = r#"
    .section .text;
    .global _start;
_start:
    M5 = 0; M6 = 1; M7 = -1; M13 = 0; M14 = 1; M15 = -1;
    L0 = 0; L1 = 0; L2 = 0; L3 = 0; L4 = 0; L5 = 0; L6 = 0; L7 = 0;
    L8 = 0; L9 = 0; L10 = 0; L11 = 0; L12 = 0; L13 = 0; L14 = 0; L15 = 0;
    I7 = __stack_end;
    MODIFY(I7, -17);
    I6 = I7;
    CJUMP _f (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
.Lh:
    IDLE;
    JUMP .Lh;
"#;

/// The tables: four words each.
const TABLES: &str = "    .section .data;\n    .global _tabd;\n_tabd:\n    .word 0x3F800000;\n\
    .word 0x40000000;\n    .word 0x40400000;\n    .word 0x40800000;\n\
    .section .pmdata;\n    .global _tabp;\n_tabp:\n    .word 0x3F000000;\n\
    .word 0x3E800000;\n    .word 0x3E000000;\n    .word 0x3D800000;\n";

const EPILOGUE: &str = "    I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n";

/// (bound, measured) of `_f`: 64 iterations of `body` after the stream set-up and `setup`.
fn run(name: &str, (setup, body): (&str, &str)) -> (u64, u64) {
    let asm = format!(
        "{TABLES}    .section .text;\n    .global _f;\n_f:\n    I4 = _tabd;\n    I13 = _tabp;\n\
         M4 = -3;\n    M12 = -3;\n    F1 = 0;\n{setup}    LCNTR = 64, DO .Ll UNTIL LCE;\n{body}{EPILOGUE}"
    );
    let exe = common::link_asm(&[("f.s", &asm), ("stub.s", STUB)]);
    let mut s = common::load(&exe);
    let calls = common::measure_calls(
        &mut s,
        (common::sym(&exe, "_start"), common::sym(&exe, "_f")),
        1_000_000,
    );
    let r = common::bound(&exe, ("_f", "entry _f\nend\n"), &Config::default());
    common::check(name, &r, &calls)
}

// TRLC-LINKS: REQ-TC-462, REQ-TC-330
#[test]
fn dm_and_pm_streams_pair_without_conflict_cycles() {
    let body = "    F1 = F1 + F2, R2 = DM(I4, M6), R3 = PM(I13, M14);\n\
                F1 = F1 + F3, R2 = DM(I4, M6), R3 = PM(I13, M14);\n\
                F1 = F1 + F2, R2 = DM(I4, M6), R3 = PM(I13, M14);\n\
                .Ll: F1 = F1 + F3, R2 = DM(I4, M4), R3 = PM(I13, M12);\n";
    let (b, m) = run("paired streams", ("", body));
    // A conflict charged per paired read would add 256 cycles (64 x 4).
    assert!(b <= m + 32, "bound {b} charges the streams (measured {m})");
}

// TRLC-LINKS: REQ-TC-463, REQ-TC-461, REQ-TC-464
#[test]
fn stack_stream_pairs_with_the_pm_stream() {
    // Frame stream (sharc-cc crate::fstream): five frame words read through I0 in order,
    // the last read stepping back by an immediate, a store relative to the stream position.
    let body = "    F1 = F1 + F2, R2 = DM(I0, M6), R3 = PM(I13, M14);\n\
                F1 = F1 + F3, R2 = DM(I0, M6), R3 = PM(I13, M14);\n\
                F1 = F1 + F2, R2 = DM(I0, M6), R3 = PM(I13, M14);\n\
                F1 = F1 + F3, R2 = DM(I0, M6), R3 = PM(I13, M12);\n\
                F2 = F1 * F3, DM(1, I0) = R2;\n\
                .Ll: F1 = F1 + F2, R2 = DM(I0, -4);\n";
    let (b, m) = run("stack stream", ("    I0 = MODIFY(I6, -10);\n", body));
    // A conflict charged per paired read would add 256 cycles (64 x 4). The stall of the
    // first read after `I0 = MODIFY(I6, -10)` happens once per entry, on the edge into the
    // loop (crate::edgepipe), not on every iteration (+64).
    assert!(
        b <= m + 8,
        "bound {b} charges the stack stream (measured {m})"
    );
}
