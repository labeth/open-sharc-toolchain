// SPDX-License-Identifier: GPL-3.0-or-later
//! Versioning guards (`.wcet.guards`, src/guards.rs) on hand-written code shaped like sharc-cc's
//! versioned copy: an alias test (`dst - src == 1` sends the copy to the fallback), a fast loop,
//! and a slow fallback loop. A discharged guard drops the test's edge into the fallback; the
//! bound must still cover the simulator's cycles on the inputs the annotations describe, and a
//! guard that is not discharged keeps the fallback charged (also for inputs that take it).

mod common;

use sharc_wcet::Config;

/// Calls `_g` (R4 = dst, R8 = src, R12 = 16) with the buffers `{dst}`, `{src}`, then idles.
const STUB: &str = r#"
    .section .data;
    .global _a, _b;
_a: .space 40;
_b: .space 40;
    .section .text;
    .global _start;
_start:
    M5 = 0; M6 = 1; M7 = -1; M13 = 0; M14 = 1; M15 = -1;
    L0 = 0; L1 = 0; L2 = 0; L3 = 0; L4 = 0; L5 = 0; L6 = 0; L7 = 0;
    L8 = 0; L9 = 0; L10 = 0; L11 = 0; L12 = 0; L13 = 0; L14 = 0; L15 = 0;
    I7 = __stack_end;
    MODIFY(I7, -17);
    I6 = I7;
    R4 = {dst};
    R8 = {src};
    R12 = 16;
    CJUMP _g (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
.Lh:
    IDLE;
    JUMP .Lh;
"#;

/// The versioned copy; its guard 1 (kind `{kind}`) has the test block `.Lt`..`.Lte` and the
/// fallback `.Lfb`.
const COPY: &str = r#"
    .section .text;
    .global _g;
_g:
    I4 = R4;
    I0 = R8;
.Lt:
    R0 = I0;
    R1 = I4;
    R1 = R1 - R0;
    R2 = 1;
    COMP(R1, R2);
    IF EQ JUMP .Lfb;
.Lte:
    LCNTR = R12, DO .Lf UNTIL LCE;
        R0 = DM(I0, M6);
.Lf:    DM(I4, M6) = R0;
    JUMP .Ldone;
.Lfb:
    LCNTR = R12, DO .Ls UNTIL LCE;
        R0 = DM(I0, M6);
        NOP; NOP; NOP; NOP; NOP; NOP;
.Ls:    DM(I4, M6) = R0;
.Ldone:
    I12 = DM(-1, I6);
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
    .section .wcet.guards, "", nw32;
    .word .Lfb, 0, 0x1, {kind};
    .word .Lt, .Lte, 0x1000001, {kind};
"#;

/// Guard kinds of `.wcet.guards` word 3.
const DISJOINT: u32 = 2;
const RANGE: u32 = 3;

/// The image: the copy with guard kind `kind`, called on (`dst`, `src`).
fn image(kind: u32, (dst, src): (&str, &str)) -> sharc_obj::Object {
    let copy = COPY.replace("{kind}", &kind.to_string());
    let stub = STUB.replace("{dst}", dst).replace("{src}", src);
    let mut inputs = vec![];
    for (name, text) in [("g.s", copy.as_str()), ("stub.s", stub.as_str())] {
        let (obj, d) = sharc_as::assemble_str(name, text, &sharc_as::Options::default());
        let obj = obj.unwrap_or_else(|| panic!("{name}: {}", d.errors.join("\n")));
        inputs.push(sharc_ld::Input {
            name: name.into(),
            obj,
        });
    }
    let mem = sharc_ld::memory::MemoryMap::parse(include_str!("../../sharc-ld/mem/adsp21469.mem"))
        .unwrap();
    sharc_ld::link(&inputs, &mem, &sharc_ld::Options::default())
        .unwrap()
        .exe
}

/// Two distinct objects (dst, src), or pointers the analysis knows nothing of (one object
/// exactly would decide the test by itself: `dst - src` is then known).
const DISTINCT: &str = "  arg 0 = obj internal\n  arg 1 = obj internal\n";
const UNKNOWN: &str = "  unknown internal\n";

/// Bound (checked against the simulator) and the guard report of a case: `lines` are the
/// entry's extra annotation lines, `global` lines outside it.
fn run(name: &str, exe: &sharc_obj::Object, (lines, global): (&str, &str)) -> (u64, Vec<String>) {
    let mut s = common::load(exe);
    let calls = common::measure_calls(
        &mut s,
        (common::sym(exe, "_start"), common::sym(exe, "_g")),
        1_000_000,
    );
    let ann = format!("{global}entry _g\n{lines}  arg 2 = 16\nend\n");
    let r = common::bound(exe, ("_g", &ann), &Config::default());
    (common::check(name, &r, &calls).0, r.guards)
}

// TRLC-LINKS: REQ-TC-114
#[test]
fn disjoint_guard_of_distinct_objects_drops_the_fallback() {
    let exe = image(DISJOINT, ("_a", "_b"));
    let (fast, g) = run("disjoint, distinct objects", &exe, (DISTINCT, ""));
    assert_eq!(g.len(), 1, "{g:?}");
    assert!(
        g[0].contains("disjoint") && g[0].contains("distinct objects"),
        "{g:?}"
    );
    let (both, g) = run("disjoint, unknown pointers", &exe, (UNKNOWN, ""));
    assert!(g[0].contains("kept"), "{g:?}");
    // the fallback's six NOPs a word (less the fast loop's short-loop cycles)
    assert!(fast + 5 * 16 <= both, "fallback dropped: {fast} vs {both}");
}

// TRLC-LINKS: REQ-TC-114
#[test]
fn other_guard_kinds_need_an_assumption() {
    let exe = image(RANGE, ("_a", "_b"));
    let (kept, g) = run("range, no assumption", &exe, (DISTINCT, ""));
    assert!(g[0].contains("range") && g[0].contains("kept"), "{g:?}");
    for line in ["guard _g#1\n", "guard _g#*\n"] {
        let (assumed, g) = run(line.trim(), &exe, (DISTINCT, line));
        assert!(g[0].contains("assumed"), "{g:?}");
        assert!(assumed < kept, "{line}: {assumed} vs {kept}");
    }
    // another guard number of the function: nothing assumed
    let (other, _) = run("guard _g#2", &exe, (DISTINCT, "guard _g#2\n"));
    assert_eq!(other, kept);
}

// TRLC-LINKS: REQ-TC-114
#[test]
fn kept_guard_covers_the_fallback_run() {
    // dst = src + 1 in one object: the test sends the copy to the fallback
    let exe = image(DISJOINT, ("_a + 1", "_a"));
    let (_, g) = run("disjoint, overlapping run", &exe, (UNKNOWN, ""));
    assert!(g[0].contains("kept"), "{g:?}");
}

// TRLC-LINKS: REQ-TC-114
#[test]
fn malformed_guard_section_is_refused() {
    let exe = image(DISJOINT, ("_a", "_b"));
    let mut bad = exe.clone();
    let k = bad.section_index(".wcet.guards").unwrap();
    // the test block record dropped: a guard without tests
    bad.sections[k].data.truncate(4);
    assert!(sharc_wcet::image::Image::from_object(&bad).is_err());
    let mut kind = exe;
    kind.sections[k].data[3] = 9;
    assert!(sharc_wcet::image::Image::from_object(&kind).is_err());
}
