//! Soundness against the simulator for hand-written code exercising the timing rules one at a
//! time: DAG and multiplier stalls, PM-bus conflicts and the instruction cache in loops,
//! short counter loops, nested loops, delayed and non-delayed branches, PC-stack calls,
//! arithmetic loops (annotated) and induction loops.

mod common;

use sharc_wcet::Config;

/// Calls `_f` once with R4 = arg0 through the ABI call sequence, then idles.
const STUB: &str = r#"
    .section .text;
    .global _start;
_start:
    M5 = 0; M6 = 1; M7 = -1; M13 = 0; M14 = 1; M15 = -1;
    L0 = 0; L1 = 0; L2 = 0; L3 = 0; L4 = 0; L5 = 0; L6 = 0; L7 = 0;
    L8 = 0; L9 = 0; L10 = 0; L11 = 0; L12 = 0; L13 = 0; L14 = 0; L15 = 0;
    BIT SET MODE1 0x1000000;
    NOP;
    I7 = __stack_end;
    MODIFY(I7, -17);
    I6 = I7;
    R4 = 32;
    CJUMP _f (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
    CJUMP _f (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
.Lh:
    IDLE;
    JUMP .Lh;
"#;

fn link(asm: &str) -> sharc_obj::Object {
    let mut inputs = vec![];
    for (name, text) in [("f.s", asm), ("stub.s", STUB)] {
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

fn run(name: &str, body: &str, ann: &str) -> (u64, u64) {
    let asm = format!(
        "    .section .data;\n_buf: .space 64;\n    .section .pmdata;\n_pbuf: .space 64;\n\
         .section .text;\n    .global _f;\n_f:\n{body}\n\
         I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n"
    );
    let exe = link(&asm);
    let mut s = common::load(&exe);
    let calls = common::measure_calls(
        &mut s,
        (common::sym(&exe, "_start"), common::sym(&exe, "_f")),
        10_000_000,
    );
    let ann = format!("entry _f\n  arg 0 = 32\n{ann}\nend\n");
    let r = common::bound(&exe, ("_f", &ann), &Config::default());
    common::check(name, &r, &calls)
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn dag_and_multiplier_stalls() {
    run(
        "dag stalls",
        "    I0 = _buf; R0 = DM(I0, M6); M0 = 2; R1 = DM(I0, M0); R1 = R1 + 1;\n\
         I1 = _buf; R2 = R2 + 1; R3 = DM(I1, M6);\n\
         F0 = F1 + F2, F3 = F1 - F2; F4 = F0 * F3; R5 = R4 + 1;\n\
         F6 = F4 * F4; R7 = FIX F6;",
        "",
    );
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn pm_conflict_cache_in_loop() {
    run(
        "pm conflict loop",
        "    I8 = _pbuf; I0 = _buf;\n\
         LCNTR = 40, DO .Le UNTIL LCE;\n\
         R0 = PM(I8, M14);\n\
         R1 = R1 + R0;\n\
         .Le: DM(I0, M6) = R1;",
        "",
    );
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn dual_move_same_block() {
    run(
        "dual move",
        "    I8 = _pbuf; I0 = _buf; I1 = _buf;\n\
         LCNTR = 16, DO .Le UNTIL LCE;\n\
         F12 = F0 * F4, F8 = F8 + F12, R1 = DM(I0, M6), R4 = PM(I8, M14);\n\
         .Le: F12 = F0 * F4, F8 = F8 + F12, R1 = DM(I1, M6), R4 = PM(I8, M14);",
        "",
    );
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn short_loops() {
    run(
        "short loops",
        "    R0 = 0;\n\
         LCNTR = 3, DO .L1 UNTIL LCE;\n\
         .L1: R0 = R0 + 1;\n\
         LCNTR = 1, DO .L2 UNTIL LCE;\n\
         R0 = R0 + 1;\n\
         .L2: R0 = R0 + 1;\n\
         LCNTR = 5, DO .L4 UNTIL LCE;\n\
         R0 = R0 + 1; R0 = R0 + 1; R0 = R0 + 1;\n\
         .L4: R0 = R0 + 1;",
        "",
    );
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn nested_loops_from_argument() {
    run(
        "nested",
        "    R8 = R4 - 1; I0 = _buf;\n\
         LCNTR = R4, DO .Lo UNTIL LCE;\n\
         LCNTR = 7, DO .Li UNTIL LCE;\n\
         R0 = DM(I0, M5); R0 = R0 + 1;\n\
         .Li: DM(I0, M5) = R0;\n\
         .Lo: NOP;",
        "",
    );
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn branches_and_induction() {
    run(
        "branches",
        "    R0 = 0; R1 = 10;\n\
         .Lt: R0 = R0 + 1;\n\
         COMP(R0, R1);\n\
         IF LT JUMP .Lt;\n\
         R2 = 20;\n\
         .Lu: R2 = R2 - 1;\n\
         IF NE JUMP .Lu (DB);\n\
         NOP; NOP;\n\
         R3 = PASS R0;\n\
         IF EQ JUMP .Lx;\n\
         R3 = R3 + 1;\n\
         .Lx: NOP;",
        "",
    );
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn pc_stack_calls() {
    run(
        "calls",
        "    CALL .Lg;\n    CALL .Lg (DB);\n    NOP; NOP;\n    JUMP .Ld;\n\
         .Lg: R0 = R0 + 1;\n    RTS;\n.Ld: NOP;",
        "",
    );
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-112
#[test]
fn arithmetic_loop_annotated() {
    run(
        "arith loop",
        "    R0 = 12;\n\
         DO .La UNTIL EQ;\n\
         NOP;\n NOP;\n\
         .La: R0 = R0 - 1;",
        "  loop _f+1 = 14",
    );
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-112
#[test]
fn compiler_loop_bound_section() {
    // the bound of the arithmetic loop as sharc-cc emits it for `#pragma loop_count`:
    // .wcet.loops entries (header address, max, min); the header is DO + 1
    run(
        "wcet.loops",
        "    R0 = 12;\n\
         .Ld: DO .La UNTIL EQ;\n\
         NOP;\n NOP;\n\
         .La: R0 = R0 - 1;\n\
         .section .wcet.loops, \"\", nw32;\n\
         .word .Ld + 1, 14, 0;\n\
         .section .text;",
        "",
    );
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-112
/// `total SYM#K = N in ROOT`: a callee's loop bounded by its iterations summed over all
/// calls during one call of the root, instead of per call.
#[test]
fn total_iterations_over_calls() {
    let asm = "    .section .data;\n_buf: .space 64;\n\
         .section .text;\n    .global _f;\n_f:\n\
         I0 = _buf; R1 = 7; R8 = R4 AND R1;\n\
         CALL _g;\n    CALL _g;\n    CALL _g;\n\
         I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n\
         .global _g;\n_g:\n\
         R8 = PASS R8;\n    IF EQ JUMP .Lgx;\n\
         LCNTR = R8, DO .Lg UNTIL LCE;\n\
         R0 = DM(I0, M5); R0 = R0 + 1;\n\
         .Lg: DM(I0, M5) = R0;\n\
         .Lgx: RTS;\n";
    let exe = link(asm);
    let mut s = common::load(&exe);
    let calls = common::measure_calls(
        &mut s,
        (common::sym(&exe, "_start"), common::sym(&exe, "_f")),
        10_000_000,
    );
    let per_call = "entry _f\n  arg 0 = 0..32\n  loop _g#* = 7\nend\n";
    let r = common::bound(&exe, ("_f", per_call), &Config::default());
    let (b0, _) = common::check("per call", &r, &calls);
    let summed = "entry _f\n  arg 0 = 0..32\n  loop _g#* = 7\n  total _g#1 = 4 in _f\nend\n";
    let r = common::bound(&exe, ("_f", summed), &Config::default());
    let (b1, _) = common::check("summed", &r, &calls);
    assert!(b1 < b0, "total over calls tightens the bound: {b1} vs {b0}");
    // another root: the fact does not apply
    let other = "entry _f\n  arg 0 = 0..32\n  loop _g#* = 7\n  total _g#1 = 4 in _g\nend\n";
    let r = common::bound(&exe, ("_f", other), &Config::default());
    assert_eq!(r.wcet, Some(b0));
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-112
/// `calls SYM = N in ROOT`: a function called on some iterations of a loop, bounded by its
/// number of calls per call of the root instead of once per iteration.
#[test]
fn call_count_per_root() {
    let asm = "    .section .data;\n_buf: .space 64;\n\
         .section .text;\n    .global _f;\n_f:\n\
         I0 = _buf; R1 = 3; R2 = 8;\n\
         .Ll: R3 = R2 AND R1;\n    IF NE JUMP .Ls;\n\
         R8 = 5;\n    CALL _g;\n\
         .Ls: R2 = R2 - 1;\n    IF NE JUMP .Ll;\n\
         I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n\
         .global _g;\n_g:\n\
         R8 = PASS R8;\n    IF EQ JUMP .Lgx;\n\
         LCNTR = R8, DO .Lg UNTIL LCE;\n\
         R0 = DM(I0, M5); R0 = R0 + 1;\n\
         .Lg: DM(I0, M5) = R0;\n\
         .Lgx: RTS;\n";
    let exe = link(asm);
    let mut s = common::load(&exe);
    let calls = common::measure_calls(
        &mut s,
        (common::sym(&exe, "_start"), common::sym(&exe, "_f")),
        10_000_000,
    );
    let plain = "entry _f\n  loop _f#1 = 8\nend\n";
    let r = common::bound(&exe, ("_f", plain), &Config::default());
    let (b0, _) = common::check("per iteration", &r, &calls);
    // _g runs for R2 = 8 and 4 only
    let counted = "entry _f\n  loop _f#1 = 8\n  calls _g = 2 in _f\nend\n";
    let r = common::bound(&exe, ("_f", counted), &Config::default());
    let (b1, _) = common::check("counted", &r, &calls);
    assert!(b1 < b0, "a call count tightens the bound: {b1} vs {b0}");
    // another root: the fact does not apply
    let other = "entry _f\n  loop _f#1 = 8\n  calls _g = 2 in _start\nend\n";
    let r = common::bound(&exe, ("_f", other), &Config::default());
    assert_eq!(r.wcet, Some(b0));
    // a function cannot be its own root
    let own = "entry _f\n  calls _g = 2 in _g\nend\n";
    let im = sharc_wcet::image::Image::from_object(&exe).unwrap();
    assert!(sharc_wcet::annot::Annotations::parse(own, &im).is_err());
}

/// A circular buffer over `_buf` of run-time length: `setup` loads B0/L0, then 40 increments
/// of the ring's words (the buffer wraps every `_len` = 7 words).
fn circ_kernel(name: &str, setup: &str) -> (u64, u64) {
    run(
        name,
        &format!(
            "{setup}\n\
             LCNTR = 40, DO .Lc UNTIL LCE;\n\
             R0 = DM(I0, M5);\n\
             R0 = R0 + 1;\n\
             .Lc: DM(I0, M6) = R0;\n\
             L0 = 0;\n\
             .section .data;\n_len: .word 7;\n_ptr: .word _buf;\n\
             .section .text;"
        ),
        "",
    )
}

// TRLC-LINKS: REQ-TC-110
/// A circular access whose length the analysis does not know stays in the object its base
/// points into (I wraps within [B, B + L), PGR 6-22): charged like the known length, not as
/// an access anywhere (DDR2 included); an unknown base stays unknown.
#[test]
fn circ_unknown_length_stays_in_object() {
    let (known, _) = circ_kernel("circ, L known", "    B0 = _buf;\n    L0 = 7;");
    let (unknown, _) = circ_kernel("circ, L from memory", "    B0 = _buf;\n    L0 = DM(_len);");
    assert_eq!(
        unknown, known,
        "unknown L: the access stays in _buf's section"
    );
    let (anywhere, _) = circ_kernel(
        "circ, B from memory",
        "    I1 = DM(_ptr);\n    B0 = I1;\n    L0 = DM(_len);",
    );
    assert!(
        anywhere > known,
        "unknown B: anywhere ({anywhere} vs {known})"
    );
}

/// DESIGN wcet item 1 repro (an application's delay-line `dl_write_block`): with
/// `-fcircbuf` the ring copy stores through `DM(I0, 1)` with B0 = the buffer and L0 = mask + 1
/// read from the delay line.
const RING_WRITE: &str = r#"
#include <stdint.h>
typedef struct { float *buf; uint32_t mask; uint32_t pos; } delayline;

void dl_write_block(delayline *d, const float *src, uint32_t n)
{
    float *b = d->buf;
    uint32_t i, mask = d->mask, pos = d->pos;
    for (i = 0; i < n; i++) {
        b[pos] = src[i];
        pos = (pos + 1u) & mask;
    }
    d->pos = pos;
}
"#;

const RING_MAIN: &str = r#"
#include <stdint.h>
typedef struct { float *buf; uint32_t mask; uint32_t pos; } delayline;
void dl_write_block(delayline *d, const float *src, uint32_t n);
static float ring[1024], in[32];
static delayline dl;
int main(void)
{
    dl.buf = ring; dl.mask = 1023; dl.pos = 1000;
    dl_write_block(&dl, in, 32);
    dl_write_block(&dl, in, 32);
    return 7;
}
"#;

// TRLC-LINKS: REQ-TC-110
/// The ring repro (bound 512 when the circular store went to the unknown region, 302 since):
/// sound against the simulator across a wrap, and no access of it is charged as unknown.
#[test]
fn circ_ring_write_repro() {
    let o = sharc_cc::driver::Opts {
        circbuf: true,
        ..Default::default()
    };
    let mut objs = vec![];
    for (n, s) in [("ring_write.c", RING_WRITE), ("main.c", RING_MAIN)] {
        let asm = sharc_cc::driver::to_asm(s, n, &o).unwrap();
        if n == "ring_write.c" {
            assert!(
                asm.contains("B0 = ") && asm.contains("L0 = R"),
                "no ring in\n{asm}"
            );
        }
        objs.push((
            n.to_string(),
            sharc_cc::driver::assemble(&asm, n, &o).unwrap(),
        ));
    }
    let exe = sharc_cc::driver::link(objs, &o).unwrap().exe;
    let mut s = common::load(&exe);
    let f = common::sym(&exe, "_dl_write_block");
    let calls = common::measure_calls(&mut s, (common::sym(&exe, "_start"), f), 10_000_000);
    let ann = "entry _dl_write_block\n  arg 0 = obj internal\n  arg 1 = obj internal\n  \
               arg 2 = 32\n  mem arg0+0 = obj internal\nend\n";
    let r = common::bound(&exe, ("_dl_write_block", ann), &Config::default());
    let (b, _) = common::check("ring write -fcircbuf", &r, &calls);
    let internal = common::bound(
        &exe,
        ("_dl_write_block", &format!("unknown internal\n{ann}")),
        &Config::default(),
    );
    assert_eq!(internal.wcet, Some(b), "an access was charged as unknown");
}
