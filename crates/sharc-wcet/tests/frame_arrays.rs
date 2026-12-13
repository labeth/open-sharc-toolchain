// SPDX-License-Identifier: GPL-3.0-or-later
//! Soundness and precision of stores into stack arrays filled by hardware counter loops, with
//! spill slots on either side of the arrays (sharc-cc's hot-first frame layout puts the hot
//! spill slots above the address-taken arrays, docs/abi.md "Stack and frames"):
//! - the pointer walk is bounded by the loop count, so the fill stores clobber only the
//!   array and the loop counts kept in the spill slots stay known (a bound, not UNBOUNDED);
//! - a walk whose step changes between iterations is not taken as one: no bound is claimed
//!   from the slot it overwrites;
//! - a run_node-like C function compiled at -O2 (frame > 31 words: spill slots above its
//!   pointer arrays) is bounded without loop annotations.
//!
//! Every call's measured cycles must stay within the static bound.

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

/// Frame of 20 words: loop counts spilled at I6 - 2 (above the arrays) and I6 - 19 (below),
/// arrays at I6 - 12 .. I6 - 9 and I6 - 17 .. I6 - 14.
const PROLOGUE: &str =
    "    MODIFY(I7, -20);\n    R0 = 3;\n    DM(-2, I6) = R0;\n    R0 = 5;\n    DM(-19, I6) = R0;\n";

/// The loops that read the spilled counts back.
const COUNTED: &str =
    "    R0 = DM(-2, I6);\n    LCNTR = R0, DO .Lup UNTIL LCE;\n    R5 = R5 + 1;\n\
     .Lup: R6 = R6 + 1;\n    R0 = DM(-19, I6);\n    LCNTR = R0, DO .Ldn UNTIL LCE;\n\
     R5 = R5 - 1;\n.Ldn: R6 = R6 - 1;\n";

const EPILOGUE: &str = "    I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n";

/// (bound, measured) of `_f` with `body` between the prologue and the counted loops.
fn run(name: &str, body: &str) -> (Option<u64>, u64) {
    let asm =
        format!("    .section .text;\n    .global _f;\n_f:\n{PROLOGUE}{body}{COUNTED}{EPILOGUE}");
    let exe = common::link_asm(&[("f.s", &asm), ("stub.s", STUB)]);
    let mut s = common::load(&exe);
    let calls = common::measure_calls(
        &mut s,
        (common::sym(&exe, "_start"), common::sym(&exe, "_f")),
        1_000_000,
    );
    let r = common::bound(&exe, ("_f", "entry _f\nend\n"), &Config::default());
    let m = *calls.iter().max().expect("never called");
    eprintln!("{name}: bound {:?}, measured {m}", r.wcet);
    if let Some(b) = r.wcet {
        assert!(b >= m, "{name}: measured {m} > bound {b}");
    }
    (r.wcet, m)
}

// TRLC-LINKS: REQ-TC-116
#[test]
fn array_walks_keep_spill_slots_on_both_sides() {
    // ascending walk with an immediate step, descending walk with an M register step
    let body = "    I1 = MODIFY(I6, -12);\n    R2 = 4;\n    LCNTR = 4, DO .Lfa UNTIL LCE;\n\
                R3 = R2 + 1;\n    R2 = R2 - 1;\n.Lfa: DM(I1, 1) = R3;\n\
                M1 = -1;\n    I2 = MODIFY(I6, -14);\n    LCNTR = 4, DO .Lfb UNTIL LCE;\n\
                .Lfb: DM(I2, M1) = R2;\n";
    let (b, _) = run("walks", body);
    assert!(b.is_some(), "the spilled loop counts were lost");
}

// TRLC-LINKS: REQ-TC-116
#[test]
fn walk_with_two_steps_per_iteration() {
    // two post-modifies per iteration (step 2): 4 iterations write I6 - 17 .. I6 - 10,
    // between the count slots
    let body = "    I1 = MODIFY(I6, -17);\n    LCNTR = 4, DO .Lw UNTIL LCE;\n    DM(I1, 1) = R2;\n\
                .Lw: DM(I1, 1) = R3;\n";
    let (b, _) = run("two steps", body);
    assert!(b.is_some(), "the spilled loop counts were lost");
}

// TRLC-LINKS: REQ-TC-116
#[test]
fn step_changing_between_iterations_is_not_a_walk() {
    // steps 1, 2, 2, ...: I6 - 13, -12, -10, -8, -6, -4 and, in the 7th iteration, the
    // count slot I6 - 2 (40 iterations of the first counted loop instead of 3)
    let body =
        "    M1 = 1;\n    R2 = 40;\n    I1 = MODIFY(I6, -13);\n    LCNTR = 7, DO .Ls UNTIL LCE;\n\
                DM(I1, M1) = R2;\n.Ls: M1 = 2;\n";
    let (b, m) = run("changing step", body);
    // the count slot is overwritten in the run: any bound claimed covers the 40 iterations
    assert!(
        m > 80,
        "the test should overwrite the count slot ({m} cycles)"
    );
    if let Some(b) = b {
        assert!(b >= m);
    }
}

// TRLC-LINKS: REQ-TC-338
/// Slot filling's frame streams (DESIGN (a) A.5 WS-1): a circular buffer over the arrays
/// (`B1 = I1` with I1 stack-relative also sets I1, PGR 6-23; L1 = 4) is walked 9 times by a
/// post-modify store: the stores stay in `[B, B + L)`, so the spilled counts on both sides
/// stay known.
#[test]
fn circular_stream_in_the_frame_keeps_spill_slots() {
    let body = "    I1 = MODIFY(I6, -17);\n    B1 = I1;\n    L1 = 4;\n\
                LCNTR = 9, DO .Lc UNTIL LCE;\n.Lc: DM(I1, M6) = R2;\n    L1 = 0;\n";
    let (b, _) = run("circular stream", body);
    assert!(b.is_some(), "the spilled loop counts were lost");
}

// TRLC-LINKS: REQ-TC-338
/// Index windows (sharc-cc window.rs): `I3 = MODIFY(I6, -10)` and a store `DM(-5, I3)` hit
/// an array word, so the counts stay known; a store `DM(8, I3)` is the count slot I6 - 2
/// and its new count (40) is what the bound must cover.
#[test]
fn index_window_stores_are_frame_stores() {
    let near = "    I3 = MODIFY(I6, -10);\n    R2 = 7;\n    DM(-5, I3) = R2;\n";
    let (b, _) = run("window store", near);
    assert!(b.is_some(), "the spilled loop counts were lost");
    let over = "    I3 = MODIFY(I6, -10);\n    R2 = 40;\n    DM(8, I3) = R2;\n";
    let (b, m) = run("window store over a count", over);
    assert!(
        m > 80,
        "the test should overwrite the count slot ({m} cycles)"
    );
    if let Some(b) = b {
        assert!(b >= m);
    }
}

const RUN_NODE: &str = r#"
typedef void (*proc_t)(float **ins, float **outs, int n);
typedef struct { unsigned n_in, n_out; proc_t process; } cls_t;
typedef struct { const cls_t *cls; unsigned char in[4]; float p[12]; } node_t;
float g_buf[8][32];
float tmp_out[4][32];
void copy(float **ins, float **outs, int n) {
    for (int i = 0; i < n; i++) outs[0][i] = ins[0][i];
}
const cls_t cls2 = {2, 2, copy};
node_t nodes[2] = {{&cls2, {1, 2, 0, 0}, {0.5f}}, {&cls2, {3, 4, 0, 0}, {1.0f}}};

void run_node(node_t *nd) {
    const cls_t *c = nd->cls;
    float *ins[4], *outs[4], *tins[4];
    float hist[16];
    unsigned i, k, nin = c->n_in, nout = c->n_out;
    float a0 = nd->p[0], a1 = nd->p[1], a2 = nd->p[2], a3 = nd->p[3], a4 = nd->p[4], a5 = nd->p[5];
    float a6 = nd->p[6], a7 = nd->p[7], a8 = nd->p[8], a9 = nd->p[9], a10 = nd->p[10], a11 = nd->p[11];
    for (i = 0; i < nin; i++)
        ins[i] = g_buf[nd->in[i]];
    for (k = 0; k < nout; k++)
        outs[k] = tmp_out[k];
    for (k = 0; k < nin; k++)
        tins[k] = tmp_out[3 - k];
    for (k = 0; k < 16; k++)
        hist[k] = (float)k * a11;
    c->process(ins, outs, 32);
    c->process(tins, outs, 32);
    for (k = 0; k < nout; k++)
        for (i = 0; i < 32; i++)
            g_buf[5 + k][i] = outs[k][i] * a0 + ins[k < nin ? k : nin - 1][i] * a1 + a2 * a3
                - a4 * a5 + hist[i & 15] * (a6 + a7 * a8) - a9 * a10;
}

void bench_init(void) {}
void bench_run(void) { run_node(&nodes[0]); run_node(&nodes[1]); }
"#;

const MAIN: &str = "void bench_init(void);\nvoid bench_run(void);\n\
                    int main(void) { bench_init(); bench_run(); return 7; }\n";

const RT: &str = include_str!("../annot/libsharc-rt.wcet");

/// The (lowest) frame offsets of the address-taken arrays (`Ix = MODIFY(I6, -k)`) and of the
/// words stored at a constant offset from I6, in `asm` of one function.
fn frame_words(asm: &str) -> (Vec<i64>, Vec<i64>) {
    let num = |s: &str| s.trim().parse::<i64>().ok();
    let arrays = asm
        .lines()
        .filter_map(|l| l.split_once("= MODIFY(I6, ")?.1.strip_suffix(");"))
        .filter_map(num)
        .collect();
    let slots = asm
        .lines()
        .filter_map(|l| l.split_once("DM(")?.1.split_once(", I6) ="))
        .filter_map(|(o, _)| num(o))
        .collect();
    (arrays, slots)
}

// TRLC-LINKS: REQ-TC-116
#[test]
fn run_node_spills_above_arrays() {
    let o = sharc_cc::driver::Opts::default();
    let mut objs = vec![];
    for (n, s) in [("rn.c", RUN_NODE), ("main.c", MAIN)] {
        let asm = sharc_cc::driver::to_asm(s, n, &o).unwrap();
        if n == "rn.c" {
            let f = asm.split("_run_node:").nth(1).expect("_run_node");
            let f = f.split("\n_bench_init:").next().unwrap_or(f);
            let (arrays, slots) = frame_words(f);
            let top_array = arrays.iter().max().expect("no address-taken array");
            assert!(
                slots.iter().any(|s| s > top_array),
                "no spill slot above the arrays: {arrays:?} {slots:?}\n{f}"
            );
        }
        objs.push((
            n.to_string(),
            sharc_cc::driver::assemble(&asm, n, &o).unwrap(),
        ));
    }
    let exe = sharc_cc::driver::link(objs, &o).unwrap().exe;
    let mut s = common::load(&exe);
    let f = common::sym(&exe, "_run_node");
    let calls = common::measure_calls(&mut s, (common::sym(&exe, "_start"), f), 50_000_000);
    let ann = format!(
        "{RT}\nentry _run_node\n  obj nd = internal\n  obj cls = internal\n  arg 0 = nd\n\
         mem nd = cls\n  mem cls = 2\n  mem cls+1 = 2\n  icall _run_node.* = _copy\nend\n"
    );
    let r = common::bound(&exe, ("_run_node", &ann), &Config::default());
    common::check("run_node -O2", &r, &calls);
}
