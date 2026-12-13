// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Cross-check of `sir::arith` against the `sharc` simulator, one instruction at a time:
//! each probe loads operands, executes one computation and compares the 40-bit result.

mod simrun;
use sir::arith::{self, FMode, Round};

/// Runs `code` (which reads R0/R1 and writes R2) with the given 32-bit inputs; returns the
/// 40-bit R2.
fn probe(code: &str, x: u32, y: u32) -> u64 {
    let asm = format!(
        "    .section .text;\n    .global probe;\nprobe:\n    R0 = R4;\n    R1 = R8;\n{}\n    R0 = R2;\n    I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n",
        code
    );
    let l = simrun::build(&asm, "probe").unwrap_or_else(|e| panic!("{}\n{}", e, asm));
    let (_, _, _, s) = simrun::run(&l, &[x, y, 0], 0).unwrap();
    s.r40(0, 2)
}

/// `RND Fx` of an extended (40-bit) value (docs/open-questions.md, compiler item 1).
// TRLC-LINKS: REQ-TC-050
#[test]
fn rnd_of_extended_value() {
    for &x in &[0x3a83_126fu32, 0x7FFF_FFC1, 0x0123_4567] {
        let f = arith::ffloat(x as i32, 0, Round::Nearest);
        let r = arith::frnd(f, Round::Nearest);
        assert_eq!(
            probe("    F2 = FLOAT R0;\n    F2 = RND F2;", x, 0),
            r,
            "FLOAT+RND {:#x}",
            x
        );
    }
}

// TRLC-LINKS: REQ-TC-050
#[test]
fn float_conversion_and_rounding() {
    let m = FMode::ABI;
    for &x in &[
        0x3a83_126fu32,
        0x7FFF_FFC1,
        0x0123_4567,
        1,
        0x8000_0001,
        0xFFFF_FFFF,
    ] {
        let f = arith::ffloat(x as i32, 0, Round::Nearest);
        assert_eq!(probe("    F2 = FLOAT R0;", x, 0), f, "FLOAT {:#x}", x);
        let fb = arith::ffloat(x as i32, 1, Round::Nearest);
        assert_eq!(
            probe("    R1 = 1;\n    F2 = FLOAT R0 BY R1;", x, 0),
            fb,
            "FLOAT BY {:#x}",
            x
        );
    }
    for &(a, b) in &[(1.5f32, 2.25f32), (1e30, -3e-10), (3.0, 7.0)] {
        let (x, y) = (a.to_bits(), b.to_bits());
        let w = arith::fadd(arith::f32_to_40(x), arith::f32_to_40(y), m);
        assert_eq!(probe("    F2 = F0 + F1;", x, y), w, "{} + {}", a, b);
    }
}

/// `RECIPS` seeds and the fast-division sequence (`div.fast`, PGR 11-41) against the
/// simulator for every 7-bit seed index, several exponents and the special operands.
// TRLC-LINKS: REQ-TC-050
#[test]
fn recips_and_fast_division() {
    let m = FMode::ABI;
    let mut ds: Vec<u32> = Vec::new();
    for idx in 0..128u32 {
        for e in [1u32, 60, 127, 200, 252, 253, 254] {
            ds.push(e << 23 | idx << 16 | (idx * 0x1F3) & 0xFFFF);
            ds.push(0x8000_0000 | e << 23 | idx << 16);
        }
    }
    ds.extend([
        0,
        0x8000_0000,
        0x7F80_0000,
        0xFF80_0000,
        0x7FC0_0000,
        1,
        0x0080_0000,
    ]);
    let ns: Vec<u32> = ds
        .iter()
        .enumerate()
        .map(|(k, d)| d.rotate_left(k as u32 % 7) ^ 0x3F80_0000)
        .collect();
    let words = |v: &[u32]| {
        v.iter()
            .map(|x| format!("    .word 0x{:X};\n", x))
            .collect::<String>()
    };
    let n = ds.len();
    let asm = format!(
        "    .section .data;\n_d:\n{}_n:\n{}_r:\n    .space {n};\n_q:\n    .space {n};\n    .section .text;\n    .global probe;\nprobe:\n    I0 = _d;\n    I1 = _n;\n    I2 = _r;\n    I3 = _q;\n    R11 = 0x40000000;\n    LCNTR = {n}, DO .e UNTIL LCE;\n    R12 = DM(I0, M6);\n    R0 = DM(I1, M6);\n    F0 = RECIPS F12, F7 = F0;\n    DM(I2, M6) = R0;\n    F12 = F0 * F12;\n    F7 = F0 * F7, F0 = F11 - F12;\n    F12 = F0 * F12;\n    F7 = F0 * F7, F0 = F11 - F12;\n    F0 = F0 * F7;\n.e: DM(I3, M6) = R0;\n    I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n",
        words(&ds),
        words(&ns)
    );
    let l = simrun::build(&asm, "probe").unwrap_or_else(|e| panic!("{}", e));
    let (_, _, _, s) = simrun::run(&l, &[0, 0, 0], 0).unwrap();
    let (ra, qa) = (l.sym("_r"), l.sym("_q"));
    for k in 0..n {
        let (d, x) = (arith::f32_to_40(ds[k]), arith::f32_to_40(ns[k]));
        let want_r = arith::f40_to_32(arith::frecips(d, m.boundary));
        let want_q = arith::f40_to_32(arith::fdiv_fast(x, d, m));
        let r = s.read_dm32(ra + k as u32).unwrap();
        let q = s.read_dm32(qa + k as u32).unwrap();
        assert_eq!(r, want_r, "RECIPS {:08X}", ds[k]);
        assert_eq!(q, want_q, "{:08X} / {:08X}", ns[k], ds[k]);
    }
}

/// Special operands: signed zeros, denormals, one, -1.5, extremes, infinities, NaN, the
/// smallest normals and 3.
const VALS: [u32; 14] = [
    0,
    0x8000_0000,
    0x0011_E8D2,
    0x8011_E8D2,
    0x3F80_0000,
    0xBFC0_0000,
    0x7F7F_FFFF,
    0xFF7F_FFFF,
    0x7F80_0000,
    0xFF80_0000,
    0x7FC0_0000,
    0x0080_0000,
    0x0080_0001,
    0x4040_0000,
];

/// The `sir::arith` model of one float operation.
type F = fn(u64, u64, FMode) -> u64;

/// The float operations with their assembly and their `sir::arith` models.
// TRLC-LINKS: REQ-TC-050
fn special_ops() -> Vec<(&'static str, F)> {
    vec![
        ("F2 = F0 + F1", |x, y, m| arith::fadd(x, y, m)),
        ("F2 = F0 - F1", |x, y, m| arith::fsub(x, y, m)),
        ("F2 = F0 * F1", |x, y, m| arith::fmul(x, y, m)),
        ("F2 = ABS F0", |x, _, m| arith::fabs(x, m.boundary)),
        ("F2 = -F0", |x, _, m| arith::fneg(x, m.boundary)),
        ("F2 = PASS F0", |x, _, m| arith::fpass(x, m.boundary)),
        ("F2 = MIN(F0, F1)", |x, y, m| arith::fmin(x, y, m.boundary)),
        ("F2 = MAX(F0, F1)", |x, y, m| arith::fmax(x, y, m.boundary)),
        ("F2 = F0 COPYSIGN F1", |x, y, m| {
            arith::fcopysign(x, y, m.boundary)
        }),
        ("F2 = CLIP F0 BY F1", |x, y, m| {
            let b = m.boundary;
            let ay = arith::fabs(y, b);
            match arith::fcmp(arith::fabs(x, b), ay, b) {
                None => arith::NAN40,
                Some(std::cmp::Ordering::Less) => arith::fpass(x, b),
                _ => arith::fcopysign(ay, x, b),
            }
        }),
    ]
}

/// Every pair of [`VALS`] as assembly data words.
// TRLC-LINKS: REQ-TC-050
fn pair_data() -> String {
    let mut data = String::new();
    for (x, y) in VALS.iter().flat_map(|x| VALS.iter().map(move |y| (x, y))) {
        data += &format!("    .word 0x{:X};\n    .word 0x{:X};\n", x, y);
    }
    data
}

/// Runs operation `code` on every pair of `data` in the simulator; the pairs whose result
/// differs from the model `f`.
// TRLC-LINKS: REQ-TC-050
fn op_mismatches(code: &str, f: F, data: &str) -> Vec<String> {
    let m = FMode::ABI;
    let n = VALS.len();
    let asm = format!(
        "    .section .data;\n_in:\n{data}_out:\n    .space {nn};\n    .section .text;\n    .global probe;\nprobe:\n    I0 = _in;\n    I1 = _out;\n    LCNTR = {nn}, DO .e UNTIL LCE;\n    R0 = DM(I0, M6);\n    R1 = DM(I0, M6);\n    {code};\n.e: DM(I1, M6) = R2;\n    I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n",
        nn = n * n
    );
    let l = simrun::build(&asm, "probe").unwrap_or_else(|e| panic!("{}", e));
    let (_, _, _, s) = simrun::run(&l, &[0, 0, 0], 0).unwrap();
    let o = l.sym("_out");
    let mut bad = Vec::new();
    let pairs = VALS.iter().enumerate().flat_map(|(i, x)| {
        VALS.iter()
            .enumerate()
            .map(move |(j, y)| (i * n + j, *x, *y))
    });
    for (k, x, y) in pairs {
        let got = s.read_dm32(o + k as u32).unwrap();
        let want = arith::f40_to_32(f(arith::f32_to_40(x), arith::f32_to_40(y), m));
        if got != want {
            bad.push(format!(
                "{:08X}, {:08X}: sim {:08X} arith {:08X}",
                x, y, got, want
            ));
        }
    }
    bad
}

/// Float ALU and multiplier operations on special operands (signed zeros, denormals, infinity,
/// NaN, extremes) against the simulator, every pair, one batch program per operation.
// TRLC-LINKS: REQ-TC-050
#[test]
fn float_specials_against_simulator() {
    let data = pair_data();
    for (code, f) in special_ops() {
        let bad = op_mismatches(code, f, &data);
        assert!(bad.is_empty(), "{}:\n{}", code, bad.join("\n"));
    }
}
