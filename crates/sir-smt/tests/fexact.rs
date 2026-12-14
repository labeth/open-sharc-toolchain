// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The sign-exact float encodings (`sir_smt::fexact`) against `sir::arith`, and obligations
//! through `sir_smt::oblige`.

use sir::arith::{self, FMode};
use sir_smt::solver::Answer;
use sir_smt::term::Op;
use sir_smt::{fexact, oblige, Ctx, T};

/// A small deterministic generator (xorshift).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as u32
    }
    /// A float pattern biased towards special values and close exponents.
    fn word(&mut self) -> u32 {
        const SPECIAL: [u32; 12] = [
            0,
            0x8000_0000,
            0x3F80_0000,
            0xBF80_0000,
            0x7F80_0000,
            0xFF80_0000,
            0x7FC0_0000,
            0xFFFF_FFFF,
            0x0080_0000,
            0x8080_0000,
            0x7F7F_FFFF,
            0x0000_0001,
        ];
        match self.next() % 5 {
            0 => SPECIAL[(self.next() % 12) as usize],
            1 => (self.next() & 0x807F_FFFF) | ((120 + self.next() % 16) << 23),
            2 => (self.next() & 0x8000_0003) | (127 << 23),
            _ => self.next(),
        }
    }
}

type Enc = fn(&mut Ctx, T, T) -> T;
type Ref = fn(u64, u64, FMode) -> u64;

/// The reference result on 32-bit words.
fn reference(op: Ref, x: u32, y: u32) -> u32 {
    arith::f40_to_32(op(arith::f32_to_40(x), arith::f32_to_40(y), FMode::ABI))
}

/// Whether term `t` contains an application of an uninterpreted function.
fn has_app(c: &Ctx, t: T) -> bool {
    matches!(c.op(t), Op::App(_)) || c.args(t).to_vec().into_iter().any(|a| has_app(c, a))
}

/// Encoding `enc` on constants: every case it decides is the reference's result, and where
/// it leaves the magnitude open the sign is the reference's and the reference is no NaN.
/// Returns how many of `n` cases were decided.
fn agree((enc, op): (Enc, Ref), n: u32, seed: u64) -> u32 {
    let mut rng = Rng(seed);
    let mut decided = 0;
    for _ in 0..n {
        let (x, y) = (rng.word(), rng.word());
        let want = reference(op, x, y);
        let mut c = Ctx::new();
        let (tx, ty) = (c.bv(x as u128, 32), c.bv(y as u128, 32));
        let r = enc(&mut c, tx, ty);
        match c.konst(r) {
            Some(k) => {
                assert_eq!(k as u32, want, "{x:08x} {y:08x}");
                decided += 1;
            }
            None => {
                assert!(has_app(&c, r));
                let s = c.bit(r, 31);
                let sign = c.konst(s).expect("the sign is decided");
                assert_eq!(sign as u32, want >> 31, "sign {x:08x} {y:08x}");
                let nan = want & 0x7F80_0000 == 0x7F80_0000 && want & 0x007F_FFFF != 0;
                assert!(!nan, "{x:08x} {y:08x}");
            }
        }
    }
    decided
}

// TRLC-LINKS: REQ-TC-795
#[test]
fn encodings_agree_with_the_reference() {
    assert!(agree((fexact::fadd32, arith::fadd), 20000, 0x9E37_79B9) > 2000);
    assert!(agree((fexact::fsub32, arith::fsub), 20000, 0x1234_5678_9ABC) > 2000);
    assert!(agree((fexact::fmul32, arith::fmul), 20000, 0xDEAD_BEEF_0001) > 2000);
}

/// The magnitude function is applied to the operand magnitudes in a fixed order: negating
/// an operand of a product only negates the result.
// TRLC-LINKS: REQ-TC-795
#[test]
fn products_share_their_magnitude() {
    let f = sir::parse_module(
        "func @o(f32, f32) -> i1 {
bb0(%0: f32, %1: f32):
  %2: f32 = neg %0
  %3: f32 = mul %2, %1
  %4: f32 = mul %1, %0
  %5: f32 = neg %4
  %6: i1 = cmp.lt %3, %5
  ret %6
}
",
    )
    .unwrap();
    assert!(matches!(oblige::check(&f.funcs[0], 20000), Answer::Unsat));
}

/// Whether "`x c1 y` and `x - y c2 0`" is shown to have no solution.
fn refuted(c1: &str, c2: &str) -> bool {
    let text = format!(
        "func @o(f32, f32) -> i1 {{
bb0(%0: f32, %1: f32):
  %2: i1 = cmp.{c1} %0, %1
  %3: f32 = sub %0, %1
  %4: f32 = const 0
  %5: i1 = cmp.{c2} %3, %4
  %6: i1 = and %2, %5
  ret %6
}}
"
    );
    let m = sir::parse_module(&text).unwrap();
    matches!(oblige::check(&m.funcs[0], 20000), Answer::Unsat)
}

/// `x < y` (or `<=`, `==`) implies `x - y` is not above zero.
// TRLC-LINKS: REQ-TC-795
#[test]
fn difference_test_is_a_superset() {
    let all = ["lt", "le", "eq"].iter().all(|c| refuted(c, "gt"));
    assert!(all);
}

/// A wrong obligation is not discharged: `x >= y` does not keep `x - y` from being above
/// zero, and `x < y` does not make it negative.
// TRLC-LINKS: REQ-TC-795
#[test]
fn wrong_obligations_are_not_discharged() {
    assert!(!refuted("ge", "gt"));
    assert!(!refuted("lt", "ge"));
}

// TRLC-LINKS: REQ-TC-795
#[test]
fn functions_that_are_no_obligation_are_unknown() {
    let m = sir::parse_module(
        "func @o(ptr.dm) -> i1 {
bb0(%0: ptr.dm):
  %1: i32 = load %0
  %2: i32 = const 0
  %3: i1 = cmp.ne %1, %2
  ret %3
}
",
    )
    .unwrap();
    assert!(matches!(
        oblige::check(&m.funcs[0], 1000),
        Answer::Unknown(_)
    ));
}

/// Checks one conversion encoding on `word` against `sir::interp::eval_pure`.
fn check_conv(enc: fn(&mut Ctx, T) -> T, (from, to): (sir::Type, sir::Type), word: u32) {
    let i = sir::Inst {
        result: None,
        ty: Some(to),
        op: sir::Opcode::Conv,
        flags: sir::Flags::default(),
        imm: sir::Imm::None,
        args: Vec::new(),
    };
    let want = sir::interp::eval_pure(&i, (&[sir::Val::W(word)], &[from]), to).w();
    let mut c = Ctx::new();
    let x = c.bv(u128::from(word), 32);
    let r = enc(&mut c, x);
    let got = c.konst(r).expect("exact conversion folds on a constant") as u32;
    assert_eq!(got, want, "{from}->{to} on {word:#010x}");
}

/// `i32` words at the edges of `conv i32 -> f32`: signs, limits, `2^24` and its rounding.
const I32_EDGES: [u32; 14] = [
    0,
    1,
    u32::MAX,
    0x8000_0000,
    0x7FFF_FFFF,
    0x7FFF_FF80,
    0x0100_0000,
    0x0100_0001,
    0x0100_0002,
    0x0100_0003,
    0x00FF_FFFF,
    0xFF00_0000,
    0xFEFF_FFFF,
    0xFEFF_FFFD,
];

/// `f32` words at the edges of `conv f32 -> i32`: zeros, below one, `2^24`, `2^31`, infinities and NaN.
const F32_EDGES: [u32; 21] = [
    0x0000_0000,
    0x8000_0000,
    0x0000_0001,
    0x8000_0001,
    0x3F7F_FFFF,
    0xBF7F_FFFF,
    0x3F80_0000,
    0xBF80_0000,
    0x3FC0_0000,
    0xBFC0_0000,
    0x4B7F_FFFF,
    0x4B80_0000,
    0xCB80_0000,
    0x4EFF_FFFF,
    0x4F00_0000,
    0xCF00_0000,
    0xCF00_0001,
    0x7F80_0000,
    0xFF80_0000,
    0x7FC0_0000,
    0xFFFF_FFFF,
];

// TRLC-LINKS: REQ-TC-935
/// Bit-exact `i32 -> f32` and `f32 -> i32` encodings match `sir::interp` on boundary
/// values (zero, powers of two, `±2^24 ± k`, `±2^31`, NaN, infinities, denormals) and
/// random patterns.
#[test]
fn conv_encodings_agree_with_the_reference() {
    use sir::Type::{F32, I32};
    for w in I32_EDGES {
        check_conv(fexact::i32_to_f32, (I32, F32), w);
    }
    for w in F32_EDGES {
        check_conv(fexact::f32_to_i32, (F32, I32), w);
    }
    let mut rng = Rng(0xC0DE_5EED_1234_5678);
    for _ in 0..20_000 {
        check_conv(fexact::i32_to_f32, (I32, F32), rng.next());
        check_conv(fexact::f32_to_i32, (F32, I32), rng.word());
    }
}
