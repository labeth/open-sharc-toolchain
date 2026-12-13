//! Shared test helpers.
#![allow(dead_code)]

use sir_egraph::smt::{available, parse_bv, run_solver, Solver};

/// Whether the solver tests run: cvc5 present, or required (`FV_REQUIRE_Z3=1`, CI) and
/// then a missing solver fails.
pub fn solver_or_skip(test: &str) -> bool {
    if available(Solver::Cvc5) {
        return true;
    }
    assert!(
        !sir_egraph::smt::require_z3(),
        "{}: FV_REQUIRE_Z3 is set but cvc5 is not on PATH",
        test
    );
    eprintln!("{}: skipped (no cvc5 on PATH)", test);
    false
}

/// Evaluates closed 32-bit terms with cvc5 (as defined constants read back from the
/// model), in chunks.
pub fn eval_terms(terms: &[String]) -> Vec<u32> {
    let mut out = Vec::new();
    for chunk in terms.chunks(1500) {
        let mut s = String::new();
        for (k, t) in chunk.iter().enumerate() {
            s += &format!("(define-fun r{} () (_ BitVec 32) {})\n", k, t);
        }
        s += "(check-sat)\n(get-value (";
        for k in 0..chunk.len() {
            s += &format!("r{} ", k);
        }
        s += "))\n";
        let lines = run_solver(Solver::Cvc5, &s, 600_000).expect("cvc5");
        assert_eq!(lines.first().map(String::as_str), Some("sat"));
        let text = lines[1..].join(" ").replace(['(', ')'], " ");
        let vals: Vec<u32> = text
            .split_whitespace()
            .filter(|t| t.starts_with('#'))
            .map(|t| parse_bv(t).expect("bit-vector value"))
            .collect();
        assert_eq!(vals.len(), chunk.len());
        out.extend(vals);
    }
    out
}

/// A small deterministic generator (xorshift64*).
pub struct Rng(pub u64);

impl Rng {
    pub fn next_u64(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    pub fn word(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }
}

/// Boundary words for every operand.
pub const EDGES: [u32; 20] = [
    0,
    1,
    2,
    3,
    31,
    32,
    33,
    0x7FFF_FFFF,
    0x8000_0000,
    0x8000_0001,
    0xFFFF_FFFF,
    0xFFFF_FFFE,
    0xFFFF_FFE1,
    0xFFFF_FFE0,
    0xFFFF_FFDF,
    0x4000_0000,
    0xC000_0000,
    0x0000_8000,
    0x7FFF_FFFE,
    0x8000_0002,
];
