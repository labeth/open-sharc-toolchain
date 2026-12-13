// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Symbolic semantics shared by a routine's description and its words (crate::rvalidate):
//! operations as terms (integer ones on concrete words computed), the ALU and shifter flags
//! they leave, conditions on those flags, and conditional choice.

use crate::desc::Opc;
use crate::routine::ROp;
use crate::sym::{Terms, V};

/// Routine operations the kernel's term semantics covers.
const OPCS: [(&str, Opc); 10] = [
    ("fmul", Opc::FMul),
    ("fadd", Opc::FAdd),
    ("fsub", Opc::FSub),
    ("fmin", Opc::FMin),
    ("fmax", Opc::FMax),
    ("fabs", Opc::FAbs),
    ("trunc", Opc::Trunc),
    ("iadd", Opc::IAdd),
    ("isub", Opc::ISub),
    ("iand", Opc::IAnd),
];

/// Conditions on the sign of a result: mnemonic, holds for sign -1, 0, 1.
const SIGNS: [(&str, [bool; 3]); 6] = [
    ("EQ", [false, true, false]),
    ("NE", [true, false, true]),
    ("LT", [true, false, false]),
    ("LE", [true, true, false]),
    ("GT", [false, false, true]),
    ("GE", [false, true, true]),
];

/// What the last flag-setting operation left.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flag {
    /// An ALU result (float when the flag says so).
    Val(V, bool),
    /// `COMP(a, b)` (float when the flag says so).
    Cmp(V, V, bool),
    /// `BTST a BY k` (the shifter's zero flag).
    Bit(V, u8),
}

/// A condition: decided on concrete words, else a term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cc {
    Known(bool),
    Sym(V),
}

/// The term table with its semantics.
#[derive(Debug, Default)]
pub struct Sem {
    pub t: Terms,
}

impl Sem {
    // TRLC-LINKS: REQ-TC-785
    /// Operation `name` (a routine op keyword) on `args`.
    pub fn op(&mut self, name: &str, args: Vec<V>) -> V {
        if let Some((_, o)) = OPCS.iter().find(|x| x.0 == name) {
            return self.t.apply(*o, args);
        }
        if let Some(c) = concrete(name, &args) {
            return V::C(c);
        }
        self.t.term(name, args)
    }

    // TRLC-LINKS: REQ-TC-785
    /// The condition `cc` (SHARC mnemonic) on flags `f`.
    pub fn cc(&mut self, cc: &str, f: Flag) -> Cc {
        if let Some(b) = decide(cc, f) {
            return Cc::Known(b);
        }
        let src = match f {
            Flag::Val(v, _) => v,
            Flag::Cmp(a, b, float) => self
                .t
                .term(if float { "fcomp" } else { "comp" }, vec![a, b]),
            Flag::Bit(a, k) => self.t.term(&format!("btst{k}"), vec![a]),
        };
        Cc::Sym(self.t.term(cc, vec![src]))
    }

    // TRLC-LINKS: REQ-TC-785
    /// `a` where condition `c` holds, else `b`.
    pub fn sel(&mut self, c: Cc, a: V, b: V) -> V {
        match c {
            Cc::Known(true) => a,
            Cc::Known(false) => b,
            Cc::Sym(t) => self.t.term("sel", vec![t, a, b]),
        }
    }
}

// TRLC-LINKS: REQ-TC-785
/// The keyword of a routine op, as [`Sem::op`] takes it.
pub fn op_name(op: ROp) -> String {
    match op {
        ROp::BSet(k) => format!("bset{k}"),
        ROp::BClr(k) => format!("bclr{k}"),
        o => o.name().to_string(),
    }
}

// TRLC-LINKS: REQ-TC-785
/// Integer results on concrete words of the ops [`Opc`] does not cover.
fn concrete(name: &str, args: &[V]) -> Option<u32> {
    let w: Vec<u32> = args
        .iter()
        .map(|a| match a {
            V::C(c) => Some(*c),
            V::T(_) => None,
        })
        .collect::<Option<_>>()?;
    let bit = |p: &str| name.strip_prefix(p).and_then(|k| k.parse::<u32>().ok());
    match (name, w.as_slice()) {
        ("ior", [a, b]) => Some(a | b),
        (_, [a]) if bit("bset").is_some() => Some(a | 1 << bit("bset")?),
        (_, [a]) if bit("bclr").is_some() => Some(a & !(1 << bit("bclr")?)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-785
/// A condition on concrete flags.
fn decide(cc: &str, f: Flag) -> Option<bool> {
    if let Flag::Bit(V::C(a), k) = f {
        let zero = a >> k & 1 == 0;
        return [("SZ", zero), ("NOT SZ", !zero)]
            .iter()
            .find(|x| x.0 == cc)
            .map(|x| x.1);
    }
    let sign = sign(f)?;
    let holds = SIGNS.iter().find(|x| x.0 == cc)?.1;
    Some(holds[(sign + 1) as usize])
}

// TRLC-LINKS: REQ-TC-785
/// The sign (-1, 0, 1) of a concrete ALU result or comparison.
fn sign(f: Flag) -> Option<i32> {
    match f {
        Flag::Val(V::C(a), false) => Some(a.cast_signed().signum()),
        Flag::Val(V::C(a), true) => fsign(f32::from_bits(a), 0.0),
        Flag::Cmp(V::C(a), V::C(b), false) => Some(a.cast_signed().cmp(&b.cast_signed()) as i32),
        Flag::Cmp(V::C(a), V::C(b), true) => fsign(f32::from_bits(a), f32::from_bits(b)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-785
/// The sign of `a - b` on floats; none for a NaN.
fn fsign(a: f32, b: f32) -> Option<i32> {
    a.partial_cmp(&b).map(|o| o as i32)
}
