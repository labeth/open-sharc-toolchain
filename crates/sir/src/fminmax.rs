// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Exact IEEE 754 signed-zero simplification for inlined `fmaxf` / `fminf` select sequences
//! (IEEE 754-2008 §5.3.1, docs/faust.md).
//!
//! At `-O2`, inlined `fmaxf(a, b)` lowers to:
//!
//! ```text
//! u_a  = bitcast a          ; (or constant bits)
//! u_b  = bitcast b
//! f_z  = bitcast (and u_a, u_b)
//! s1   = select (cmp.gt a, b), a, b
//! s2   = select (cmp.eq a, b), f_z, s1
//! ```
//!
//! followed by two NaN-check selects. The `bitcast`/`and`/`cmp.eq` sequence exists solely to
//! return `+0.0` when one operand is `+0.0` and the other is `-0.0`. Whenever `a` is provably
//! not `-0.0` (`abs(_)` or a non-`-0.0` `f32` constant), `select (cmp.ge a, b), a, b` is
//! bit-for-bit identical to `s2` for every pair `(a, b)` including NaNs, infinities,
//! subnormals, `+0.0` and `-0.0`. Symmetrically, when `b` is not `-0.0`, `select (cmp.lt b, a),
//! a, b` is exact. The dual rule holds for `fminf` (`or` / `cmp.lt`) when an operand is
//! provably not `+0.0` (`neg(abs(_))` or a non-`+0.0` `f32` constant).
//!
//! `SIR_FMINMAX=0` turns the pass off for A/B measurements.

use crate::ir::*;
use std::collections::BTreeMap;

/// Bit pattern of IEEE 754 binary32 `+0.0`.
const POS_ZERO_BITS: u32 = 0x0000_0000;
/// Bit pattern of IEEE 754 binary32 `-0.0`.
const NEG_ZERO_BITS: u32 = 0x8000_0000;

/// Whether a matched pattern is `fmaxf` (`and` + `gt`) or `fminf` (`or` + `lt`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Max,
    Min,
}

/// A matched signed-zero select `s2 = select (cmp.eq x, y), f_z, s1` where `s1` picks `x` on
/// `x > y` (`Max`) or `x < y` (`Min`) and `y` otherwise.
struct Match {
    kind: Kind,
    x: Value,
    y: Value,
}

// TRLC-LINKS: REQ-TC-610
/// Simplifies exact signed-zero `fmaxf`/`fminf` select patterns in `f`; returns whether
/// anything changed.
pub fn simplify_fminmax(f: &mut Function) -> bool {
    if std::env::var("SIR_FMINMAX").is_ok_and(|v| v == "0") {
        return false;
    }
    let defs = def_map(f);
    let mut changed = false;
    for bi in 0..f.blocks.len() {
        changed |= rewrite_block(f, bi, &defs);
    }
    changed
}

// TRLC-LINKS: REQ-TC-610
/// Maps each instruction result to a clone of its defining instruction.
fn def_map(f: &Function) -> BTreeMap<Value, Inst> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| i.result.map(|r| (r, i.clone())))
        .collect()
}

// TRLC-LINKS: REQ-TC-610
/// Rewrites matching `select` instructions in block `bi`.
fn rewrite_block(f: &mut Function, bi: usize, defs: &BTreeMap<Value, Inst>) -> bool {
    let old = std::mem::take(&mut f.blocks[bi].insts);
    let mut out = Vec::with_capacity(old.len());
    let mut changed = false;
    for i in old {
        if let Some(new) = try_rewrite(f, &i, defs) {
            out.extend(new);
            changed = true;
        } else {
            out.push(i);
        }
    }
    f.blocks[bi].insts = out;
    changed
}

// TRLC-LINKS: REQ-TC-610
/// Rewrites `s2 = select (cmp.eq x, y), f_z, s1` to a single ordered compare and select when
/// one operand rules out the signed-zero tie-break.
fn try_rewrite(f: &mut Function, i: &Inst, defs: &BTreeMap<Value, Inst>) -> Option<[Inst; 2]> {
    let m = match_signed_zero(f, i, defs)?;
    let (cond, lhs, rhs) = replacement_cmp(&m, defs)?;
    let r = i.result?;
    let c = f.new_value(Type::I1);
    let cmp = Inst {
        result: Some(c),
        ty: Some(Type::I1),
        op: Opcode::Cmp,
        flags: Flags::default(),
        imm: Imm::Cond(cond),
        args: vec![lhs, rhs],
    };
    let sel = Inst {
        result: Some(r),
        ty: Some(Type::F32),
        op: Opcode::Select,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![c, m.x, m.y],
    };
    Some([cmp, sel])
}

// TRLC-LINKS: REQ-TC-610
/// Picks `(cond, lhs, rhs)` for `select (cmp.<cond> lhs, rhs), m.x, m.y` when either operand
/// proves the tie-break bit-op is redundant.
fn replacement_cmp(m: &Match, defs: &BTreeMap<Value, Inst>) -> Option<(Cond, Value, Value)> {
    match m.kind {
        Kind::Max if not_neg_zero(m.x, defs) => Some((Cond::Ge, m.x, m.y)),
        Kind::Max if not_neg_zero(m.y, defs) => Some((Cond::Lt, m.y, m.x)),
        Kind::Min if not_pos_zero(m.x, defs) => Some((Cond::Le, m.x, m.y)),
        Kind::Min if not_pos_zero(m.y, defs) => Some((Cond::Gt, m.y, m.x)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-610
/// Recognises `select (cmp.eq x, y), f_z, (select (cmp.gt/lt x, y), x, y)` where `f_z` is
/// `bitcast (and/or bits(x), bits(y))`.
fn match_signed_zero(f: &Function, i: &Inst, defs: &BTreeMap<Value, Inst>) -> Option<Match> {
    if i.op != Opcode::Select || i.ty != Some(Type::F32) {
        return None;
    }
    let [c_eq, f_z, s1] = i.args[..] else {
        return None;
    };
    let (ea, eb) = cmp_eq_f32(f, defs.get(&c_eq)?)?;
    let m = ordered_select(f, defs.get(&s1)?, defs)?;
    if !same_pair((ea, eb), (m.x, m.y)) {
        return None;
    }
    matches_bit_combine(f_z, &m, defs).then_some(m)
}

// TRLC-LINKS: REQ-TC-610
/// Returns `(a, b)` if `i` is `cmp.eq a, b` on `f32`.
fn cmp_eq_f32(f: &Function, i: &Inst) -> Option<(Value, Value)> {
    if i.op != Opcode::Cmp || !matches!(i.imm, Imm::Cond(Cond::Eq)) {
        return None;
    }
    let [a, b] = i.args[..] else { return None };
    (f.ty(a) == Type::F32 && f.ty(b) == Type::F32).then_some((a, b))
}

// TRLC-LINKS: REQ-TC-610
/// Matches `select (cmp.gt x, y), x, y` (or `cmp.lt y, x`) as `Max`, and `select (cmp.lt x, y),
/// x, y` (or `cmp.gt y, x`) as `Min`.
fn ordered_select(f: &Function, s1: &Inst, defs: &BTreeMap<Value, Inst>) -> Option<Match> {
    if s1.op != Opcode::Select || s1.ty != Some(Type::F32) {
        return None;
    }
    let [c, x, y] = s1.args[..] else { return None };
    let (cond, ca, cb) = cmp_f32_args(f, defs.get(&c)?)?;
    let kind = ordered_kind(cond, (ca, cb), (x, y))?;
    Some(Match { kind, x, y })
}

// TRLC-LINKS: REQ-TC-610
/// Extracts `(cond, ca, cb)` from an `f32` `cmp` instruction.
fn cmp_f32_args(f: &Function, ci: &Inst) -> Option<(Cond, Value, Value)> {
    let Imm::Cond(cond) = ci.imm else {
        return None;
    };
    if ci.op != Opcode::Cmp {
        return None;
    }
    let [ca, cb] = ci.args[..] else { return None };
    (f.ty(ca) == Type::F32 && f.ty(cb) == Type::F32).then_some((cond, ca, cb))
}

// TRLC-LINKS: REQ-TC-610
/// Maps a compare condition and operand order to `Max` or `Min`.
fn ordered_kind(cond: Cond, cmp_pair: (Value, Value), (x, y): (Value, Value)) -> Option<Kind> {
    let direct = cmp_pair == (x, y);
    let swapped = cmp_pair == (y, x);
    match (cond, direct, swapped) {
        (Cond::Gt, true, _) | (Cond::Lt, _, true) => Some(Kind::Max),
        (Cond::Lt, true, _) | (Cond::Gt, _, true) => Some(Kind::Min),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-610
/// Whether `(a, b)` equals `(x, y)` in either order.
fn same_pair((a, b): (Value, Value), (x, y): (Value, Value)) -> bool {
    (a, b) == (x, y) || (a, b) == (y, x)
}

// TRLC-LINKS: REQ-TC-610
/// Checks that `f_z` computes `bitcast (bit_op bits(m.x), bits(m.y))` (allowing constant-folded
/// bitcast operands or constant `+0.0` when `and`ing with `+0.0`).
fn matches_bit_combine(f_z: Value, m: &Match, defs: &BTreeMap<Value, Inst>) -> bool {
    let Some(fi) = defs.get(&f_z) else {
        return false;
    };
    if is_const_and_zero(fi, m, defs) {
        return true;
    }
    let bit_op = match m.kind {
        Kind::Max => Opcode::And,
        Kind::Min => Opcode::Or,
    };
    let Some(ui) = (fi.op == Opcode::Bitcast)
        .then(|| defs.get(&fi.args[0]))
        .flatten()
    else {
        return false;
    };
    let [u0, u1] = ui.args[..] else { return false };
    ui.op == bit_op && bits_match_pair((u0, u1), (m.x, m.y), defs)
}

// TRLC-LINKS: REQ-TC-610
/// Checks the constant-folded `and(..., +0.0) == +0.0` case for `fmaxf`.
fn is_const_and_zero(fi: &Inst, m: &Match, defs: &BTreeMap<Value, Inst>) -> bool {
    if m.kind != Kind::Max || fi.op != Opcode::Const {
        return false;
    }
    let is_pos_zero = matches!(fi.imm, Imm::Int(n) if n as u32 == POS_ZERO_BITS);
    if !is_pos_zero {
        return false;
    }
    let x0 = f32_const_bits(m.x, defs) == Some(POS_ZERO_BITS);
    let y0 = f32_const_bits(m.y, defs) == Some(POS_ZERO_BITS);
    x0 || y0
}

// TRLC-LINKS: REQ-TC-610
/// Whether `(u0, u1)` holds the bit patterns of `(x, y)` in either order.
fn bits_match_pair(
    (u0, u1): (Value, Value),
    (x, y): (Value, Value),
    defs: &BTreeMap<Value, Inst>,
) -> bool {
    let direct = bits_of(u0, x, defs) && bits_of(u1, y, defs);
    let swapped = bits_of(u0, y, defs) && bits_of(u1, x, defs);
    direct || swapped
}

// TRLC-LINKS: REQ-TC-610
/// Whether integer `u` holds the bit pattern of `f32` value `v`.
fn bits_of(u: Value, v: Value, defs: &BTreeMap<Value, Inst>) -> bool {
    let Some(ui) = defs.get(&u) else { return false };
    if ui.op == Opcode::Bitcast && ui.args.first() == Some(&v) {
        return true;
    }
    if ui.op == Opcode::Const {
        if let (Imm::Int(n), Some(vb)) = (&ui.imm, f32_const_bits(v, defs)) {
            return *n as u32 == vb;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-610
/// Bit pattern of `v` when `v` is an `f32` constant.
fn f32_const_bits(v: Value, defs: &BTreeMap<Value, Inst>) -> Option<u32> {
    let i = defs.get(&v)?;
    match (i.op, i.ty, &i.imm) {
        (Opcode::Const, Some(Type::F32), Imm::Int(n)) => Some(*n as u32),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-610
/// Whether `v` is provably never `-0.0` (either `abs(_)` or an `f32` constant with bits !=
/// `0x8000_0000`).
fn not_neg_zero(v: Value, defs: &BTreeMap<Value, Inst>) -> bool {
    let Some(i) = defs.get(&v) else { return false };
    match (i.op, i.ty, &i.imm) {
        (Opcode::Abs, Some(Type::F32), _) => true,
        (Opcode::Const, Some(Type::F32), Imm::Int(n)) => *n as u32 != NEG_ZERO_BITS,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-610
/// Whether `v` is provably never `+0.0` (either `neg(abs(_))` or an `f32` constant with bits
/// != `0x0000_0000`).
fn not_pos_zero(v: Value, defs: &BTreeMap<Value, Inst>) -> bool {
    let Some(i) = defs.get(&v) else { return false };
    match (i.op, i.ty, &i.imm) {
        (Opcode::Const, Some(Type::F32), Imm::Int(n)) => *n as u32 != POS_ZERO_BITS,
        (Opcode::Neg, Some(Type::F32), _) => i
            .args
            .first()
            .and_then(|a| defs.get(a))
            .is_some_and(|a| a.op == Opcode::Abs && a.ty == Some(Type::F32)),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::Interp;
    use crate::{parse_module, verify_module, Val};

    const FMAX_ABS: &str = "func @t(f32, f32) -> f32 export {
bb0(%0: f32, %1: f32):
  %2: f32 = abs %0
  %3: u32 = bitcast %2
  %4: u32 = bitcast %1
  %5: u32 = and %3, %4
  %6: f32 = bitcast %5
  %7: i1 = cmp.gt %2, %1
  %8: f32 = select %7, %2, %1
  %9: i1 = cmp.eq %2, %1
  %10: f32 = select %9, %6, %8
  %11: i1 = cmp.ne %1, %1
  %12: f32 = select %11, %2, %10
  %13: i1 = cmp.ne %2, %2
  %14: f32 = select %13, %1, %12
  ret %14
}
";

    const FMIN_CONST: &str = "func @t(f32) -> f32 export {
bb0(%0: f32):
  %1: f32 = const 1065353216
  %2: u32 = const 1065353216
  %3: u32 = bitcast %0
  %4: u32 = or %2, %3
  %5: f32 = bitcast %4
  %6: i1 = cmp.lt %1, %0
  %7: f32 = select %6, %1, %0
  %8: i1 = cmp.eq %1, %0
  %9: f32 = select %8, %5, %7
  %10: i1 = cmp.ne %0, %0
  %11: f32 = select %10, %1, %9
  ret %11
}
";

    // TRLC-LINKS: REQ-TC-610
    #[test]
    fn fmax_abs_removes_bitcasts_and_preserves_all_edge_cases() {
        let m = parse_module(FMAX_ABS).unwrap();
        let mut m2 = m.clone();
        assert!(simplify_fminmax(&mut m2.funcs[0]));
        crate::opt::dce(&mut m2.funcs[0]);
        verify_module(&m2).unwrap();
        assert!(!m2.funcs[0].blocks[0]
            .insts
            .iter()
            .any(|i| i.op == Opcode::Bitcast));
        let vals: [u32; 10] = [
            0x0000_0000, // +0.0
            0x8000_0000, // -0.0
            0x3F80_0000, // 1.0
            0xBF80_0000, // -1.0
            0x0000_0001, // subnormal
            0x7F80_0000, // +inf
            0xFF80_0000, // -inf
            0x7FC0_0000, // qNaN
            0xFFC0_0001, // -qNaN
            0x7F80_0001, // sNaN
        ];
        for a in vals {
            for b in vals {
                let p = Interp::new(&m).call("t", &[Val::W(a), Val::W(b)]).unwrap();
                let q = Interp::new(&m2).call("t", &[Val::W(a), Val::W(b)]).unwrap();
                assert_eq!(p, q, "mismatch for {a:#x}, {b:#x}");
            }
        }
    }

    // TRLC-LINKS: REQ-TC-610
    #[test]
    fn fmin_const_removes_bitcasts_and_preserves_all_edge_cases() {
        let m = parse_module(FMIN_CONST).unwrap();
        let mut m2 = m.clone();
        assert!(simplify_fminmax(&mut m2.funcs[0]));
        crate::opt::dce(&mut m2.funcs[0]);
        verify_module(&m2).unwrap();
        assert!(!m2.funcs[0].blocks[0]
            .insts
            .iter()
            .any(|i| i.op == Opcode::Bitcast));
        for a in [
            0x0000_0000u32,
            0x8000_0000,
            0x3F80_0000,
            0x4000_0000,
            0xBF80_0000,
            0x7F80_0000,
            0xFF80_0000,
            0x7FC0_0000,
        ] {
            let p = Interp::new(&m).call("t", &[Val::W(a)]).unwrap();
            let q = Interp::new(&m2).call("t", &[Val::W(a)]).unwrap();
            assert_eq!(p, q, "mismatch for {a:#x}");
        }
    }
}
