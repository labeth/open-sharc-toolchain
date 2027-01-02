// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Division and remainder by constants: power-of-two scaling (`div_pow2`) and
//! Granlund-Montgomery magic-number multiplication (`div_const`, docs/architecture.md).

use super::util::{apply_subst, int_consts, plain_inst, Emitter};
use crate::ir::*;
use std::collections::BTreeMap;

// TRLC-LINKS: REQ-TC-206
/// Integer division and remainder by a constant power of two become shifts and masks:
/// unsigned `x / 2^k = x >> k`, `x % 2^k = x & (2^k - 1)`; signed (truncating toward zero,
/// C11 6.5.5) `x / 2^k = (x + ((x >> 31) >>> (32 - k))) >> k` (adds 2^k - 1 to negative
/// dividends), `x % 2^k = x - ((x / 2^k) << k)`.
pub fn div_pow2(f: &mut Function) {
    let consts = int_consts(f);
    for bi in 0..f.blocks.len() {
        rewrite_pow2_block(f, bi, &consts);
    }
}

// TRLC-LINKS: REQ-TC-206
/// Rewrites all eligible power-of-two divisions and remainders in block `bi`.
fn rewrite_pow2_block(f: &mut Function, bi: usize, consts: &BTreeMap<Value, i64>) {
    let mut k = 0;
    while k < f.blocks[bi].insts.len() {
        let i = f.blocks[bi].insts[k].clone();
        let new = if let Some(divisor) = pow2_divisor(&i, consts) {
            lower_pow2_inst(f, &i, divisor)
        } else if let Some(seq) = shifted_divisor(f, &i, consts) {
            seq
        } else {
            k += 1;
            continue;
        };
        let n = new.len();
        f.blocks[bi].insts.splice(k..=k, new);
        k += n;
    }
}

// TRLC-LINKS: REQ-TC-206
/// `x / (2^k << s)` shifts by `k + s` even for negative SIR shift counts.
/// If the bit shifts out, SIR division by zero returns all ones.
fn shifted_divisor(f: &mut Function, i: &Inst, consts: &BTreeMap<Value, i64>) -> Option<Vec<Inst>> {
    if i.op != Opcode::Div || i.ty != Some(Type::U32) {
        return None;
    }
    let d = i.args[1];
    let (b, n) = super::util::def_of(f, d)?;
    let shift = &f.blocks[b].insts[n];
    if shift.op != Opcode::Shl {
        return None;
    }
    let base = *consts.get(&shift.args[0])? as u32;
    if !base.is_power_of_two() {
        return None;
    }
    let s = shift.args[1];
    let mut out = Vec::new();
    let mut em = Emitter { f, out: &mut out };
    let k = em.konst(Type::I32, base.trailing_zeros() as i64);
    let count = em.push(Opcode::Add, Type::I32, vec![k, s]);
    let q = em.push(Opcode::Shr, Type::U32, vec![i.args[0], count]);
    let zero = em.konst(Type::U32, 0);
    let lost = em.push_imm((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Eq), vec![d, zero]);
    let ones = em.konst(Type::U32, u32::MAX as i64);
    out.push(plain_inst(
        (i.result, i.ty),
        Opcode::Select,
        vec![lost, ones, q],
    ));
    Some(out)
}

// TRLC-LINKS: REQ-TC-206
/// Extracts `(divisor, ty)` when `i` is a 32-bit div/rem by a valid power-of-two constant.
fn pow2_divisor(i: &Inst, consts: &BTreeMap<Value, i64>) -> Option<(u32, Type)> {
    let (Opcode::Div | Opcode::Rem, Some(ty @ (Type::I32 | Type::U32 | Type::F32))) = (i.op, i.ty)
    else {
        return None;
    };
    let c = *consts.get(&i.args[1])? as u32;
    if ty == Type::F32 {
        // Both the divisor and its exact reciprocal must survive flush-to-zero.
        let exp = (c >> 23) & 255;
        let exact = c & 0x7fffff == 0 && (1..=253).contains(&exp);
        return (i.op == Opcode::Div && !i.flags.fast && exact).then_some((c, ty));
    }
    let signed = ty == Type::I32;
    (c.is_power_of_two() && !(signed && c == 1 << 31)).then_some((c, ty))
}

// TRLC-LINKS: REQ-TC-206
/// Builds the replacement instruction sequence for a single power-of-two div/rem.
fn lower_pow2_inst(f: &mut Function, i: &Inst, (c, ty): (u32, Type)) -> Vec<Inst> {
    let mut out = Vec::new();
    let mut em = Emitter { f, out: &mut out };
    let sh = c.trailing_zeros() as i64;
    let last = if ty == Type::F32 {
        let reciprocal = em.konst(ty, f32::from_bits(c).recip().to_bits() as i64);
        plain_inst((i.result, i.ty), Opcode::Mul, vec![i.args[0], reciprocal])
    } else if ty == Type::U32 {
        lower_unsigned_pow2(&mut em, i, (c, sh))
    } else if sh == 0 {
        lower_signed_pow2_one(&mut em, i)
    } else {
        lower_signed_pow2(&mut em, i, sh)
    };
    out.push(last);
    out
}

// TRLC-LINKS: REQ-TC-206
/// Lowers unsigned `x / 2^sh` or `x % 2^sh`.
fn lower_unsigned_pow2(em: &mut Emitter, i: &Inst, (c, sh): (u32, i64)) -> Inst {
    let ty = i.ty.unwrap_or(Type::U32);
    let (op, n) = if i.op == Opcode::Div {
        (Opcode::Shr, sh)
    } else {
        (Opcode::And, c as i64 - 1)
    };
    let kc_ty = if op == Opcode::And { ty } else { Type::I32 };
    let kc = em.konst(kc_ty, n);
    plain_inst((i.result, Some(ty)), op, vec![i.args[0], kc])
}

// TRLC-LINKS: REQ-TC-206
/// Lowers signed `x / 1` (`x | 0`) or `x % 1` (`x & 0`).
fn lower_signed_pow2_one(em: &mut Emitter, i: &Inst) -> Inst {
    let z = em.konst(Type::I32, 0);
    let op = if i.op == Opcode::Div {
        Opcode::Or
    } else {
        Opcode::And
    };
    plain_inst((i.result, Some(Type::I32)), op, vec![i.args[0], z])
}

// TRLC-LINKS: REQ-TC-206
/// Lowers signed `x / 2^sh` or `x % 2^sh` for `sh >= 1`.
fn lower_signed_pow2(em: &mut Emitter, i: &Inst, sh: i64) -> Inst {
    let x = i.args[0];
    let c31 = em.konst(Type::I32, 31);
    let t = em.push(Opcode::Shr, Type::I32, vec![x, c31]);
    let tu = em.push(Opcode::Bitcast, Type::U32, vec![t]);
    let ck = em.konst(Type::I32, 32 - sh);
    let t2 = em.push(Opcode::Shr, Type::U32, vec![tu, ck]);
    let t2i = em.push(Opcode::Bitcast, Type::I32, vec![t2]);
    let x2 = em.push(Opcode::Add, Type::I32, vec![x, t2i]);
    let kk = em.konst(Type::I32, sh);
    if i.op == Opcode::Div {
        return plain_inst((i.result, Some(Type::I32)), Opcode::Shr, vec![x2, kk]);
    }
    let q = em.push(Opcode::Shr, Type::I32, vec![x2, kk]);
    let qk = em.push(Opcode::Shl, Type::I32, vec![q, kk]);
    plain_inst((i.result, Some(Type::I32)), Opcode::Sub, vec![x, qk])
}

// TRLC-LINKS: REQ-TC-206
/// Magic numbers for 32-bit division by a constant (Granlund and Montgomery, "Division by
/// invariant integers using multiplication", PLDI 1994). Unsigned, any `d >= 2` (figure
/// 4.1): `l = ceil(log2 d)`, `m = floor(2^32 (2^l - d) / d) + 1`; `t = mulhu(m, x)`,
/// `q = (t + ((x - t) >> 1)) >> (l - 1)`. Signed, `|d| >= 2` (figure 5.2): `l = max(ceil(log2
/// |d|), 1)`, `m = 1 + floor(2^(31 + l) / |d|) - 2^32`; `q = ((x + mulhs(m, x)) >> (l - 1)) -
/// (x >> 31)`, negated for `d < 0`.
pub fn magic_u32(d: u32) -> (u32, u32) {
    let l = 32 - (d - 1).leading_zeros();
    let m = ((((1u64 << l) - d as u64) << 32) / d as u64 + 1) as u32;
    (m, l)
}

// TRLC-LINKS: REQ-TC-206
/// A magic number without the add step for unsigned division by `d >= 2`, if one exists:
/// `(m, s)` with `q = mulhu(m, x) >> s` exact for every 32-bit `x`. Granlund and Montgomery,
/// theorem 4.2: `m = ceil(2^(32+s) / d) < 2^32` and `m d - 2^(32+s) <= 2^s`; the smallest such
/// `s` is taken.
pub fn magic_u32_short(d: u32) -> Option<(u32, u32)> {
    let d = d as u128;
    (0..=32u32).find_map(|s| {
        let p = 1u128 << (32 + s);
        let m = p.div_ceil(d);
        (m < 1 << 32 && m * d - p <= 1u128 << s).then_some((m as u32, s))
    })
}

// TRLC-LINKS: REQ-TC-206
/// See [`magic_u32`]: (m as a two's complement word, l).
pub fn magic_i32(d: i32) -> (u32, u32) {
    let a = d.unsigned_abs();
    let l = (32 - (a - 1).leading_zeros()).max(1);
    let m = (1u64 + (1u64 << (31 + l)) / a as u64).wrapping_sub(1u64 << 32) as u32;
    (m, l)
}

// TRLC-LINKS: REQ-TC-206
/// `SHARC_CC_DIV_CONST_LOG=FILE`: each divisor `div_const` replaces is appended to FILE as
/// `u32 D` or `i32 D` (a survey script collects the set the project's C uses; tests/
/// div_const.rs checks each one for every 32-bit dividend).
fn log_divisor(signed: bool, d: u32) {
    let Some(p) = std::env::var_os("SHARC_CC_DIV_CONST_LOG") else {
        return;
    };
    use std::io::Write;
    let line = if signed {
        format!("i32 {}\n", d as i32)
    } else {
        format!("u32 {d}\n")
    };
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(p)
    {
        let _ = f.write_all(line.as_bytes());
    }
}

// TRLC-LINKS: REQ-TC-206
/// Integer division and remainder by a constant that is not a power of two (`div_pow2` does
/// those), in functions compiled for speed: a multiply by a magic number instead of the
/// run-time division (`__sharc_udiv`, `__sharc_sdiv`, ... about 80 cycles a call), exact for
/// every dividend ([`magic_u32_short`], [`magic_u32`], [`magic_i32`]). The high word of the
/// 32 x 32 product is a 64-bit multiply of the zero-extended operands (the backend's
/// `MRF = Rx * Ry (UUI)`); the signed high word is derived from it:
/// `mulhs(m, x) = mulhu(m, x) - (x < 0 ? m : 0) - (m < 0 ? x : 0)`. A remainder is
/// `x - q * d`. Functions compiled for size keep the call.
pub fn div_const(f: &mut Function) {
    if f.attrs.opt_size {
        return;
    }
    let consts = int_consts(f);
    for bi in 0..f.blocks.len() {
        rewrite_div_const_block(f, bi, &consts);
    }
}

// TRLC-LINKS: REQ-TC-206
/// Rewrites all eligible non-power-of-two constant div/rem instructions in block `bi`.
fn rewrite_div_const_block(f: &mut Function, bi: usize, consts: &BTreeMap<Value, i64>) {
    let mut k = 0;
    while k < f.blocks[bi].insts.len() {
        let i = f.blocks[bi].insts[k].clone();
        let Some((d, ty)) = const_divisor(&i, consts) else {
            k += 1;
            continue;
        };
        k += rewrite_div_const_inst(f, (bi, k), (&i, d, ty));
    }
}

// TRLC-LINKS: REQ-TC-206
/// Extracts `(divisor, ty)` when `i` is a 32-bit div/rem by a non-power-of-two constant `|d| >= 2`.
fn const_divisor(i: &Inst, consts: &BTreeMap<Value, i64>) -> Option<(u32, Type)> {
    let (Opcode::Div | Opcode::Rem, Some(ty @ (Type::I32 | Type::U32))) = (i.op, i.ty) else {
        return None;
    };
    let d = *consts.get(&i.args[1])? as u32;
    let mag = if ty == Type::I32 {
        (d as i32).unsigned_abs()
    } else {
        d
    };
    (mag >= 2 && !mag.is_power_of_two()).then_some((d, ty))
}

// TRLC-LINKS: REQ-TC-206
/// Emits `mulhu(m, xu)` via 64-bit unsigned multiply and returns `(mc, high_word)`.
fn emit_mulhu(em: &mut Emitter, xu: Value, m: u32) -> (Value, Value) {
    let mc = em.konst(Type::U32, m as i64);
    let x64 = em.push(Opcode::Conv, Type::U64, vec![xu]);
    let m64 = em.push(Opcode::Conv, Type::U64, vec![mc]);
    let p = em.push(Opcode::Mul, Type::U64, vec![x64, m64]);
    let c32 = em.konst(Type::I32, 32);
    let ph = em.push(Opcode::Shr, Type::U64, vec![p, c32]);
    let t = em.push(Opcode::Conv, Type::U32, vec![ph]);
    (mc, t)
}

// TRLC-LINKS: REQ-TC-206
/// Emits the unsigned quotient `(t + ((xu - t) >> 1)) >> (l - 1)`.
fn emit_unsigned_quot(em: &mut Emitter, (xu, t): (Value, Value), l: u32) -> Value {
    let s = em.push(Opcode::Sub, Type::U32, vec![xu, t]);
    let c1 = em.konst(Type::I32, 1);
    let s1 = em.push(Opcode::Shr, Type::U32, vec![s, c1]);
    let a = em.push(Opcode::Add, Type::U32, vec![t, s1]);
    let cl = em.konst(Type::I32, l as i64 - 1);
    em.push(Opcode::Shr, Type::U32, vec![a, cl])
}

// TRLC-LINKS: REQ-TC-206
/// Emits the signed quotient from `mulhu` result `t` and magic parameters `(d, m, mc, l)`.
fn emit_signed_quot(
    em: &mut Emitter,
    (x, xu, t): (Value, Value, Value),
    (d, m, mc, l): (u32, u32, Value, u32),
) -> Value {
    let c31 = em.konst(Type::I32, 31);
    let sx = em.push(Opcode::Shr, Type::I32, vec![x, c31]);
    let sxu = em.push(Opcode::Bitcast, Type::U32, vec![sx]);
    let corr = em.push(Opcode::And, Type::U32, vec![sxu, mc]);
    let mut h = em.push(Opcode::Sub, Type::U32, vec![t, corr]);
    if (m as i32) < 0 {
        h = em.push(Opcode::Sub, Type::U32, vec![h, xu]);
    }
    let a = em.push(Opcode::Add, Type::U32, vec![xu, h]);
    let ai = em.push(Opcode::Bitcast, Type::I32, vec![a]);
    let cl = em.konst(Type::I32, l as i64 - 1);
    let sh = em.push(Opcode::Shr, Type::I32, vec![ai, cl]);
    let q0 = em.push(Opcode::Sub, Type::I32, vec![sh, sx]);
    if (d as i32) < 0 {
        em.push(Opcode::Neg, Type::I32, vec![q0])
    } else {
        q0
    }
}

// TRLC-LINKS: REQ-TC-206
/// Emits the quotient sequence for `x / d` and returns the quotient value `q`.
fn emit_quotient(em: &mut Emitter, x: Value, (d, signed): (u32, bool)) -> Value {
    let xu = if signed {
        em.push(Opcode::Bitcast, Type::U32, vec![x])
    } else {
        x
    };
    let short = if signed { None } else { magic_u32_short(d) };
    let (m, l) = match short {
        Some(ms) => ms,
        None if signed => magic_i32(d as i32),
        None => magic_u32(d),
    };
    let (mc, t) = emit_mulhu(em, xu, m);
    if short.is_some() {
        let cs = em.konst(Type::I32, l as i64);
        em.push(Opcode::Shr, Type::U32, vec![t, cs])
    } else if !signed {
        emit_unsigned_quot(em, (xu, t), l)
    } else {
        emit_signed_quot(em, (x, xu, t), (d, m, mc, l))
    }
}

// TRLC-LINKS: REQ-TC-206
/// Replaces one div/rem instruction at `(bi, k)` with its magic-number expansion.
fn rewrite_div_const_inst(
    f: &mut Function,
    (bi, k): (usize, usize),
    (i, d, ty): (&Inst, u32, Type),
) -> usize {
    let signed = ty == Type::I32;
    log_divisor(signed, d);
    let res = i.result.unwrap();
    let x = i.args[0];
    let mut new = Vec::new();
    let q = emit_quotient(&mut Emitter { f, out: &mut new }, x, (d, signed));
    if i.op == Opcode::Div {
        let n = new.len();
        f.blocks[bi].insts.splice(k..=k, new);
        let map = BTreeMap::from([(res, q)]);
        apply_subst(f, &map);
        return n;
    }
    let dv = if signed { d as i32 as i64 } else { d as i64 };
    let mut em = Emitter { f, out: &mut new };
    let dc = em.konst(ty, dv);
    let qd = em.push(Opcode::Mul, ty, vec![q, dc]);
    new.push(plain_inst((Some(res), Some(ty)), Opcode::Sub, vec![x, qd]));
    let n = new.len();
    f.blocks[bi].insts.splice(k..=k, new);
    n
}
