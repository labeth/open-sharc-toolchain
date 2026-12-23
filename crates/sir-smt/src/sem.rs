// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! `sir` values and pure instructions as SMT terms.
//!
//! Every value is one bit-vector:
//!
//! | type                              | bits | layout                                  |
//! |-----------------------------------|------|-----------------------------------------|
//! | `i1`                              | 1    |                                         |
//! | `i32 u32 q31 uq32 f32 ptr.*`      | 32   |                                         |
//! | `i64 u64 f64`                     | 64   |                                         |
//! | `f40`                             | 40   | the register pattern (`sir::arith`)     |
//! | `acc`                             | 80   | MR2:MR1:MR0                             |
//! | `circ.*`                          | 96   | len (95..64), base (63..32), ptr (31..0)|
//! | `v2*`                             | 64   | lane 1 (63..32), lane 0 (31..0)         |
//!
//! The functions here mirror `sir::interp::eval_pure` case by case; the tests compare them
//! with it on random and edge operands through the solver-free constant folder and through
//! z3 on symbolic operands.

use crate::term::{mask, Ctx, Sort, T};
use sir::arith::{Acc, MulFmt};
use sir::interp::{eval_pure, Val};
use sir::{Cond, Imm, Inst, Opcode, Type};

// TRLC-LINKS: REQ-TC-103
/// Width in bits of the term representing a value of type `t`.
pub fn width(t: Type) -> u32 {
    match t {
        Type::I1 => 1,
        Type::I64 | Type::U64 | Type::F64 | Type::V2(_) => 64,
        Type::F40 | Type::N40 => 40,
        Type::Acc => 80,
        Type::Circ(_) => 96,
        _ => 32,
    }
}

// TRLC-LINKS: REQ-TC-103
pub fn sort(t: Type) -> Sort {
    Sort::Bv(width(t))
}

// TRLC-LINKS: REQ-TC-103
/// The interpreter value for a constant of type `t`.
pub fn to_val(v: u128, t: Type) -> Val {
    match t {
        Type::I64 | Type::U64 | Type::F64 | Type::F40 | Type::N40 => Val::D(v as u64),
        Type::Acc => Val::A(Acc::from_bits(v)),
        Type::Circ(_) => Val::C {
            ptr: v as u32,
            base: (v >> 32) as u32,
            len: (v >> 64) as u32,
        },
        Type::V2(_) => Val::V(v as u32, (v >> 32) as u32),
        _ => Val::W(v as u32),
    }
}

// TRLC-LINKS: REQ-TC-103
/// The bit pattern of an interpreter value.
pub fn from_val(v: Val) -> u128 {
    match v {
        Val::W(x) => x as u128,
        Val::D(x) => x as u128,
        Val::A(a) => a.bits(),
        Val::C { ptr, base, len } => ptr as u128 | (base as u128) << 32 | (len as u128) << 64,
        Val::V(x, y) => x as u128 | (y as u128) << 32,
    }
}

// TRLC-LINKS: REQ-TC-103
/// `const n` of type `t` (as `interp` builds it).
pub fn konst(c: &mut Ctx, n: i64, t: Type) -> T {
    c.bv(n as u64 as u128, width(t))
}

// TRLC-LINKS: REQ-TC-103
/// Assembles a loaded value from its memory words (`interp::load`).
pub fn from_words(c: &mut Ctx, t: Type, w: &[T]) -> T {
    match t {
        Type::I64 | Type::U64 | Type::F64 | Type::V2(_) => c.concat(w[1], w[0]),
        Type::F40 => {
            let lo = c.extract(7, 0, w[1]);
            c.concat(w[0], lo)
        }
        Type::Acc => {
            let hi = c.extract(15, 0, w[2]);
            let mid = c.concat(w[1], w[0]);
            c.concat(hi, mid)
        }
        Type::Circ(_) => {
            let mid = c.concat(w[1], w[0]);
            c.concat(w[2], mid)
        }
        Type::I1 => c.extract(0, 0, w[0]),
        _ => w[0],
    }
}

// TRLC-LINKS: REQ-TC-103
/// The memory words a store of a value of type `t` writes (`interp::store`).
pub fn to_words(c: &mut Ctx, t: Type, v: T) -> Vec<T> {
    match t {
        Type::F40 => {
            let hi = c.extract(39, 8, v);
            let lo = c.extract(7, 0, v);
            let lo = c.zext(lo, 24);
            vec![hi, lo]
        }
        Type::I64 | Type::U64 | Type::F64 | Type::V2(_) => {
            vec![c.extract(31, 0, v), c.extract(63, 32, v)]
        }
        Type::Acc => {
            let p2 = c.extract(79, 64, v);
            vec![c.extract(31, 0, v), c.extract(63, 32, v), c.zext(p2, 16)]
        }
        Type::Circ(_) => vec![
            c.extract(31, 0, v),
            c.extract(63, 32, v),
            c.extract(95, 64, v),
        ],
        Type::I1 => vec![c.zext(v, 31)],
        _ => vec![v],
    }
}

// TRLC-LINKS: REQ-TC-103
/// True for opcodes [`pure`] encodes.
pub fn is_pure(op: Opcode) -> bool {
    !matches!(
        op,
        Opcode::Const
            | Opcode::Addr
            | Opcode::Stack
            | Opcode::Load
            | Opcode::Store
            | Opcode::Call
            | Opcode::CallInd
            | Opcode::Intrin
    )
}

/// A pure instruction applied to operand terms: `inst` with operands `args` of types `tys`
/// and result type `rt`.
#[derive(Clone, Copy, Debug)]
pub struct PureApp<'a> {
    pub inst: &'a Inst,
    pub args: &'a [T],
    pub tys: &'a [Type],
    pub rt: Type,
}

// TRLC-LINKS: REQ-TC-103
fn uf_name(p: PureApp) -> String {
    let i = p.inst;
    let mut s = format!("{}.{}", i.op.name(), p.rt);
    for t in p.tys {
        s.push('.');
        s.push_str(&t.to_string());
    }
    let f = i.flags;
    for (on, n) in [
        (f.sat, "sat"),
        (f.rnd, "rnd"),
        (f.sub, "sub"),
        (f.fast, "fast"),
    ] {
        if on {
            s.push('.');
            s.push_str(n);
        }
    }
    if let Imm::Cond(c) = i.imm {
        s.push('.');
        s.push_str(c.name());
    }
    s
}

// TRLC-LINKS: REQ-TC-103
/// An uninterpreted function for an operation whose exact semantics is not encoded
/// (rounding float arithmetic, float conversions). Equal operands give equal results, which
/// is all a structure-preserving pass needs.
fn uf(c: &mut Ctx, p: PureApp) -> T {
    let n = format!("uf.{}", uf_name(p));
    c.app(&n, p.args, sort(p.rt))
}

// TRLC-LINKS: REQ-TC-103
/// Encodes a pure instruction applied to operand terms.
pub fn pure(c: &mut Ctx, p: PureApp) -> T {
    use Opcode::*;
    if let Some(r) = fold_const(c, p) {
        return r;
    }
    match p.inst.op {
        PtrAdd | PtrDiff | CircNew | CircAdd | CircPtr => pointer_op(c, p),
        VSplat | VBuild | VGet => vector_op(c, p),
        Select | Cmp | Conv | Bitcast => value_op(c, p),
        AccZero | AccMac | AccRnd | AccSat | AccGet => acc_op(c, p),
        _ => lanewise(c, p),
    }
}

// TRLC-LINKS: REQ-TC-103
/// Constant operands (not of pointer operations): the interpreter computes the exact bits.
fn fold_const(c: &mut Ctx, p: PureApp) -> Option<T> {
    use Opcode::*;
    if matches!(p.inst.op, PtrAdd | PtrDiff | CircNew | CircAdd | CircPtr) {
        return None;
    }
    let ks: Vec<u128> = p.args.iter().map(|x| c.konst(*x)).collect::<Option<_>>()?;
    let vals: Vec<Val> = ks.iter().zip(p.tys).map(|(k, t)| to_val(*k, *t)).collect();
    let r = eval_pure(p.inst, (&vals, p.tys), p.rt);
    Some(c.bv(from_val(r), width(p.rt)))
}

// TRLC-LINKS: REQ-TC-103
fn pointer_op(c: &mut Ctx, p: PureApp) -> T {
    let a = p.args;
    match p.inst.op {
        Opcode::PtrAdd => c.add(a[0], a[1]),
        Opcode::PtrDiff => c.sub(a[0], a[1]),
        Opcode::CircNew => {
            let mid = c.concat(a[0], a[2]);
            c.concat(a[1], mid)
        }
        Opcode::CircAdd => {
            let buf = circ_parts(c, a[0]);
            let np = circ_add(c, buf, a[1]);
            let hi = c.extract(95, 32, a[0]);
            c.concat(hi, np)
        }
        _ => c.extract(31, 0, a[0]),
    }
}

// TRLC-LINKS: REQ-TC-103
fn vector_op(c: &mut Ctx, p: PureApp) -> T {
    let a = p.args;
    match (p.inst.op, &p.inst.imm) {
        (Opcode::VSplat, _) => c.concat(a[0], a[0]),
        (Opcode::VBuild, _) => c.concat(a[1], a[0]),
        (_, Imm::Int(0)) => c.extract(31, 0, a[0]),
        _ => c.extract(63, 32, a[0]),
    }
}

// TRLC-LINKS: REQ-TC-103
fn value_op(c: &mut Ctx, p: PureApp) -> T {
    let a = p.args;
    match p.inst.op {
        Opcode::Select => {
            let b = c.bit(a[0], 0);
            c.ite(b, a[1], a[2])
        }
        Opcode::Cmp => {
            let r = compare(c, cond_of(p.inst), (a[0], a[1], p.tys[0]));
            c.b2bv(r, 1)
        }
        Opcode::Conv => convert(c, p),
        _ => bitcast(c, a[0], p.rt),
    }
}

// TRLC-LINKS: REQ-TC-103
fn cond_of(i: &Inst) -> Cond {
    match i.imm {
        Imm::Cond(x) => x,
        _ => unreachable!(),
    }
}

// TRLC-LINKS: REQ-TC-103
fn bitcast(c: &mut Ctx, v: T, rt: Type) -> T {
    let w = width(rt);
    if c.width(v) == w {
        v
    } else {
        c.resize(v, w, false)
    }
}

// TRLC-LINKS: REQ-TC-103
fn acc_op(c: &mut Ctx, p: PureApp) -> T {
    let (a, m) = (p.args, mulfmt(p.inst));
    match p.inst.op {
        Opcode::AccZero => c.bv(0, 80),
        Opcode::AccMac => {
            let mode = MacMode {
                f: m,
                sub: p.inst.flags.sub,
                rnd: p.inst.flags.rnd,
            };
            mac(c, (a[0], a[1], a[2]), mode)
        }
        Opcode::AccRnd => acc_rnd(c, a[0], m),
        Opcode::AccSat => acc_sat(c, a[0], m),
        _ => acc_extract(c, a[0], m),
    }
}

// TRLC-LINKS: REQ-TC-103
/// Vectors lane by lane, scalars directly.
fn lanewise(c: &mut Ctx, p: PureApp) -> T {
    let Type::V2(s) = p.rt else {
        return scalar(c, p);
    };
    let ltys: Vec<Type> = p.tys.iter().map(|t| t.lane()).collect();
    let l0 = lane(c, p, 0);
    let l1 = lane(c, p, 1);
    let rt = s.ty();
    let x = scalar(
        c,
        PureApp {
            args: &l0,
            tys: &ltys,
            rt,
            ..p
        },
    );
    let y = scalar(
        c,
        PureApp {
            args: &l1,
            tys: &ltys,
            rt,
            ..p
        },
    );
    c.concat(y, x)
}

// TRLC-LINKS: REQ-TC-103
/// Lane `k` of each operand (scalar operands as they are).
fn lane(c: &mut Ctx, p: PureApp, k: u32) -> Vec<T> {
    p.args
        .iter()
        .zip(p.tys)
        .map(|(x, t)| {
            if matches!(t, Type::V2(_)) {
                c.extract(32 * k + 31, 32 * k, *x)
            } else {
                *x
            }
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-103
fn mulfmt(i: &Inst) -> MulFmt {
    match i.imm {
        Imm::Mul(m) => m,
        _ => MulFmt::SSF,
    }
}

/// A circular buffer: pointer, base and length words.
#[derive(Clone, Copy)]
struct Circ {
    p: T,
    b: T,
    l: T,
}

// TRLC-LINKS: REQ-TC-103
fn circ_parts(c: &mut Ctx, v: T) -> Circ {
    let p = c.extract(31, 0, v);
    let b = c.extract(63, 32, v);
    let l = c.extract(95, 64, v);
    Circ { p, b, l }
}

// TRLC-LINKS: REQ-TC-103
/// `interp::circ_add` (PGR 6-22): the pointer of `buf` moved by `m`.
fn circ_add(c: &mut Ctx, buf: Circ, m: T) -> T {
    let Circ { p, b, l } = buf;
    let w = 36;
    let pe = c.zext(p, w - 32);
    let me = c.sext(m, w - 32);
    let be = c.zext(b, w - 32);
    let le = c.zext(l, w - 32);
    let n = c.add(pe, me);
    let bl = c.add(be, le);
    let zero = c.bv(0, w);
    let mpos = c.sge(me, zero);
    let up = c.sge(n, bl);
    let down = c.slt(n, be);
    let nl = c.sub(n, le);
    let nu = c.add(n, le);
    let pos = c.ite(up, nl, n);
    let neg = c.ite(down, nu, n);
    let r = c.ite(mpos, pos, neg);
    let z32 = c.bv(0, 32);
    let l0 = c.eq(l, z32);
    let r = c.ite(l0, n, r);
    c.extract(31, 0, r)
}

// --- multiplier ------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-103
fn mul_product(c: &mut Ctx, xy: (T, T), f: MulFmt) -> T {
    let xv = c.resize(xy.0, 80, f.x_signed);
    let yv = c.resize(xy.1, 80, f.y_signed);
    let p = c.mul(xv, yv);
    if f.frac && f.x_signed && f.y_signed {
        let one = c.bv(1, 80);
        c.shl(p, one)
    } else {
        p
    }
}

// TRLC-LINKS: REQ-TC-103
/// `arith::acc_rnd`.
pub fn acc_rnd(c: &mut Ctx, a: T, f: MulFmt) -> T {
    if !f.frac {
        return a;
    }
    let low = c.extract(31, 0, a);
    let hi = c.extract(79, 32, a);
    let z = c.bv(0, 32);
    let base = c.concat(hi, z);
    let half = c.bv(1 << 31, 32);
    let gt = c.ugt(low, half);
    let eq = c.eq(low, half);
    let odd = c.bit(a, 32);
    let tie = c.and2(eq, odd);
    let up = c.or2(gt, tie);
    let inc = c.bv(1 << 32, 80);
    let r = c.add(base, inc);
    c.ite(up, r, base)
}

// TRLC-LINKS: REQ-TC-103
/// `arith::acc_sat`.
pub fn acc_sat(c: &mut Ctx, a: T, f: MulFmt) -> T {
    if f.signed() {
        let (lo, hi): (i128, i128) = if f.frac {
            (-(1i128 << 63), (1i128 << 63) - 1)
        } else {
            (-(1i128 << 31), (1i128 << 31) - 1)
        };
        let lo = c.bv(lo as u128 & mask(80), 80);
        let hi = c.bv(hi as u128, 80);
        let below = c.slt(a, lo);
        let above = c.sgt(a, hi);
        let r = c.ite(above, hi, a);
        c.ite(below, lo, r)
    } else {
        let hi: u128 = if f.frac { (1 << 64) - 1 } else { (1 << 32) - 1 };
        let hi = c.bv(hi, 80);
        let above = c.ugt(a, hi);
        c.ite(above, hi, a)
    }
}

// TRLC-LINKS: REQ-TC-103
/// `arith::acc_extract`.
pub fn acc_extract(c: &mut Ctx, a: T, f: MulFmt) -> T {
    if f.frac {
        c.extract(63, 32, a)
    } else {
        c.extract(31, 0, a)
    }
}

/// The format and flags of a multiply-accumulate.
#[derive(Clone, Copy, Debug)]
pub struct MacMode {
    pub f: MulFmt,
    pub sub: bool,
    pub rnd: bool,
}

// TRLC-LINKS: REQ-TC-103
/// `arith::mac` of the accumulator and the two factors `(acc, x, y)`.
pub fn mac(c: &mut Ctx, axy: (T, T, T), m: MacMode) -> T {
    let (a, x, y) = axy;
    let p = mul_product(c, (x, y), m.f);
    let r = if m.sub { c.sub(a, p) } else { c.add(a, p) };
    if m.rnd {
        acc_rnd(c, r, m.f)
    } else {
        r
    }
}

// --- fixed-point ALU ---------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-103
fn sat_add_signed(c: &mut Ctx, xy: (T, T), sub: bool) -> T {
    let xe = c.sext(xy.0, 1);
    let ye = c.sext(xy.1, 1);
    let s = if sub { c.sub(xe, ye) } else { c.add(xe, ye) };
    let max = c.bv(0x7FFF_FFFF, 33);
    let min = c.bv(0x1_8000_0000, 33);
    let above = c.sgt(s, max);
    let below = c.slt(s, min);
    let r = c.extract(31, 0, s);
    let (mx, mn) = (c.bv(0x7FFF_FFFF, 32), c.bv(0x8000_0000, 32));
    let r = c.ite(above, mx, r);
    c.ite(below, mn, r)
}

// TRLC-LINKS: REQ-TC-103
fn add32(c: &mut Ctx, xy: (T, T), sat: bool) -> T {
    if sat {
        sat_add_signed(c, xy, false)
    } else {
        c.add(xy.0, xy.1)
    }
}

// TRLC-LINKS: REQ-TC-103
fn sub32(c: &mut Ctx, xy: (T, T), sat: bool) -> T {
    if sat {
        sat_add_signed(c, xy, true)
    } else {
        c.sub(xy.0, xy.1)
    }
}

// TRLC-LINKS: REQ-TC-103
fn neg32(c: &mut Ctx, x: T, sat: bool) -> T {
    let z = c.bv(0, 32);
    sub32(c, (z, x), sat)
}

// TRLC-LINKS: REQ-TC-103
fn is_neg(c: &mut Ctx, x: T) -> T {
    let w = c.width(x);
    c.bit(x, w - 1)
}

// TRLC-LINKS: REQ-TC-103
/// `arith::lshift` with a 32-bit signed amount.
fn lshift(c: &mut Ctx, x: T, by: T) -> T {
    let zero = c.bv(0, 32);
    let k31 = c.bv(31, 32);
    let km31 = c.bv((-31i32) as u32 as u128, 32);
    let ge0 = c.sge(by, zero);
    let le31 = c.sle(by, k31);
    let lt0 = c.slt(by, zero);
    let gem31 = c.sge(by, km31);
    let left = c.and2(ge0, le31);
    let right = c.and2(lt0, gem31);
    let l = c.shl(x, by);
    let nb = c.neg(by);
    let r = c.lshr(x, nb);
    let r = c.ite(right, r, zero);
    c.ite(left, l, r)
}

// TRLC-LINKS: REQ-TC-103
/// `arith::ashift` with a 32-bit signed amount.
fn ashift(c: &mut Ctx, x: T, by: T) -> T {
    let zero = c.bv(0, 32);
    let k31 = c.bv(31, 32);
    let km31 = c.bv((-31i32) as u32 as u128, 32);
    let ge0 = c.sge(by, zero);
    let le31 = c.sle(by, k31);
    let lt0 = c.slt(by, zero);
    let gem31 = c.sge(by, km31);
    let left = c.and2(ge0, le31);
    let right = c.and2(lt0, gem31);
    let l = c.shl(x, by);
    let nb = c.neg(by);
    let rr = c.ashr(x, nb);
    let fill = c.ashr(x, k31);
    // by < -31 fills with the sign, by > 31 gives 0.
    let out = c.ite(lt0, fill, zero);
    let mid = c.ite(right, rr, out);
    c.ite(left, l, mid)
}

// TRLC-LINKS: REQ-TC-103
fn clz32(c: &mut Ctx, x: T) -> T {
    let mut r = c.bv(32, 32);
    for k in 0..32u32 {
        // Highest set bit k gives 31 - k leading zeros; scan upwards so the highest wins.
        let b = c.bit(x, k);
        let v = c.bv((31 - k) as u128, 32);
        r = c.ite(b, v, r);
    }
    r
}

// TRLC-LINKS: REQ-TC-103
/// Quotient and remainder with the `arith` conventions. A constant power-of-two divisor is
/// encoded with shifts (the same function, much cheaper for a SAT solver; checked against
/// the interpreter in the tests).
fn divrem(c: &mut Ctx, xy: (T, T), signed: bool) -> (T, T) {
    if let Some(r) = divrem_pow2(c, xy, signed) {
        return r;
    }
    let (x, y) = xy;
    if signed {
        sdivrem(c, x, y)
    } else {
        (c.udiv(x, y), c.urem(x, y))
    }
}

// TRLC-LINKS: REQ-TC-103
/// [`divrem`] by a constant power of two, when the shift encoding applies.
fn divrem_pow2(c: &mut Ctx, xy: (T, T), signed: bool) -> Option<(T, T)> {
    let (x, y) = xy;
    let w = c.width(x);
    let v = c.konst(y)?;
    if v == 0 || v & (v - 1) != 0 {
        return None;
    }
    let k = v.trailing_zeros();
    if !signed {
        let kk = c.bv(k as u128, w);
        let m = c.bv(v - 1, w);
        return Some((c.lshr(x, kk), c.band(x, m)));
    }
    if k > w - 2 {
        return None;
    }
    if k == 0 {
        return Some((x, c.bv(0, w)));
    }
    Some(sdivrem_pow2(c, x, k))
}

// TRLC-LINKS: REQ-TC-103
/// Signed division by `2^k`: round toward zero by adding `2^k - 1` to negative dividends
/// before shifting.
fn sdivrem_pow2(c: &mut Ctx, x: T, k: u32) -> (T, T) {
    let w = c.width(x);
    let sh = c.bv((w - 1) as u128, w);
    let sign = c.ashr(x, sh);
    let r = c.bv((w - k) as u128, w);
    let bias = c.lshr(sign, r);
    let t = c.add(x, bias);
    let kk = c.bv(k as u128, w);
    let q = c.ashr(t, kk);
    let back = c.shl(q, kk);
    (q, c.sub(x, back))
}

// TRLC-LINKS: REQ-TC-103
fn sdivrem(c: &mut Ctx, x: T, y: T) -> (T, T) {
    let nx = is_neg(c, x);
    let ny = is_neg(c, y);
    let mx = c.neg(x);
    let my = c.neg(y);
    let ax = c.ite(nx, mx, x);
    let ay = c.ite(ny, my, y);
    let q = c.udiv(ax, ay);
    let r = c.urem(ax, ay);
    let sd = c.ne(nx, ny);
    let nq = c.neg(q);
    let nr = c.neg(r);
    (c.ite(sd, nq, q), c.ite(nx, nr, r))
}

// TRLC-LINKS: REQ-TC-103
fn scalar(c: &mut Ctx, p: PureApp) -> T {
    match p.rt {
        Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::I1 => scalar32(c, p),
        Type::Ptr(_) => p.args[0],
        Type::I64 | Type::U64 => scalar64(c, p),
        Type::F32 => scalar_f32(c, p),
        Type::F40 => scalar_f40(c, p),
        Type::F64 => scalar_f64(c, p),
        _ => uf(c, p),
    }
}

// TRLC-LINKS: REQ-TC-103
/// A term as 32 bits (zero-extended or truncated).
fn w32(c: &mut Ctx, x: T) -> T {
    let w = c.width(x);
    if w < 32 {
        c.zext(x, 32 - w)
    } else if w > 32 {
        c.extract(31, 0, x)
    } else {
        x
    }
}

// TRLC-LINKS: REQ-TC-103
fn scalar32(c: &mut Ctx, p: PureApp) -> T {
    let x = w32(c, p.args[0]);
    let y = match p.args.get(1) {
        Some(v) => w32(c, *v),
        None => c.bv(0, 32),
    };
    let Some(r) = op32(c, p, (x, y)) else {
        return uf(c, p);
    };
    if p.rt == Type::I1 {
        c.extract(0, 0, r)
    } else {
        r
    }
}

// TRLC-LINKS: REQ-TC-103
fn signed32(t: Type) -> bool {
    matches!(t, Type::I32 | Type::Q31)
}

// TRLC-LINKS: REQ-TC-103
/// A 32-bit (or `i1`) operation on `(x, y)`; `None` for an uninterpreted one.
fn op32(c: &mut Ctx, p: PureApp, xy: (T, T)) -> Option<T> {
    use Opcode::*;
    Some(match p.inst.op {
        Add | Sub => addsub32(c, p, xy),
        Mul | Div | Rem => muldiv32(c, p, xy),
        Neg | Abs => negabs32(c, p, xy.0),
        Min | Max | Clip => minmax32(c, p, xy),
        And | Or | Xor | Not => bits32(c, p, xy),
        Shl | Shr | Rotl | Clz => shift32(c, p, xy),
        _ => return None,
    })
}

// TRLC-LINKS: REQ-TC-103
fn addsub32(c: &mut Ctx, p: PureApp, xy: (T, T)) -> T {
    let (x, y) = xy;
    let sat = p.inst.flags.sat;
    let unsigned_sat = matches!(p.rt, Type::U32 | Type::UQ32) && sat;
    match (p.inst.op, unsigned_sat) {
        (Opcode::Add, true) => {
            let s = c.add(x, y);
            let ov = c.ult(s, x);
            let m = c.bv(0xFFFF_FFFF, 32);
            c.ite(ov, m, s)
        }
        (Opcode::Sub, true) => {
            let s = c.sub(x, y);
            let un = c.ult(x, y);
            let z = c.bv(0, 32);
            c.ite(un, z, s)
        }
        (Opcode::Add, false) => add32(c, xy, sat),
        _ => sub32(c, xy, sat),
    }
}

// TRLC-LINKS: REQ-TC-103
fn muldiv32(c: &mut Ctx, p: PureApp, xy: (T, T)) -> T {
    let signed = signed32(p.rt);
    match p.inst.op {
        Opcode::Mul if p.rt.is_fract() => mul_fract32(c, p, xy),
        Opcode::Mul => c.mul(xy.0, xy.1),
        Opcode::Div => divrem(c, xy, signed).0,
        _ => divrem(c, xy, signed).1,
    }
}

// TRLC-LINKS: REQ-TC-103
/// A fractional multiply through the accumulator.
fn mul_fract32(c: &mut Ctx, p: PureApp, xy: (T, T)) -> T {
    let f = if p.rt == Type::UQ32 {
        MulFmt::UUF
    } else {
        MulFmt::SSF
    };
    let z = c.bv(0, 80);
    let mode = MacMode {
        f,
        sub: false,
        rnd: p.inst.flags.rnd,
    };
    let acc = mac(c, (z, xy.0, xy.1), mode);
    let acc = if p.inst.flags.sat {
        acc_sat(c, acc, f)
    } else {
        acc
    };
    acc_extract(c, acc, f)
}

// TRLC-LINKS: REQ-TC-103
fn negabs32(c: &mut Ctx, p: PureApp, x: T) -> T {
    let sat = p.inst.flags.sat;
    if p.inst.op == Opcode::Neg {
        return neg32(c, x, sat);
    }
    let n = is_neg(c, x);
    let m = neg32(c, x, sat);
    c.ite(n, m, x)
}

// TRLC-LINKS: REQ-TC-103
fn minmax32(c: &mut Ctx, p: PureApp, xy: (T, T)) -> T {
    if p.inst.op == Opcode::Clip {
        return clip32(c, xy);
    }
    let (x, y) = xy;
    let signed = signed32(p.rt);
    let lt = if signed { c.slt(x, y) } else { c.ult(x, y) };
    if p.inst.op == Opcode::Min {
        return c.ite(lt, x, y);
    }
    let gt = if signed { c.sgt(x, y) } else { c.ugt(x, y) };
    c.ite(gt, x, y)
}

// TRLC-LINKS: REQ-TC-103
fn clip32(c: &mut Ctx, xy: (T, T)) -> T {
    let xe = c.sext(xy.0, 2);
    let ye = c.sext(xy.1, 2);
    let ny = is_neg(c, ye);
    let neg_ye = c.neg(ye);
    let ay = c.ite(ny, neg_ye, ye);
    let nx = is_neg(c, xe);
    let mxe = c.neg(xe);
    let ax = c.ite(nx, mxe, xe);
    let inside = c.slt(ax, ay);
    let may = c.neg(ay);
    let lim = c.ite(nx, may, ay);
    let r = c.ite(inside, xe, lim);
    c.extract(31, 0, r)
}

// TRLC-LINKS: REQ-TC-103
fn bits32(c: &mut Ctx, p: PureApp, xy: (T, T)) -> T {
    let (x, y) = xy;
    match p.inst.op {
        Opcode::And => c.band(x, y),
        Opcode::Or => c.bor(x, y),
        Opcode::Xor => c.bxor(x, y),
        _ if p.rt == Type::I1 => {
            let one = c.bv(1, 32);
            c.bxor(x, one)
        }
        _ => c.bnot(x),
    }
}

// TRLC-LINKS: REQ-TC-103
fn shift32(c: &mut Ctx, p: PureApp, xy: (T, T)) -> T {
    let (x, y) = xy;
    match p.inst.op {
        Opcode::Shl => lshift(c, x, y),
        Opcode::Shr if signed32(p.rt) => {
            let n = c.neg(y);
            ashift(c, x, n)
        }
        Opcode::Shr => {
            let n = c.neg(y);
            lshift(c, x, n)
        }
        Opcode::Rotl => rotl32(c, x, y),
        _ => clz32(c, x),
    }
}

// TRLC-LINKS: REQ-TC-103
fn rotl32(c: &mut Ctx, x: T, y: T) -> T {
    let k = c.bv(31, 32);
    let r = c.band(y, k);
    let l = c.shl(x, r);
    let k32 = c.bv(32, 32);
    let rs = c.sub(k32, r);
    let h = c.lshr(x, rs);
    c.bor(l, h)
}

// TRLC-LINKS: REQ-TC-103
fn scalar64(c: &mut Ctx, p: PureApp) -> T {
    use Opcode::*;
    let x = p.args[0];
    let y = match p.args.get(1) {
        Some(v) => c.resize(*v, 64, false),
        None => c.bv(0, 64),
    };
    match p.inst.op {
        Add | Sub | Mul | Div | Rem | Neg | Abs => arith64(c, p, (x, y)),
        _ => logic64(c, p, (x, y)),
    }
}

// TRLC-LINKS: REQ-TC-103
fn arith64(c: &mut Ctx, p: PureApp, xy: (T, T)) -> T {
    let (x, y) = xy;
    let signed = p.rt == Type::I64;
    match p.inst.op {
        Opcode::Add => c.add(x, y),
        Opcode::Sub => c.sub(x, y),
        Opcode::Mul => c.mul(x, y),
        Opcode::Div => divrem(c, xy, signed).0,
        Opcode::Rem => divrem(c, xy, signed).1,
        Opcode::Neg => c.neg(x),
        _ => {
            let n = is_neg(c, x);
            let m = c.neg(x);
            c.ite(n, m, x)
        }
    }
}

// TRLC-LINKS: REQ-TC-103
fn logic64(c: &mut Ctx, p: PureApp, xy: (T, T)) -> T {
    use Opcode::*;
    let (x, y) = xy;
    match p.inst.op {
        Min | Max => minmax64(c, p, xy),
        And => c.band(x, y),
        Or => c.bor(x, y),
        Xor => c.bxor(x, y),
        Not => c.bnot(x),
        Shl | Shr => shift64(c, p, xy),
        _ => uf(c, p),
    }
}

// TRLC-LINKS: REQ-TC-103
fn minmax64(c: &mut Ctx, p: PureApp, xy: (T, T)) -> T {
    let (x, y) = xy;
    let signed = p.rt == Type::I64;
    let lt = if signed { c.slt(x, y) } else { c.ult(x, y) };
    let gt = if signed { c.sgt(x, y) } else { c.ugt(x, y) };
    if p.inst.op == Opcode::Min {
        c.ite(lt, x, y)
    } else {
        c.ite(gt, x, y)
    }
}

// TRLC-LINKS: REQ-TC-103
fn shift64(c: &mut Ctx, p: PureApp, xy: (T, T)) -> T {
    let (x, y) = xy;
    let k = c.bv(63, 64);
    let s = c.band(y, k);
    match (p.inst.op, p.rt == Type::I64) {
        (Opcode::Shl, _) => c.shl(x, s),
        (_, true) => c.ashr(x, s),
        _ => c.lshr(x, s),
    }
}

// TRLC-LINKS: REQ-TC-103
fn scalar_f32(c: &mut Ctx, p: PureApp) -> T {
    use Opcode::*;
    let x = f32_to_40(c, p.args[0]);
    let y = match p.args.get(1) {
        Some(v) => f32_to_40(c, *v),
        None => c.bv(0, 40),
    };
    match p.inst.op {
        Neg | Abs | Min | Max | Copysign => {
            let r40 = fbitop(c, p.inst.op, (x, y, B32));
            c.extract(39, 8, r40)
        }
        Clip => fclip32(c, (x, y)),
        _ => uf(c, p),
    }
}

// TRLC-LINKS: REQ-TC-103
/// `f32` clip of the 40-bit patterns `(x, y)`.
fn fclip32(c: &mut Ctx, xy: (T, T)) -> T {
    let (x, y) = xy;
    let b = B32;
    let ay = fabs(c, y, b);
    let ax = fabs(c, x, b);
    let o = fcmp(c, (ax, ay), b);
    let px = fpass(c, x, b);
    let cs = fcopysign(c, (ay, x), b);
    let px = c.extract(39, 8, px);
    let cs = c.extract(39, 8, cs);
    let r = c.ite(o.lt, px, cs);
    let nan = c.bv(0xFFFF_FFFF, 32);
    c.ite(o.un, nan, r)
}

// TRLC-LINKS: REQ-TC-103
fn scalar_f40(c: &mut Ctx, p: PureApp) -> T {
    use Opcode::*;
    let x = p.args[0];
    let y = p.args.get(1).copied().unwrap_or_else(|| c.bv(0, 40));
    match p.inst.op {
        Neg | Abs | Min | Max | Copysign => fbitop(c, p.inst.op, (x, y, B40)),
        _ => uf(c, p),
    }
}

// TRLC-LINKS: REQ-TC-103
/// The bit-level float operations on 40-bit patterns `(x, y)` at boundary `b`.
fn fbitop(c: &mut Ctx, op: Opcode, xyb: (T, T, Bnd)) -> T {
    let (x, y, b) = xyb;
    match op {
        Opcode::Neg => fneg(c, x, b),
        Opcode::Abs => fabs(c, x, b),
        Opcode::Min => fmin(c, (x, y), b),
        Opcode::Max => fmax(c, (x, y), b),
        _ => fcopysign(c, (x, y), b),
    }
}

// TRLC-LINKS: REQ-TC-103
fn scalar_f64(c: &mut Ctx, p: PureApp) -> T {
    let a = p.args;
    let s = c.bv(1 << 63, 64);
    let ns = c.bnot(s);
    match p.inst.op {
        Opcode::Neg => c.bxor(a[0], s),
        Opcode::Abs => c.band(a[0], ns),
        Opcode::Copysign => {
            let m = c.band(a[0], ns);
            let sg = c.band(a[1], s);
            c.bor(m, sg)
        }
        _ => uf(c, p),
    }
}

// --- floats at the bit level -----------------------------------------------------------

/// The 40-bit input mask of a rounding boundary (`arith::Boundary::input_mask`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Bnd(u128);
pub const B32: Bnd = Bnd(0xFF_FFFF_FF00);
pub const B40: Bnd = Bnd(0xFF_FFFF_FFFF);

const NAN40: u128 = 0xFF_FFFF_FFFF;

// TRLC-LINKS: REQ-TC-103
pub fn f32_to_40(c: &mut Ctx, w: T) -> T {
    let z = c.bv(0, 8);
    c.concat(w, z)
}

struct Unp {
    m: T,
    neg: T,
    zero: T,
    nan: T,
}

// TRLC-LINKS: REQ-TC-103
fn unpack(c: &mut Ctx, x: T, b: Bnd) -> Unp {
    let k = c.bv(b.0, 40);
    let m = c.band(x, k);
    let neg = c.bit(m, 39);
    let e = c.extract(38, 31, m);
    let f = c.extract(30, 0, m);
    let e0 = c.bv(0, 8);
    let e255 = c.bv(255, 8);
    let f0 = c.bv(0, 31);
    let zero = c.eq(e, e0);
    let emax = c.eq(e, e255);
    let fz = c.eq(f, f0);
    let fnz = c.not(fz);
    let nan = c.and2(emax, fnz);
    Unp { m, neg, zero, nan }
}

// TRLC-LINKS: REQ-TC-103
fn pack_zero(c: &mut Ctx, neg: T) -> T {
    let s = c.bv(1 << 39, 40);
    let z = c.bv(0, 40);
    c.ite(neg, s, z)
}

// TRLC-LINKS: REQ-TC-103
pub fn fneg(c: &mut Ctx, x: T, b: Bnd) -> T {
    let u = unpack(c, x, b);
    let nn = c.not(u.neg);
    let pz = pack_zero(c, nn);
    let s = c.bv(1 << 39, 40);
    let f = c.bxor(u.m, s);
    let r = c.ite(u.zero, pz, f);
    let nan = c.bv(NAN40, 40);
    c.ite(u.nan, nan, r)
}

// TRLC-LINKS: REQ-TC-103
pub fn fabs(c: &mut Ctx, x: T, b: Bnd) -> T {
    let u = unpack(c, x, b);
    let s = c.bv(!(1u128 << 39) & NAN40, 40);
    let f = c.band(u.m, s);
    let z = c.bv(0, 40);
    let r = c.ite(u.zero, z, f);
    let nan = c.bv(NAN40, 40);
    c.ite(u.nan, nan, r)
}

// TRLC-LINKS: REQ-TC-103
pub fn fpass(c: &mut Ctx, x: T, b: Bnd) -> T {
    let u = unpack(c, x, b);
    let pz = pack_zero(c, u.neg);
    let r = c.ite(u.zero, pz, u.m);
    let nan = c.bv(NAN40, 40);
    c.ite(u.nan, nan, r)
}

/// The outcome of `arith::fcmp`: less, equal, greater (as Booleans) or unordered.
#[derive(Clone, Copy, Debug)]
pub struct Ord3 {
    pub lt: T,
    pub eq: T,
    pub gt: T,
    pub un: T,
}

// TRLC-LINKS: REQ-TC-103
pub fn fcmp(c: &mut Ctx, xy: (T, T), b: Bnd) -> Ord3 {
    let (x, y) = xy;
    let a = unpack(c, x, b);
    let d = unpack(c, y, b);
    let un = c.or2(a.nan, d.nan);
    let ma = c.extract(38, 0, a.m);
    let md = c.extract(38, 0, d.m);
    // Sign classes: negative, zero, positive (zero ignores the sign).
    let class = |c: &mut Ctx, u: &Unp| -> (T, T) {
        let nz = c.not(u.zero);
        let n = c.and2(u.neg, nz);
        let nn = c.not(u.neg);
        let p = c.and2(nn, nz);
        (n, p)
    };
    let (na, pa) = class(c, &a);
    let (nd, pd) = class(c, &d);
    let zd_or_pd = c.or2(d.zero, pd);
    let l1 = c.and2(na, zd_or_pd);
    let l2 = c.and2(a.zero, pd);
    let mlt = c.ult(ma, md);
    let mgt = c.ugt(ma, md);
    let l3 = c.and(&[pa, pd, mlt]);
    let l4 = c.and(&[na, nd, mgt]);
    let lt_raw = c.or(&[l1, l2, l3, l4]);
    let za_or_pa = c.or2(a.zero, pa);
    let g1 = c.and2(nd, za_or_pa);
    let g2 = c.and2(d.zero, pa);
    let g3 = c.and(&[pa, pd, mgt]);
    let g4 = c.and(&[na, nd, mlt]);
    let gt_raw = c.or(&[g1, g2, g3, g4]);
    let nun = c.not(un);
    let lt = c.and2(nun, lt_raw);
    let gt = c.and2(nun, gt_raw);
    let nlt = c.not(lt_raw);
    let ngt = c.not(gt_raw);
    let eq = c.and(&[nun, nlt, ngt]);
    Ord3 { lt, eq, gt, un }
}

// TRLC-LINKS: REQ-TC-103
pub fn fmin(c: &mut Ctx, xy: (T, T), b: Bnd) -> T {
    let (x, y) = xy;
    let a = unpack(c, x, b);
    let d = unpack(c, y, b);
    let both = c.and2(a.zero, d.zero);
    let n = c.or2(a.neg, d.neg);
    let z = pack_zero(c, n);
    let o = fcmp(c, (x, y), b);
    let px = fpass(c, x, b);
    let py = fpass(c, y, b);
    let r = c.ite(o.lt, px, py);
    let nan = c.bv(NAN40, 40);
    let r = c.ite(o.un, nan, r);
    c.ite(both, z, r)
}

// TRLC-LINKS: REQ-TC-103
pub fn fmax(c: &mut Ctx, xy: (T, T), b: Bnd) -> T {
    let (x, y) = xy;
    let a = unpack(c, x, b);
    let d = unpack(c, y, b);
    let both = c.and2(a.zero, d.zero);
    let n = c.and2(a.neg, d.neg);
    let z = pack_zero(c, n);
    let o = fcmp(c, (x, y), b);
    let px = fpass(c, x, b);
    let py = fpass(c, y, b);
    let r = c.ite(o.gt, px, py);
    let nan = c.bv(NAN40, 40);
    let r = c.ite(o.un, nan, r);
    c.ite(both, z, r)
}

// TRLC-LINKS: REQ-TC-103
pub fn fcopysign(c: &mut Ctx, xy: (T, T), b: Bnd) -> T {
    let (x, y) = xy;
    let a = unpack(c, x, b);
    let d = unpack(c, y, b);
    let ys = c.bit(y, 39);
    let z = pack_zero(c, ys);
    let mag = c.bv(!(1u128 << 39) & NAN40, 40);
    let s = c.bv(1 << 39, 40);
    let m = c.band(a.m, mag);
    let sg = c.band(y, s);
    let r = c.bor(m, sg);
    let r = c.ite(a.zero, z, r);
    let nan = c.bv(NAN40, 40);
    let anynan = c.or2(a.nan, d.nan);
    c.ite(anynan, nan, r)
}

// TRLC-LINKS: REQ-TC-103
/// `interp::compare` of `(x, y)` of type `t` as a Boolean.
pub fn compare(c: &mut Ctx, cond: Cond, xyt: (T, T, Type)) -> T {
    let (x, y, t) = xyt;
    if t == Type::F64 {
        let k = format!("uf.fcmp64.{}", cond.name());
        return c.app(&k, &[x, y], Sort::Bool);
    }
    let o = ord3(c, xyt);
    holds(c, cond, o)
}

// TRLC-LINKS: REQ-TC-103
/// The order of `(x, y)` of a type other than `f64`.
fn ord3(c: &mut Ctx, xyt: (T, T, Type)) -> Ord3 {
    let (x, y, t) = xyt;
    match t {
        Type::F32 => {
            let a = f32_to_40(c, x);
            let b = f32_to_40(c, y);
            fcmp(c, (a, b), B32)
        }
        Type::F40 => fcmp(c, (x, y), B40),
        _ => {
            let signed = matches!(t, Type::I32 | Type::Q31 | Type::I64);
            let lt = if signed { c.slt(x, y) } else { c.ult(x, y) };
            let gt = if signed { c.sgt(x, y) } else { c.ugt(x, y) };
            let eq = c.eq(x, y);
            let un = c.ff();
            Ord3 { lt, eq, gt, un }
        }
    }
}

// TRLC-LINKS: REQ-TC-103
/// Whether `cond` holds for the order `o`.
fn holds(c: &mut Ctx, cond: Cond, o: Ord3) -> T {
    match cond {
        Cond::Eq => o.eq,
        Cond::Ne => c.not(o.eq),
        Cond::Lt => o.lt,
        Cond::Gt => o.gt,
        Cond::Le => c.or2(o.lt, o.eq),
        Cond::Ge => c.or2(o.gt, o.eq),
    }
}

// TRLC-LINKS: REQ-TC-103
/// `interp::convert` of the operand of a `conv`: exact for integer, fractional and
/// `f32 -> f40` conversions; conversions that round are uninterpreted.
pub fn convert(c: &mut Ctx, p: PureApp) -> T {
    let (v, from, to) = (p.args[0], p.tys[0], p.rt);
    if from == to {
        return v;
    }
    if let Some(r) = convert_exact(c, v, (from, to)) {
        return r;
    }
    if let Some(r) = convert_fract(c, v, (from, to)) {
        return r;
    }
    uf(
        c,
        PureApp {
            args: &[v],
            tys: &[from],
            ..p
        },
    )
}

// TRLC-LINKS: REQ-TC-103
/// Integer conversions (extension or truncation through 64 bits), to `i1`, and `f32 -> f40`.
fn convert_exact(c: &mut Ctx, v: T, ft: (Type, Type)) -> Option<T> {
    use Type::*;
    let int = |t: Type| matches!(t, I1 | I32 | U32 | I64 | U64);
    let signed = ft.0 == I32;
    match ft {
        (_, I1) => {
            let z = c.bv(0, c.width(v));
            let nz = c.ne(v, z);
            Some(c.b2bv(nz, 1))
        }
        (f, I32 | U32) if int(f) => {
            let e = c.resize(v, 64, signed);
            Some(c.extract(31, 0, e))
        }
        (f, I64 | U64) if int(f) => Some(c.resize(v, 64, signed)),
        (F32, F40) => {
            let x = f32_to_40(c, v);
            Some(fpass(c, x, B32))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-103
/// Conversions between integers and the fractional types.
fn convert_fract(c: &mut Ctx, v: T, ft: (Type, Type)) -> Option<T> {
    use Type::*;
    match ft {
        (I32, Q31) => Some(i32_to_q31(c, v)),
        (Q31, I32) => {
            let mn = c.bv(0x8000_0000, 32);
            let e = c.eq(v, mn);
            let (a, z) = (c.bv(0xFFFF_FFFF, 32), c.bv(0, 32));
            Some(c.ite(e, a, z))
        }
        (I32, UQ32) => {
            let z = c.bv(0, 32);
            let p = c.sgt(v, z);
            let m = c.bv(0xFFFF_FFFF, 32);
            Some(c.ite(p, m, z))
        }
        (UQ32, I32) => Some(c.bv(0, 32)),
        (Q31, UQ32) => {
            let z = c.bv(0, 32);
            let n = c.slt(v, z);
            let one = c.bv(1, 32);
            let s = c.shl(v, one);
            Some(c.ite(n, z, s))
        }
        (UQ32, Q31) => {
            let one = c.bv(1, 32);
            Some(c.lshr(v, one))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-103
fn i32_to_q31(c: &mut Ctx, v: T) -> T {
    let z = c.bv(0, 32);
    let is0 = c.eq(v, z);
    let neg = c.slt(v, z);
    let (mn, mx) = (c.bv(0x8000_0000, 32), c.bv(0x7FFF_FFFF, 32));
    let r = c.ite(neg, mn, mx);
    c.ite(is0, z, r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::Op;
    use repo_policy::needs::{have, SOLVERS};
    use sir::{Flags, Scalar};
    use std::collections::HashMap;

    /// The operation of a test instruction.
    #[derive(Clone)]
    struct OpSpec {
        op: Opcode,
        flags: Flags,
        imm: Imm,
    }

    fn spec(op: Opcode, flags: Flags, imm: Imm) -> OpSpec {
        OpSpec { op, flags, imm }
    }

    fn plain(op: Opcode) -> OpSpec {
        spec(op, Flags::default(), Imm::None)
    }

    fn flags(sat: bool, rnd: bool) -> Flags {
        Flags {
            sat,
            rnd,
            ..Flags::default()
        }
    }

    fn inst(o: &OpSpec, n: usize, t: Type) -> Inst {
        Inst {
            result: Some(sir::Value(0)),
            ty: Some(t),
            op: o.op,
            flags: o.flags,
            imm: o.imm.clone(),
            args: (0..n as u32).map(sir::Value).collect(),
        }
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn word(&mut self) -> u128 {
            const EDGE: [u32; 12] = [
                0,
                1,
                2,
                31,
                32,
                0x7FFF_FFFF,
                0x8000_0000,
                0x8000_0001,
                0xFFFF_FFFF,
                0xFFFF_FFE0,
                0x3F80_0000,
                0x7FC0_0000,
            ];
            let r = self.next();
            match r % 4 {
                0 => EDGE[(r >> 8) as usize % EDGE.len()] as u128,
                1 => (r >> 32) as u32 as u128 >> ((r >> 8) % 32),
                _ => (r >> 16) as u32 as u128,
            }
        }
        fn val(&mut self, t: Type) -> u128 {
            let w = width(t);
            let mut v = 0u128;
            let mut k = 0;
            while k < w {
                v |= self.word() << k;
                k += 32;
            }
            v & mask(w)
        }
    }

    /// The operand values and widths of a term, and its own width.
    struct Operands {
        a: Vec<u128>,
        aw: Vec<u32>,
        w: u32,
    }

    fn bv_width(s: Sort) -> u32 {
        match s {
            Sort::Bv(w) => w,
            _ => 1,
        }
    }

    /// A small term evaluator, so that the symbolic encoding is checked without a solver
    /// (the solver check below confirms that the printed SMT-LIB agrees with it).
    struct Eval<'a> {
        c: &'a Ctx,
        env: &'a HashMap<String, u128>,
        memo: HashMap<T, u128>,
    }

    impl Eval<'_> {
        fn go(&mut self, t: T) -> u128 {
            if let Some(v) = self.memo.get(&t) {
                return *v;
            }
            let c = self.c;
            let a: Vec<u128> = c.args(t).iter().map(|x| self.go(*x)).collect();
            let aw: Vec<u32> = c.args(t).iter().map(|x| bv_width(c.sort(*x))).collect();
            let x = Operands {
                a,
                aw,
                w: bv_width(c.sort(t)),
            };
            let r = match c.op(t) {
                Op::Const(v) => *v,
                Op::Var(n) => self.env[n],
                o => apply(o, &x),
            };
            self.memo.insert(t, r);
            r
        }
    }

    fn eval(c: &Ctx, t: T, env: &HashMap<String, u128>) -> u128 {
        Eval {
            c,
            env,
            memo: HashMap::new(),
        }
        .go(t)
    }

    fn apply(op: &Op, x: &Operands) -> u128 {
        match op {
            Op::Not | Op::And | Op::Or | Op::Eq | Op::Ite => apply_logic(op, &x.a),
            Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::BNot => apply_arith(op, x),
            Op::BAnd | Op::BOr | Op::BXor | Op::Shl | Op::Lshr | Op::Ashr => apply_bits(op, x),
            Op::Udiv | Op::Urem | Op::Ult | Op::Ule | Op::Slt | Op::Sle => apply_divcmp(op, x),
            _ => apply_ext(op, x),
        }
    }

    fn apply_logic(op: &Op, a: &[u128]) -> u128 {
        match op {
            Op::Not => (a[0] == 0) as u128,
            Op::And => a.iter().all(|x| *x != 0) as u128,
            Op::Or => a.iter().any(|x| *x != 0) as u128,
            Op::Eq => (a[0] == a[1]) as u128,
            _ if a[0] != 0 => a[1],
            _ => a[2],
        }
    }

    fn apply_arith(op: &Op, x: &Operands) -> u128 {
        let (a, m) = (&x.a, mask(x.w));
        match op {
            Op::Add => a[0].wrapping_add(a[1]) & m,
            Op::Sub => a[0].wrapping_sub(a[1]) & m,
            Op::Mul => a[0].wrapping_mul(a[1]) & m,
            Op::Neg => a[0].wrapping_neg() & m,
            _ => !a[0] & m,
        }
    }

    fn apply_bits(op: &Op, x: &Operands) -> u128 {
        let (a, w, m) = (&x.a, x.w, mask(x.w));
        match op {
            Op::BAnd => a[0] & a[1],
            Op::BOr => a[0] | a[1],
            Op::BXor => a[0] ^ a[1],
            Op::Shl | Op::Lshr if a[1] >= w as u128 => 0,
            Op::Shl => (a[0] << a[1]) & m,
            Op::Lshr => a[0] >> a[1],
            _ => (crate::term::signed(a[0], w) >> a[1].min(w as u128 - 1)) as u128 & m,
        }
    }

    fn apply_divcmp(op: &Op, x: &Operands) -> u128 {
        let (a, aw, m) = (&x.a, &x.aw, mask(x.w));
        let sg = |k: usize| crate::term::signed(a[k], aw[k]);
        match op {
            Op::Udiv | Op::Urem => apply_div(op, a, m),
            Op::Ult => (a[0] < a[1]) as u128,
            Op::Ule => (a[0] <= a[1]) as u128,
            Op::Slt => (sg(0) < sg(1)) as u128,
            _ => (sg(0) <= sg(1)) as u128,
        }
    }

    fn apply_div(op: &Op, a: &[u128], m: u128) -> u128 {
        match op {
            Op::Udiv if a[1] == 0 => m,
            Op::Udiv => a[0] / a[1],
            Op::Urem if a[1] == 0 => a[0],
            _ => a[0] % a[1],
        }
    }

    fn apply_ext(op: &Op, x: &Operands) -> u128 {
        let (a, aw, m) = (&x.a, &x.aw, mask(x.w));
        match op {
            Op::Extract(_, lo) => (a[0] >> lo) & m,
            Op::Concat => (a[0] << aw[1]) | a[1],
            Op::Zext(_) => a[0],
            Op::Sext(_) => crate::term::signed(a[0], aw[0]) as u128 & m,
            o => panic!("eval {:?}", o),
        }
    }

    /// An instruction encoded on fresh variables `a0, a1, ..`.
    struct Encoded {
        i: Inst,
        c: Ctx,
        vars: Vec<T>,
        t: T,
    }

    fn encode(o: &OpSpec, tys: &[Type], rt: Type) -> Encoded {
        let i = inst(o, tys.len(), rt);
        let mut c = Ctx::new();
        let vars: Vec<T> = tys
            .iter()
            .enumerate()
            .map(|(k, t)| c.var(&format!("a{}", k), sort(*t)))
            .collect();
        let p = PureApp {
            inst: &i,
            args: &vars,
            tys,
            rt,
        };
        let t = pure(&mut c, p);
        Encoded { i, c, vars, t }
    }

    /// The printed SMT-LIB agrees with the evaluator: vars = ks implies t = got.
    fn solver_agrees(e: &Encoded, ks: &[u128], got: u128) {
        let mut c2 = e.c.clone();
        let mut asm = Vec::new();
        for (v, k) in e.vars.iter().zip(ks.iter()) {
            let w = c2.width(*v);
            let kk = c2.bv(*k, w);
            asm.push(c2.eq(*v, kk));
        }
        let w = c2.width(e.t);
        let g = c2.bv(got, w);
        asm.push(c2.ne(e.t, g));
        assert!(
            matches!(
                crate::solver::check(&c2, crate::solver::Query::new(&asm, &[], 20_000)),
                crate::solver::Answer::Unsat
            ),
            "solver disagrees on {:?} {:?}",
            e.i.op,
            ks
        );
    }

    /// Checks the encoding of `o` with operand types `sig.0` and result type `sig.1` on `n`
    /// random operands against the interpreter (and once through the solver).
    fn check_op(o: OpSpec, sig: (&[Type], Type), n: usize) {
        let (tys, rt) = sig;
        let e = encode(&o, tys, rt);
        let mut solver_checks = 1;
        let mut r = Rng(0x9E37_79B9_7F4A_7C15 ^ (o.op as u64) << 7 ^ rt.to_string().len() as u64);
        for _ in 0..n {
            let ks: Vec<u128> = tys.iter().map(|t| r.val(*t)).collect();
            let env = ks
                .iter()
                .enumerate()
                .map(|(k, v)| (format!("a{}", k), *v))
                .collect();
            let got = eval(&e.c, e.t, &env);
            if solver_checks > 0 && have(crate::solver::available(), SOLVERS) {
                solver_checks -= 1;
                solver_agrees(&e, &ks, got);
            }
            let vals: Vec<Val> = ks.iter().zip(tys).map(|(k, t)| to_val(*k, *t)).collect();
            let want = from_val(eval_pure(&e.i, (&vals, tys), rt));
            assert_eq!(got, want, "{:?} {:?} {:?} on {:x?}", o.op, o.flags, rt, ks);
        }
    }

    fn check_cmps(t: Type, n: usize) {
        for cnd in Cond::ALL {
            check_op(
                spec(Opcode::Cmp, Flags::default(), Imm::Cond(cnd)),
                (&[t, t], Type::I1),
                n,
            );
        }
    }

    fn check_int32_arith(t: Type, n: usize) {
        use Opcode::*;
        let sat = flags(true, false);
        for op in [Add, Sub] {
            check_op(plain(op), (&[t, t], t), n);
            check_op(spec(op, sat, Imm::None), (&[t, t], t), n);
        }
        for op in [Div, Rem, Min, Max, Clip, And, Or, Xor] {
            if !(t.is_fract() && matches!(op, Div | Rem)) {
                check_op(plain(op), (&[t, t], t), n);
            }
        }
        let fs = [
            flags(false, false),
            sat,
            flags(false, true),
            flags(true, true),
        ];
        let muls = if t.is_fract() { &fs[..] } else { &fs[..1] };
        for f in muls {
            check_op(spec(Mul, *f, Imm::None), (&[t, t], t), n);
        }
    }

    fn check_int32_unary(t: Type, n: usize) {
        use Opcode::*;
        for f in [flags(false, false), flags(true, false)] {
            check_op(spec(Neg, f, Imm::None), (&[t], t), n);
            check_op(spec(Abs, f, Imm::None), (&[t], t), n);
        }
        check_op(plain(Not), (&[t], t), n);
        for op in [Shl, Shr, Rotl] {
            check_op(plain(op), (&[t, Type::I32], t), n);
        }
        check_op(plain(Clz), (&[t], t), n);
        check_cmps(t, n);
    }

    fn check_int64(t: Type, n: usize) {
        use Opcode::*;
        for op in [Add, Sub, Mul, Div, Rem, Min, Max, And, Or, Xor] {
            check_op(plain(op), (&[t, t], t), n);
        }
        check_op(plain(Neg), (&[t], t), n);
        check_op(plain(Abs), (&[t], t), n);
        check_op(plain(Shl), (&[t, t], t), n);
        check_op(plain(Shr), (&[t, t], t), n);
        check_cmps(t, n);
    }

    fn check_bool_and_vector(n: usize) {
        use Opcode::*;
        for op in [And, Or, Xor] {
            check_op(plain(op), (&[Type::I1, Type::I1], Type::I1), n);
        }
        check_op(plain(Not), (&[Type::I1], Type::I1), n);
        let v = Type::V2(Scalar::I32);
        check_op(spec(Add, flags(true, false), Imm::None), (&[v, v], v), n);
        check_op(plain(Shl), (&[v, Type::I32], v), n);
        let vq = Type::V2(Scalar::Q31);
        check_op(spec(Mul, flags(true, true), Imm::None), (&[vq, vq], vq), n);
    }

    // TRLC-LINKS: REQ-TC-103
    #[test]
    fn integer_ops_match_interpreter() {
        let n = 1000;
        for t in [Type::I32, Type::U32, Type::Q31, Type::UQ32] {
            check_int32_arith(t, n);
            check_int32_unary(t, n);
        }
        for t in [Type::I64, Type::U64] {
            check_int64(t, n);
        }
        check_bool_and_vector(n);
    }

    /// `x op 2^k` against the interpreter on random `x`.
    fn check_pow2_division(op: Opcode, t: Type, k: u32) {
        let w = width(t);
        let i = inst(&plain(op), 2, t);
        let mut c = Ctx::new();
        let x = c.var("a0", sort(t));
        let y = c.bv(1u128 << k, w);
        let p = PureApp {
            inst: &i,
            args: &[x, y],
            tys: &[t, t],
            rt: t,
        };
        let term = pure(&mut c, p);
        let mut r = Rng(k as u64 * 977 + 13);
        for _ in 0..500 {
            let xv = r.val(t);
            let env = [("a0".to_string(), xv)].into_iter().collect();
            let got = eval(&c, term, &env);
            let vals = [to_val(xv, t), to_val(1u128 << k, t)];
            let want = from_val(eval_pure(&i, (&vals, &[t, t]), t));
            assert_eq!(got, want, "{:?} {} by 2^{} of {:x}", op, t, k, xv);
        }
    }

    // TRLC-LINKS: REQ-TC-103
    /// Division by constant powers of two (shift encoding) against the interpreter.
    #[test]
    fn constant_division_matches_interpreter() {
        for t in [Type::I32, Type::U32, Type::I64, Type::U64] {
            let ks = [0u32, 1, 3, 30, 31, 62, 63];
            for k in ks.into_iter().filter(|k| *k < width(t)) {
                check_pow2_division(Opcode::Div, t, k);
                check_pow2_division(Opcode::Rem, t, k);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-103
    #[test]
    fn conversions_and_selects_match_interpreter() {
        use Type::*;
        for (a, b) in [
            (I32, I64),
            (U32, I64),
            (I1, I32),
            (I32, I1),
            (I64, I32),
            (U64, U32),
            (I32, Q31),
            (Q31, I32),
            (I32, UQ32),
            (UQ32, I32),
            (Q31, UQ32),
            (UQ32, Q31),
            (F32, F40),
            (F32, I1),
        ] {
            check_op(plain(Opcode::Conv), (&[a], b), 3000);
        }
        check_op(plain(Opcode::Select), (&[I1, I32, I32], I32), 300);
        check_op(plain(Opcode::Select), (&[I1, F40, F40], F40), 300);
    }

    fn check_float_bitops(t: Type) {
        use Opcode::*;
        for op in [Min, Max, Copysign] {
            check_op(plain(op), (&[t, t], t), 1500);
        }
        for op in [Neg, Abs] {
            check_op(plain(op), (&[t], t), 1500);
        }
        check_cmps(t, 1500);
    }

    // TRLC-LINKS: REQ-TC-103
    #[test]
    fn bit_level_float_ops_match_interpreter() {
        use Opcode::*;
        for t in [Type::F32, Type::F40] {
            check_float_bitops(t);
        }
        check_op(plain(Clip), (&[Type::F32, Type::F32], Type::F32), 3000);
        for op in [Neg, Abs, Copysign] {
            let n = if op == Copysign { 2 } else { 1 };
            check_op(plain(op), (&vec![Type::F64; n], Type::F64), 2000);
        }
    }

    // TRLC-LINKS: REQ-TC-103
    #[test]
    fn accumulator_ops_match_interpreter() {
        use Opcode::*;
        for m in [MulFmt::SSF, MulFmt::SSI, MulFmt::UUF, MulFmt::UUI] {
            for (sub, rnd) in [(false, false), (true, false), (false, true), (true, true)] {
                let f = Flags {
                    sub,
                    rnd,
                    ..Flags::default()
                };
                let sig = (&[Type::Acc, Type::I32, Type::I32][..], Type::Acc);
                check_op(spec(AccMac, f, Imm::Mul(m)), sig, 2000);
            }
            let p = Flags::default();
            check_op(
                spec(AccRnd, p, Imm::Mul(m)),
                (&[Type::Acc], Type::Acc),
                2000,
            );
            check_op(
                spec(AccSat, p, Imm::Mul(m)),
                (&[Type::Acc], Type::Acc),
                2000,
            );
            check_op(
                spec(AccGet, p, Imm::Mul(m)),
                (&[Type::Acc], Type::I32),
                2000,
            );
        }
    }

    // TRLC-LINKS: REQ-TC-103
    #[test]
    fn memory_words_round_trip() {
        for t in [
            Type::I32,
            Type::I1,
            Type::I64,
            Type::F40,
            Type::Acc,
            Type::Circ(sir::Space::Dm),
            Type::V2(Scalar::F32),
        ] {
            let mut c = Ctx::new();
            let mut r = Rng(77);
            for _ in 0..200 {
                let v = r.val(t);
                let vt = c.bv(v, width(t));
                let ws = to_words(&mut c, t, vt);
                assert_eq!(ws.len() as u32, t.words());
                let back = from_words(&mut c, t, &ws);
                // Round trip through memory is the identity except for the accumulator's
                // MR2 bits above 15 (sign extension) - all 80 bits are kept.
                assert_eq!(c.konst(back), Some(v), "{} {:x}", t, v);
            }
        }
    }
}
