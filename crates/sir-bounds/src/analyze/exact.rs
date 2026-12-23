// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Exact values of integer expressions of one varying value: an expression that uses its
//! input along two paths (`n - mulhi(n, M)` in a division by a constant, `x - (x / d) * d`)
//! loses the correlation in intervals; when the input has few values, every one is
//! evaluated.

use std::collections::{HashMap, HashSet};

use sir::{Inst, Opcode, Type, Value};

use super::{is_intlike, Analyzer, Vals};
use crate::dom::*;

/// Most input values enumerated.
const ENUM_MAX: i128 = 1024;
/// Most operations of one expression.
const NODES_MAX: usize = 32;

/// An expression: its operations (value -> instruction) and its one varying input.
#[derive(Default)]
struct Expr<'a> {
    ops: HashMap<Value, &'a Inst>,
    consts: HashMap<Value, i128>,
    seen: HashSet<Value>,
    input: Option<Value>,
    /// Some use of the input or of an operation reaches the result along two paths.
    shared: bool,
}

// TRLC-LINKS: REQ-TC-120
/// Integer operations evaluated exactly.
fn is_pure(op: Opcode) -> bool {
    use Opcode::*;
    matches!(
        op,
        Add | Sub | Mul | Div | Rem | Shl | Shr | And | Or | Xor | Conv | Bitcast
    )
}

// TRLC-LINKS: REQ-TC-120
/// `v` wrapped into type `t` (two's complement).
fn wrap(v: i128, t: Type) -> i128 {
    let (lo, hi) = type_range(t);
    (v - lo).rem_euclid(hi - lo + 1) + lo
}

// TRLC-LINKS: REQ-TC-120
/// Arithmetic on exact values (`None`: division by zero, not arithmetic).
fn arith(op: Opcode, a: &[i128]) -> Option<i128> {
    match op {
        Opcode::Add => Some(a[0] + a[1]),
        Opcode::Sub => Some(a[0] - a[1]),
        Opcode::Mul => Some(a[0] * a[1]),
        Opcode::Div => a[0].checked_div(a[1]),
        Opcode::Rem => a[0].checked_rem(a[1]),
        Opcode::Conv | Opcode::Bitcast => Some(a[0]),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-120
/// Shifts and bit operations on exact values of a `bits`-wide type (`None`: shift out of
/// range).
fn bit_op(op: Opcode, a: &[i128], bits: i128) -> Option<i128> {
    let u = |v: i128| (v as u128 & ((1u128 << bits) - 1)) as i128;
    let in_range = (0..bits).contains(&a[1]);
    match op {
        Opcode::Shl if in_range => Some(a[0] << a[1]),
        Opcode::Shr if in_range => Some(a[0] >> a[1]),
        Opcode::And => Some(u(a[0]) & u(a[1])),
        Opcode::Or => Some(u(a[0]) | u(a[1])),
        Opcode::Xor => Some(u(a[0]) ^ u(a[1])),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-120
/// One operation on exact values, wrapped into its type; `None` when undefined.
fn apply(op: Opcode, t: Type, a: &[i128]) -> Option<i128> {
    let bits = if t.is_64() { 64 } else { 32 };
    let r = match op {
        Opcode::Shl | Opcode::Shr | Opcode::And | Opcode::Or | Opcode::Xor => bit_op(op, a, bits),
        _ => arith(op, a),
    };
    Some(wrap(r?, t))
}

impl Expr<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// The value of `v` for input value `x`.
    fn eval(&self, v: Value, x: i128, memo: &mut HashMap<Value, Option<i128>>) -> Option<i128> {
        if let Some(c) = self.consts.get(&v) {
            return Some(*c);
        }
        if Some(v) == self.input {
            return Some(x);
        }
        if let Some(r) = memo.get(&v) {
            return *r;
        }
        let inst = self.ops.get(&v)?;
        let args: Option<Vec<i128>> = inst.args.iter().map(|a| self.eval(*a, x, memo)).collect();
        let r = args.and_then(|a| apply(inst.op, inst.ty?, &a));
        memo.insert(v, r);
        r
    }

    // TRLC-LINKS: REQ-TC-120
    /// The values of `inst` for every input value in `inputs`.
    fn values_of(&self, inst: &Inst, inputs: &[i128]) -> Option<Vec<i128>> {
        let t = inst.ty?;
        let mut out = Vec::with_capacity(inputs.len());
        for x in inputs {
            let mut memo = HashMap::new();
            let a: Option<Vec<i128>> = inst
                .args
                .iter()
                .map(|v| self.eval(*v, *x, &mut memo))
                .collect();
            out.push(apply(inst.op, t, &a?)?);
        }
        Some(out)
    }
}

// TRLC-LINKS: REQ-TC-120
/// Every value of `x` when it has at most [`ENUM_MAX`] values.
fn inputs_of(x: &Int) -> Option<Vec<i128>> {
    if x.is_bot() || x.hi - x.lo >= ENUM_MAX {
        return None;
    }
    Some(match x.values() {
        Some(s) => s.to_vec(),
        None => (x.lo..=x.hi).collect(),
    })
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// The exact range of integer instruction `inst` when its operands derive, through
    /// integer operations of this function, from one value of at most [`ENUM_MAX`] values
    /// and some value is used along two paths; `None` otherwise.
    pub(super) fn exact_of_one_input(&self, fi: usize, inst: &Inst, vals: Vals) -> Option<Int> {
        if !is_pure(inst.op) || !inst.ty.is_some_and(is_intlike) {
            return None;
        }
        let mut e = Expr::default();
        for a in &inst.args {
            self.collect((fi, *a), vals, &mut e)?;
        }
        if !e.shared {
            return None;
        }
        let inputs = inputs_of(vals.get(e.input?).as_int()?)?;
        Some(Int::from_set(e.values_of(inst, &inputs)?))
    }

    // TRLC-LINKS: REQ-TC-120
    /// Adds `v` (and the operations it is computed by) to the expression; `None` when the
    /// expression has a second varying input or too many operations.
    fn collect<'a>(&'a self, (fi, v): (usize, Value), vals: Vals, e: &mut Expr<'a>) -> Option<()> {
        if !e.seen.insert(v) {
            e.shared |= !e.consts.contains_key(&v);
            return Some(());
        }
        if let Some(c) = vals.get(v).as_int().and_then(|i| i.as_const()) {
            e.consts.insert(v, c);
            return Some(());
        }
        match self.pure_def(fi, v).filter(|_| e.ops.len() < NODES_MAX) {
            Some(d) => {
                e.ops.insert(v, d);
                d.args
                    .iter()
                    .try_for_each(|a| self.collect((fi, *a), vals, e))
            }
            None if e.input.is_none() => {
                e.input = Some(v);
                Some(())
            }
            None => None,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The integer operation that defines `v`, if it is one [`apply`] evaluates.
    fn pure_def(&self, fi: usize, v: Value) -> Option<&Inst> {
        self.def_of(fi, v)
            .filter(|d| is_pure(d.op) && d.ty.is_some_and(is_intlike))
    }
}

/// `floor(x * m / 2^shift)` of a 32-bit `x`.
struct Scaled {
    x: Value,
    m: i128,
    shift: i128,
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// The `d` of `x - (x / d) * d`, a remainder as the compiler writes it (sir `div_const`), when
    /// the multiply and shift for `x / d` are exact for every unsigned 32-bit `x`.
    pub(super) fn const_remainder(&self, fi: usize, inst: &Inst, vals: Vals) -> Option<i128> {
        if (inst.op, inst.ty) != (Opcode::Sub, Some(Type::U32)) {
            return None;
        }
        let product = self.def_of(fi, inst.args[1])?;
        if product.op != Opcode::Mul {
            return None;
        }
        let d = constant(product.args[1], vals)?;
        let q = self
            .scaled((fi, product.args[0]), vals)
            .or_else(|| self.scaled_long((fi, product.args[0]), vals))?;
        // T. Granlund, P. L. Montgomery, PLDI 1994, theorem 4.2
        let over = q.m * d - (1 << q.shift);
        let exact = q.shift >= 32 && over >= 0 && over <= 1 << (q.shift - 32);
        (q.x == inst.args[0] && d > 0 && exact).then_some(d)
    }

    // TRLC-LINKS: REQ-TC-120
    /// `v` as the high part of a product with a constant below 2^32.
    fn scaled(&self, (fi, v): (usize, Value), vals: Vals) -> Option<Scaled> {
        let d = self.def_of(fi, v)?;
        match d.op {
            Opcode::Shr => {
                let q = self.scaled((fi, d.args[0]), vals)?;
                let k = constant(d.args[1], vals).filter(|k| (0..64).contains(k))?;
                let shift = q.shift + k;
                Some(Scaled { shift, ..q })
            }
            Opcode::Conv => {
                // (the value is below 2^32 once the product has lost its low word)
                let q = self.scaled((fi, d.args[0]), vals)?;
                (q.shift >= 32).then_some(q)
            }
            Opcode::Mul if d.ty == Some(Type::U64) => {
                let wide = self.def_of(fi, d.args[0])?;
                let from = self.m.funcs[fi].ty(wide.args.first().copied()?);
                let m = constant(d.args[1], vals).filter(|m| (0..1 << 32).contains(m))?;
                let x = (wide.op == Opcode::Conv && from == Type::U32).then(|| wide.args[0])?;
                Some(Scaled { x, m, shift: 0 })
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// `(t + ((x - t) >> 1)) >> k` with `t = mulhu(m, x)`: the product with `2^32 + m`.
    fn scaled_long(&self, (fi, v): (usize, Value), vals: Vals) -> Option<Scaled> {
        let def = |v: Value, op: Opcode| self.def_of(fi, v).filter(|d| d.op == op);
        let last = def(v, Opcode::Shr)?;
        let sum = def(last.args[0], Opcode::Add)?;
        let half = def(sum.args[1], Opcode::Shr)?;
        let rest = def(half.args[0], Opcode::Sub)?;
        let t = sum.args[0];
        let q = self.scaled((fi, t), vals).filter(|q| q.shift == 32)?;
        let k = constant(last.args[1], vals).filter(|k| (0..32).contains(k))?;
        let form = rest.args[..] == [q.x, t] && constant(half.args[1], vals) == Some(1);
        form.then(|| Scaled {
            x: q.x,
            m: q.m + (1 << 32),
            shift: 33 + k,
        })
    }
}

// TRLC-LINKS: REQ-TC-120
fn constant(v: Value, vals: Vals) -> Option<i128> {
    vals.get(v).as_int()?.as_const()
}
