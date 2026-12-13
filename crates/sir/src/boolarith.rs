// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Arithmetic on 0/1 integers as logic on `i1` (Faust and other generated C combine
//! comparisons with `*`, `1 - b`, `&`, `|` and `!= 0`).
//! Measured in docs/perf.md, "Branch layout and bool arithmetic".
//!
//! A value is a *bool* here when it is `conv a` of an `i1` `a` to `i32`/`u32` (0 or 1).
//! The rules (exact on 32-bit integers; `a`, `b` are `i1`, `x` any `i32`/`u32`):
//!
//! | rule | before | after |
//! |---|---|---|
//! | R1 | `mul (conv a), (conv b)` | `conv (and a, b)` |
//! | R2 | `mul x, (conv a)` (the `conv` used only there) | `select a, x, 0` |
//! | R3 | `sub 1, (conv a)` | `conv (not a)` |
//! | R4 | `and`/`or`/`xor (conv a), (conv b)` | `conv (and/or/xor a, b)` |
//! | R5 | `cmp.ne (conv a), 0`; `cmp.eq (conv a), 0` | `a`; `not a` |
//! | R6 | `select a, (conv b), 0`; `select a, 1, (conv b)` | `conv (and a, b)`; `conv (or a, b)` |
//! | R7 | `conv.f32 (conv a)`, `conv.f32 a` | `select a, 1.0, 0.0` |
//! | R8 | `select (not a), x, y`; `cbr (not a), T, F` | `select a, y, x`; `cbr a, F, T` |
//!
//! Each rewrite keeps the result value, so later rules see a rewritten product as a bool
//! again (`c1 * c2 * c3` becomes one `and` chain). The backend lowers `and` chains of
//! compares into flag tests without multiplies (sharc-cc `isel`).

use crate::ir::*;
use std::collections::BTreeMap;

/// What the rules need to know about a value's definition.
#[derive(Clone)]
enum Def {
    /// `conv a` from `i1` to a 32-bit integer.
    Bool(Value),
    /// An `i1` constant.
    BoolConst(bool),
    /// An integer constant.
    Int(i64),
    /// `not a` of an `i1`.
    Not(Value),
    Other,
}

/// The instructions that replace one, and an optional forwarding of its result.
struct Rewrite {
    insts: Vec<Inst>,
    forward: Option<Value>,
}

impl Rewrite {
    // TRLC-LINKS: REQ-TC-134
    fn to(insts: Vec<Inst>) -> Rewrite {
        Rewrite {
            insts,
            forward: None,
        }
    }

    // TRLC-LINKS: REQ-TC-134
    fn forward(v: Value) -> Rewrite {
        Rewrite {
            insts: Vec::new(),
            forward: Some(v),
        }
    }
}

// TRLC-LINKS: REQ-TC-134
/// `result: ty = op args`.
fn inst(result: Value, ty: Type, (op, args): (Opcode, Vec<Value>)) -> Inst {
    Inst {
        result: Some(result),
        ty: Some(ty),
        op,
        flags: Flags::default(),
        imm: Imm::None,
        args,
    }
}

// TRLC-LINKS: REQ-TC-134
fn constant(result: Value, ty: Type, n: i64) -> Inst {
    Inst {
        imm: Imm::Int(n),
        ..inst(result, ty, (Opcode::Const, Vec::new()))
    }
}

// TRLC-LINKS: REQ-TC-134
fn word(t: Type) -> bool {
    matches!(t, Type::I32 | Type::U32)
}

// TRLC-LINKS: REQ-TC-134
/// Types with a total order (no NaN), where `x cmp x` and `cond.invert()` are exact.
fn ordered_non_float(t: Type) -> bool {
    matches!(
        t,
        Type::I1 | Type::I32 | Type::U32 | Type::I64 | Type::U64 | Type::Ptr(_)
    )
}

// TRLC-LINKS: REQ-TC-134
/// Packs a 32-bit word into SIR's `Imm::Int` representation for `I32` or `U32`.
fn word_imm(t: Type, w: u32) -> i64 {
    if t == Type::I32 {
        w as i32 as i64
    } else {
        w as i64
    }
}

// TRLC-LINKS: REQ-TC-134
/// Evaluates a 32-bit integer compare on two constants.
fn eval_cmp_word(t: Type, cond: Cond, (a, b): (i64, i64)) -> bool {
    let ord = if t == Type::I32 {
        (a as i32).cmp(&(b as i32))
    } else {
        (a as u32).cmp(&(b as u32))
    };
    use std::cmp::Ordering::*;
    match cond {
        Cond::Eq => ord == Equal,
        Cond::Ne => ord != Equal,
        Cond::Lt => ord == Less,
        Cond::Le => ord != Greater,
        Cond::Gt => ord == Greater,
        Cond::Ge => ord != Less,
    }
}

/// The state of one run: definitions seen so far, use counts and forwarded results.
#[derive(Default)]
struct Rules {
    defs: BTreeMap<Value, Def>,
    uses: BTreeMap<Value, u32>,
    forward: BTreeMap<Value, Value>,
}

// TRLC-LINKS: REQ-TC-134
/// Applies the rules of the module documentation to every block (reverse post-order, so a
/// definition is seen before its uses). Returns whether anything changed. Off with
/// `SIR_BOOL_ARITH=0` (measurements).
pub fn bool_arith(f: &mut Function) -> bool {
    if std::env::var_os("SIR_BOOL_ARITH").is_some_and(|v| v == "0") {
        return false;
    }
    let mut st = Rules {
        uses: use_counts(f),
        ..Rules::default()
    };
    let mut changed = false;
    for b in f.rpo() {
        changed |= st.block(f, b.0 as usize);
    }
    if !st.forward.is_empty() {
        st.resolve_all(f);
    }
    changed |= split_guard_logic(f);
    changed |= invert_fallback_branches(f);
    changed
}

// TRLC-LINKS: REQ-TC-134
/// How often each value is used (instructions and terminators).
fn use_counts(f: &Function) -> BTreeMap<Value, u32> {
    let mut uses: BTreeMap<Value, u32> = BTreeMap::new();
    for b in &f.blocks {
        let args = b.insts.iter().flat_map(|i| i.args.iter().copied());
        for a in args.chain(b.term.uses()) {
            *uses.entry(a).or_default() += 1;
        }
    }
    uses
}

impl Rules {
    // TRLC-LINKS: REQ-TC-134
    /// `v` after forwarding.
    fn resolve(&self, mut v: Value) -> Value {
        while let Some(x) = self.forward.get(&v) {
            v = *x;
        }
        v
    }

    // TRLC-LINKS: REQ-TC-134
    /// The rules on block `b` (its instructions, then R8 on its terminator).
    fn block(&mut self, f: &mut Function, b: usize) -> bool {
        let old = std::mem::take(&mut f.blocks[b].insts);
        let mut out = Vec::with_capacity(old.len());
        let mut changed = false;
        for mut i in old {
            for a in &mut i.args {
                *a = self.resolve(*a);
            }
            changed |= self.one(f, i, &mut out);
        }
        f.blocks[b].insts = out;
        changed | self.branch_on_not(&mut f.blocks[b].term)
    }

    // TRLC-LINKS: REQ-TC-134
    /// The rules on instruction `i`, appending the result to `out`.
    fn one(&mut self, f: &mut Function, i: Inst, out: &mut Vec<Inst>) -> bool {
        let Some(rw) = self.rewrite(f, &i) else {
            self.note(f, &i);
            out.push(i);
            return false;
        };
        if let (Some(r), Some(v)) = (i.result, rw.forward) {
            self.forward.insert(r, v);
        }
        for n in &rw.insts {
            self.note(f, n);
        }
        out.extend(rw.insts);
        true
    }

    // TRLC-LINKS: REQ-TC-134
    /// R8 on a terminator: `cbr (not a), T, F` -> `cbr a, F, T`.
    fn branch_on_not(&self, term: &mut Term) -> bool {
        let Term::CondBr(c, x, y) = term else {
            return false;
        };
        let Some(Def::Not(a)) = self.defs.get(&self.resolve(*c)) else {
            return false;
        };
        *term = Term::CondBr(*a, y.clone(), x.clone());
        true
    }

    // TRLC-LINKS: REQ-TC-134
    /// Forwarded results also in terminators and in blocks earlier in the order (loop
    /// headers).
    fn resolve_all(&self, f: &mut Function) {
        for blk in &mut f.blocks {
            for a in blk.insts.iter_mut().flat_map(|i| i.args.iter_mut()) {
                *a = self.resolve(*a);
            }
            match &mut blk.term {
                Term::CondBr(c, ..) | Term::Switch(c, ..) => *c = self.resolve(*c),
                Term::Ret(Some(r)) => *r = self.resolve(*r),
                _ => {}
            }
            for a in blk
                .term
                .targets_mut()
                .into_iter()
                .flat_map(|t| t.args.iter_mut())
            {
                *a = self.resolve(*a);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-134
    /// Records what `i` defines.
    fn note(&mut self, f: &Function, i: &Inst) {
        let Some(r) = i.result else { return };
        let d = match (i.op, i.ty, &i.imm) {
            (Opcode::Const, Some(Type::I1), Imm::Int(n)) => Def::BoolConst(*n != 0),
            (Opcode::Const, _, Imm::Int(n)) => Def::Int(*n),
            (Opcode::Conv, Some(t), _) if f.ty(i.args[0]) == Type::I1 && word(t) => {
                Def::Bool(i.args[0])
            }
            (Opcode::Not, Some(Type::I1), _) => Def::Not(i.args[0]),
            _ => Def::Other,
        };
        self.defs.insert(r, d);
    }

    // TRLC-LINKS: REQ-TC-134
    /// The `i1` constant `v` is, if any.
    fn bool_const(&self, v: Value) -> Option<bool> {
        match self.defs.get(&v) {
            Some(Def::BoolConst(b)) => Some(*b),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-134
    /// The `i1` that the bool `v` converts.
    fn bool_of(&self, v: Value) -> Option<Value> {
        match self.defs.get(&v) {
            Some(Def::Bool(a)) => Some(*a),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-134
    /// The integer constant `v` is.
    fn int_of(&self, v: Value) -> Option<i64> {
        match self.defs.get(&v) {
            Some(Def::Int(n)) => Some(*n),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-134, REQ-TC-591
    /// The rewrite of `i` by the first rule that applies.
    fn rewrite(&self, f: &mut Function, i: &Inst) -> Option<Rewrite> {
        let t = i.ty?;
        if word(t) && !i.flags.sat {
            if let Some(rw) = self.rewrite_word(f, i) {
                return Some(rw);
            }
        }
        self.rewrite_other(f, i, t)
    }

    // TRLC-LINKS: REQ-TC-134, REQ-TC-591
    /// Rewrites on `i1`, `select`, and `conv.f32` instructions.
    fn rewrite_other(&self, f: &mut Function, i: &Inst, t: Type) -> Option<Rewrite> {
        if t == Type::I1 && i.op == Opcode::Cmp {
            return self.fold_cmp(f, i).or_else(|| self.test_of_bool(i));
        }
        if t == Type::I1 {
            return self.fold_i1_op(i);
        }
        match i.op {
            Opcode::Select => self.select(f, i),
            Opcode::Conv if t == Type::F32 => self.float_of_bool(f, i),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-134, REQ-TC-591
    /// Rewrites on plain (non-saturating) 32-bit integer instructions.
    fn rewrite_word(&self, f: &mut Function, i: &Inst) -> Option<Rewrite> {
        match i.op {
            Opcode::Add => self.fold_word_binop(i),
            Opcode::Sub => self.fold_word_binop(i).or_else(|| self.one_minus(f, i)),
            Opcode::Mul | Opcode::And | Opcode::Or | Opcode::Xor => {
                self.fold_word_binop(i).or_else(|| self.logic_op(f, i))
            }
            Opcode::Conv => self.fold_word_conv(f, i),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-591
    /// Constant-folds wrapping 32-bit binary integer operations (cleans up guards emitted
    /// after `fold_constants`, such as unroll-and-jam guards).
    fn fold_word_binop(&self, i: &Inst) -> Option<Rewrite> {
        let (r, t) = (i.result?, i.ty?);
        let a = self.int_of(*i.args.first()?)? as u32;
        let b = self.int_of(*i.args.get(1)?)? as u32;
        let w = match i.op {
            Opcode::Add => a.wrapping_add(b),
            Opcode::Sub => a.wrapping_sub(b),
            Opcode::Mul => a.wrapping_mul(b),
            Opcode::And => a & b,
            Opcode::Or => a | b,
            Opcode::Xor => a ^ b,
            _ => return None,
        };
        Some(Rewrite::to(vec![constant(r, t, word_imm(t, w))]))
    }

    // TRLC-LINKS: REQ-TC-591
    /// Constant-folds 32-bit integer-to-integer `conv`.
    fn fold_word_conv(&self, f: &Function, i: &Inst) -> Option<Rewrite> {
        let (r, t) = (i.result?, i.ty?);
        let x = *i.args.first()?;
        if !word(f.ty(x)) {
            return None;
        }
        let a = self.int_of(x)? as u32;
        Some(Rewrite::to(vec![constant(r, t, word_imm(t, a))]))
    }

    // TRLC-LINKS: REQ-TC-591
    /// Folds non-float self-compares (`cmp x, x`) and constant 32-bit integer compares.
    fn fold_cmp(&self, f: &Function, i: &Inst) -> Option<Rewrite> {
        let Imm::Cond(cond) = i.imm else { return None };
        let (r, x, y) = (i.result?, *i.args.first()?, *i.args.get(1)?);
        let xt = f.ty(x);
        if x == y && ordered_non_float(xt) {
            let v = matches!(cond, Cond::Eq | Cond::Le | Cond::Ge);
            return Some(Rewrite::to(vec![constant(r, Type::I1, v as i64)]));
        }
        if !word(xt) {
            return None;
        }
        let (a, b) = (self.int_of(x)?, self.int_of(y)?);
        let v = eval_cmp_word(xt, cond, (a, b));
        Some(Rewrite::to(vec![constant(r, Type::I1, v as i64)]))
    }

    // TRLC-LINKS: REQ-TC-591
    /// Constant and identity rules on `i1` `and`, `or`, `xor` and `not`.
    fn fold_i1_op(&self, i: &Inst) -> Option<Rewrite> {
        let r = i.result?;
        if i.op == Opcode::Not {
            return self.fold_i1_not(r, *i.args.first()?);
        }
        let pair = (*i.args.first()?, *i.args.get(1)?);
        match i.op {
            Opcode::And => self.fold_i1_and_or(r, false, pair),
            Opcode::Or => self.fold_i1_and_or(r, true, pair),
            Opcode::Xor => self.fold_i1_xor(r, pair),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-591
    /// `not const` and `not (not a)` on `i1`.
    fn fold_i1_not(&self, r: Value, x: Value) -> Option<Rewrite> {
        if let Some(b) = self.bool_const(x) {
            return Some(Rewrite::to(vec![constant(r, Type::I1, (!b) as i64)]));
        }
        match self.defs.get(&x) {
            Some(Def::Not(a)) => Some(Rewrite::forward(*a)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-591
    /// `and` (`absorb = false`) or `or` (`absorb = true`) identities on `i1`.
    fn fold_i1_and_or(&self, r: Value, absorb: bool, (x, y): (Value, Value)) -> Option<Rewrite> {
        if x == y {
            return Some(Rewrite::forward(x));
        }
        match (self.bool_const(x), self.bool_const(y)) {
            (Some(b), _) if b == absorb => Some(Rewrite::to(vec![constant(r, Type::I1, b as i64)])),
            (_, Some(b)) if b == absorb => Some(Rewrite::to(vec![constant(r, Type::I1, b as i64)])),
            (Some(_), _) => Some(Rewrite::forward(y)),
            (_, Some(_)) => Some(Rewrite::forward(x)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-591
    /// `xor` identities on `i1`.
    fn fold_i1_xor(&self, r: Value, (x, y): (Value, Value)) -> Option<Rewrite> {
        if x == y {
            return Some(Rewrite::to(vec![constant(r, Type::I1, 0)]));
        }
        match (self.bool_const(x), self.bool_const(y)) {
            (Some(false), _) => Some(Rewrite::forward(y)),
            (_, Some(false)) => Some(Rewrite::forward(x)),
            (Some(true), _) => Some(Rewrite::to(vec![inst(r, Type::I1, (Opcode::Not, vec![y]))])),
            (_, Some(true)) => Some(Rewrite::to(vec![inst(r, Type::I1, (Opcode::Not, vec![x]))])),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-134
    /// R1, R4: logic on the `i1` operands; R2: a product with one bool selects.
    fn logic_op(&self, f: &mut Function, i: &Inst) -> Option<Rewrite> {
        let (x, y) = (*i.args.first()?, *i.args.get(1)?);
        match (self.bool_of(x), self.bool_of(y)) {
            (Some(a), Some(b)) => {
                let op = if i.op == Opcode::Mul {
                    Opcode::And
                } else {
                    i.op
                };
                Some(logic(f, i, (op, a, b)))
            }
            (None, Some(a)) if i.op == Opcode::Mul => self.product(f, i, (a, x, y)),
            (Some(a), None) if i.op == Opcode::Mul => self.product(f, i, (a, y, x)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-134
    /// R2: `mul other, b` with `b = conv a` used only there -> `select a, other, 0`.
    fn product(
        &self,
        f: &mut Function,
        i: &Inst,
        (a, other, b): (Value, Value, Value),
    ) -> Option<Rewrite> {
        if self.uses.get(&b) != Some(&1) {
            return None;
        }
        let (r, t) = (i.result?, i.ty?);
        let z = f.new_value(t);
        Some(Rewrite::to(vec![
            constant(z, t, 0),
            inst(r, t, (Opcode::Select, vec![a, other, z])),
        ]))
    }

    // TRLC-LINKS: REQ-TC-134
    /// R3: `sub 1, (conv a)` -> `conv (not a)`.
    fn one_minus(&self, f: &mut Function, i: &Inst) -> Option<Rewrite> {
        if self.int_of(*i.args.first()?) != Some(1) {
            return None;
        }
        let a = self.bool_of(*i.args.get(1)?)?;
        let (r, t) = (i.result?, i.ty?);
        let n = f.new_value(Type::I1);
        Some(Rewrite::to(vec![
            inst(n, Type::I1, (Opcode::Not, vec![a])),
            inst(r, t, (Opcode::Conv, vec![n])),
        ]))
    }

    // TRLC-LINKS: REQ-TC-134
    /// R5: `cmp.ne (conv a), 0` -> `a`; `cmp.eq (conv a), 0` -> `not a` (either order).
    fn test_of_bool(&self, i: &Inst) -> Option<Rewrite> {
        let Imm::Cond(cond @ (Cond::Eq | Cond::Ne)) = i.imm else {
            return None;
        };
        let (x, y) = (*i.args.first()?, *i.args.get(1)?);
        let a = match (self.bool_of(x), self.int_of(y)) {
            (Some(a), Some(0)) => a,
            _ => self.bool_of(y).filter(|_| self.int_of(x) == Some(0))?,
        };
        Some(match cond {
            Cond::Ne => Rewrite {
                insts: Vec::new(),
                forward: Some(a),
            },
            _ => Rewrite::to(vec![inst(i.result?, Type::I1, (Opcode::Not, vec![a]))]),
        })
    }

    // TRLC-LINKS: REQ-TC-134
    /// Constant/identical selects, then R6 (`select c, (conv b), 0` and `select c, 1, (conv
    /// b)`), then R8 (`select (not a), x, y` -> `select a, y, x`).
    fn select(&self, f: &mut Function, i: &Inst) -> Option<Rewrite> {
        let (c, x, y) = (*i.args.first()?, *i.args.get(1)?, *i.args.get(2)?);
        if x == y || self.bool_const(c) == Some(true) {
            return Some(Rewrite::forward(x));
        }
        if self.bool_const(c) == Some(false) {
            return Some(Rewrite::forward(y));
        }
        if let Some(rw) = self.select_of_bools(f, i, (c, x, y)) {
            return Some(rw);
        }
        let Some(Def::Not(a)) = self.defs.get(&c) else {
            return None;
        };
        Some(Rewrite::to(vec![Inst {
            args: vec![*a, y, x],
            ..i.clone()
        }]))
    }

    // TRLC-LINKS: REQ-TC-134
    /// R6 on `select c, x, y` of 32-bit integers.
    fn select_of_bools(
        &self,
        f: &mut Function,
        i: &Inst,
        (c, x, y): (Value, Value, Value),
    ) -> Option<Rewrite> {
        if !word(i.ty?) {
            return None;
        }
        if let (Some(b), Some(0)) = (self.bool_of(x), self.int_of(y)) {
            return Some(logic(f, i, (Opcode::And, c, b)));
        }
        let b = self.bool_of(y).filter(|_| self.int_of(x) == Some(1))?;
        Some(logic(f, i, (Opcode::Or, c, b)))
    }

    // TRLC-LINKS: REQ-TC-134
    /// R7: `conv.f32` of a bool or an `i1` -> `select a, 1.0, 0.0`.
    fn float_of_bool(&self, f: &mut Function, i: &Inst) -> Option<Rewrite> {
        let x = *i.args.first()?;
        let a = if f.ty(x) == Type::I1 {
            x
        } else {
            self.bool_of(x)?
        };
        let (r, t) = (i.result?, i.ty?);
        let (one, zero) = (f.new_value(t), f.new_value(t));
        Some(Rewrite::to(vec![
            constant(one, t, 1.0f32.to_bits() as i64),
            constant(zero, t, 0),
            inst(r, t, (Opcode::Select, vec![a, one, zero])),
        ]))
    }
}

// TRLC-LINKS: REQ-TC-134
/// `r = conv (op a, b)` for instruction `i` (result `r`), with `a`, `b` of type `i1`.
fn logic(f: &mut Function, i: &Inst, (op, a, b): (Opcode, Value, Value)) -> Rewrite {
    let (r, t) = (i.result.expect("logic result"), i.ty.expect("logic type"));
    let n = f.new_value(Type::I1);
    Rewrite::to(vec![
        inst(n, Type::I1, (op, vec![a, b])),
        inst(r, t, (Opcode::Conv, vec![n])),
    ])
}

// TRLC-LINKS: REQ-TC-591
/// Whether `b` is marked as a WCET guard fallback block.
fn is_fallback(f: &Function, b: Block) -> bool {
    f.blocks[b.0 as usize]
        .wcet_guard
        .is_some_and(|g| g.role == crate::guard::GuardRole::Fallback)
}

// TRLC-LINKS: REQ-TC-591
/// Whether `b` is marked as a WCET guard test block.
fn is_guard_test(f: &Function, b: usize) -> bool {
    f.blocks[b]
        .wcet_guard
        .is_some_and(|g| g.role == crate::guard::GuardRole::Test)
}

// TRLC-LINKS: REQ-TC-591
/// Empties unreachable blocks in place (preserving block indices for later passes) so dead
/// blocks left by loop splitting do not inflate use counts.
fn clear_unreachable(f: &mut Function) -> bool {
    let mut reach = vec![false; f.blocks.len()];
    for b in f.rpo() {
        reach[b.0 as usize] = true;
    }
    let mut cleared = false;
    for (b, blk) in f.blocks.iter_mut().enumerate() {
        if !reach[b] && (!blk.insts.is_empty() || !matches!(blk.term, Term::Unreachable)) {
            blk.insts.clear();
            blk.term = Term::Unreachable;
            cleared = true;
        }
    }
    cleared
}

// TRLC-LINKS: REQ-TC-591
/// Splits `cbr (and/or x, y), hot, fb` in WCET guard test blocks into short-circuit
/// conditional branches, moving single-use pure `i1` trees of `y` into the continuation block
/// so `isel` defers every leaf compare instead of materialising 0/1 flags.
fn split_guard_logic(f: &mut Function) -> bool {
    let has_guard_test = (0..f.blocks.len()).any(|b| is_guard_test(f, b));
    if !has_guard_test {
        return false;
    }
    let mut any = clear_unreachable(f);
    for _ in 0..64 {
        let uses = use_counts(f);
        let hit = (0..f.blocks.len()).find_map(|b| find_guard_split(f, b, &uses));
        let Some((b, k, op, args)) = hit else { break };
        apply_guard_split(f, (b, k, op), (args, &uses));
        any = true;
    }
    any
}

// TRLC-LINKS: REQ-TC-591
/// Condition value when block `b` is a guard test ending in `cbr c, hot(), fb()` (single-use
/// `c`, parameterless targets, `fb` a fallback and `hot` not).
fn plain_guard_cbr(f: &Function, b: usize, uses: &BTreeMap<Value, u32>) -> Option<Value> {
    if !is_guard_test(f, b) {
        return None;
    }
    let Term::CondBr(c, hot, fb) = &f.blocks[b].term else {
        return None;
    };
    let ok = is_fallback(f, fb.block) && !is_fallback(f, hot.block);
    let plain = hot.args.is_empty() && fb.args.is_empty();
    (ok && plain && uses.get(c) == Some(&1)).then_some(*c)
}

// TRLC-LINKS: REQ-TC-591
/// Finds a split-eligible `and`/`or` feeding `cbr c, hot, fb` in guard test block `b`.
fn find_guard_split(
    f: &Function,
    b: usize,
    uses: &BTreeMap<Value, u32>,
) -> Option<(usize, usize, Opcode, (Value, Value))> {
    let c = plain_guard_cbr(f, b, uses)?;
    let k = f.blocks[b]
        .insts
        .iter()
        .position(|i| i.result == Some(c) && matches!(i.op, Opcode::And | Opcode::Or))?;
    let i = &f.blocks[b].insts[k];
    Some((b, k, i.op, (i.args[0], i.args[1])))
}

// TRLC-LINKS: REQ-TC-591
/// Performs one guard `and`/`or` split at block `b`, instruction `k`.
fn apply_guard_split(
    f: &mut Function,
    (b, k, op): (usize, usize, Opcode),
    ((x, y), uses): ((Value, Value), &BTreeMap<Value, u32>),
) {
    let Term::CondBr(_, hot, fb) = f.blocks[b].term.clone() else {
        return;
    };
    let move_set = sinkable_cone((&f.blocks[b].insts, k), y, uses);
    let old = std::mem::take(&mut f.blocks[b].insts);
    let (mut keep, mut moved) = (Vec::with_capacity(old.len()), Vec::new());
    for (idx, inst) in old.into_iter().enumerate() {
        if idx == k {
            continue;
        }
        if move_set[idx] {
            moved.push(inst);
        } else {
            keep.push(inst);
        }
    }
    f.blocks[b].insts = keep;
    let next = f.blocks.len();
    let guard = f.blocks[b].wcet_guard;
    f.blocks.push(BlockData {
        params: Vec::new(),
        insts: moved,
        term: Term::CondBr(y, hot.clone(), fb.clone()),
        loop_count: None,
        prob: None,
        wcet_guard: guard,
        private: Vec::new(),
    });
    let next_t = Target {
        block: Block(next as u32),
        args: Vec::new(),
    };
    f.blocks[b].term = match op {
        Opcode::And => Term::CondBr(x, next_t, fb),
        _ => Term::CondBr(x, hot, next_t),
    };
}

// TRLC-LINKS: REQ-TC-591
/// Marks single-use pure `i1` instructions in `insts[..k]` that only feed `root`, so they
/// move with `root` into the continuation block.
fn sinkable_cone(
    (insts, k): (&[Inst], usize),
    root: Value,
    uses: &BTreeMap<Value, u32>,
) -> Vec<bool> {
    let mut mark = vec![false; insts.len()];
    let mut work = vec![root];
    while let Some(v) = work.pop() {
        if uses.get(&v) != Some(&1) {
            continue;
        }
        let Some(pos) = insts[..k].iter().position(|i| i.result == Some(v)) else {
            continue;
        };
        let i = &insts[pos];
        if !matches!(i.op, Opcode::Cmp | Opcode::And | Opcode::Or | Opcode::Not) || mark[pos] {
            continue;
        }
        mark[pos] = true;
        work.extend(i.args.iter().copied());
    }
    mark
}

// TRLC-LINKS: REQ-TC-591
/// Whether `i` is a non-float compare defining `c` whose condition can be inverted exactly.
fn invertible_cmp(f: &Function, i: &Inst, c: Value) -> bool {
    i.result == Some(c)
        && i.op == Opcode::Cmp
        && i.args.first().is_some_and(|a| ordered_non_float(f.ty(*a)))
}

// TRLC-LINKS: REQ-TC-591
/// Inverts block `b`'s branch onto a guard fallback if its condition is a single-use
/// non-float compare in `b`.
fn invert_one_fallback(f: &mut Function, b: usize, uses: &BTreeMap<Value, u32>) -> bool {
    let Term::CondBr(c, hot, fb) = f.blocks[b].term.clone() else {
        return false;
    };
    if !is_fallback(f, fb.block) || is_fallback(f, hot.block) {
        return false;
    }
    if uses.get(&c) != Some(&1) {
        return false;
    }
    let Some(k) = f.blocks[b]
        .insts
        .iter()
        .position(|i| invertible_cmp(f, i, c))
    else {
        return false;
    };
    let Imm::Cond(cond) = f.blocks[b].insts[k].imm else {
        return false;
    };
    f.blocks[b].insts[k].imm = Imm::Cond(cond.invert());
    f.blocks[b].term = Term::CondBr(c, fb, hot);
    true
}

// TRLC-LINKS: REQ-TC-591
/// Places guard-fallback targets on the taken (true) edge of `cbr` when the condition is a
/// single-use non-float `cmp` in the same block, so reverse post-order keeps the fast path as
/// fall-through without adding instructions.
fn invert_fallback_branches(f: &mut Function) -> bool {
    let uses = use_counts(f);
    let mut changed = false;
    for b in 0..f.blocks.len() {
        changed |= invert_one_fallback(f, b, &uses);
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::Interp;
    use crate::{parse_module, verify_module, Val};

    /// Runs `src`'s function `@t` before and after the rules on every input in `args` and
    /// returns the function after them.
    fn check(src: &str, args: &[Vec<Val>]) -> Function {
        let m = parse_module(src).unwrap();
        let mut m2 = m.clone();
        let f = &mut m2.funcs[0];
        assert!(bool_arith(f), "no rule applied");
        crate::opt::dce(f);
        verify_module(&m2).unwrap();
        for a in args {
            let x = Interp::new(&m).call("t", a).unwrap();
            let y = Interp::new(&m2).call("t", a).unwrap();
            assert_eq!(x, y, "inputs {:?}", a);
        }
        m2.funcs[0].clone()
    }

    fn ops(f: &Function) -> Vec<Opcode> {
        f.blocks[0].insts.iter().map(|i| i.op).collect()
    }

    fn grid() -> Vec<Vec<Val>> {
        let xs = [0u32, 1, 2, 7, 0xFFFF_FFFF, 0x8000_0000];
        let pairs = xs.iter().flat_map(|a| xs.iter().map(move |b| (*a, *b)));
        pairs
            .flat_map(|(a, b)| [0u32, 1, 5].map(|c| vec![Val::W(a), Val::W(b), Val::W(c)]))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-134
    #[test]
    fn products_of_compares_become_and_chains() {
        let f = check(
            "func @t(i32, i32, i32) -> i32 {
bb0(%0: i32, %1: i32, %2: i32):
  %3: i1 = cmp.lt %0, %1
  %4: i32 = conv %3
  %5: i1 = cmp.gt %1, %2
  %6: i32 = conv %5
  %7: i32 = mul %4, %6
  %8: i1 = cmp.ne %0, %2
  %9: i32 = conv %8
  %10: i32 = mul %7, %9
  %11: i32 = const 1
  %12: i32 = sub %11, %10
  %13: i32 = mul %12, %2
  ret %13
}
",
            &grid(),
        );
        assert!(!ops(&f).contains(&Opcode::Mul), "{:?}", ops(&f));
        assert!(!ops(&f).contains(&Opcode::Sub));
    }

    // TRLC-LINKS: REQ-TC-134
    #[test]
    fn tests_and_selects_of_bools() {
        let f = check(
            "func @t(i32, i32, i32) -> i32 {
bb0(%0: i32, %1: i32, %2: i32):
  %3: i1 = cmp.lt %0, %1
  %4: i32 = conv %3
  %5: i1 = cmp.ge %1, %2
  %6: i32 = conv %5
  %7: i32 = or %4, %6
  %8: i32 = const 0
  %9: i1 = cmp.ne %7, %8
  %10: i1 = cmp.eq %4, %8
  %11: i32 = select %9, %6, %8
  %12: i32 = const 1
  %13: i32 = select %10, %12, %11
  ret %13
}
",
            &grid(),
        );
        assert!(!ops(&f).contains(&Opcode::Select), "{:?}", ops(&f));
    }

    // TRLC-LINKS: REQ-TC-134
    #[test]
    fn float_of_a_bool_selects() {
        let src = "func @t(i32, i32, i32) -> f32 {
bb0(%0: i32, %1: i32, %2: i32):
  %3: i1 = cmp.lt %0, %1
  %4: i32 = conv %3
  %5: f32 = conv %4
  %6: f32 = conv %3
  %7: f32 = add %5, %6
  ret %7
}
";
        let f = check(src, &grid());
        assert!(!ops(&f).contains(&Opcode::Conv));
    }

    // TRLC-LINKS: REQ-TC-591
    #[test]
    fn late_guard_constants_and_self_compares_fold() {
        let src = "func @t(u32, u32, u32) -> i32 {
bb0(%0: u32, %1: u32, %2: u32):
  %3: u32 = const 0
  %4: u32 = const 8
  %5: u32 = const 1
  %6: u32 = sub %4, %5
  %7: u32 = const 1048576
  %8: i1 = cmp.ge %3, %4
  %9: i1 = cmp.lt %6, %7
  %10: i1 = cmp.le %0, %0
  %11: i1 = cmp.lt %0, %1
  %12: i1 = and %10, %11
  %13: i1 = and %9, %12
  %14: i1 = or %8, %13
  %15: i32 = const 10
  %16: i32 = const 20
  %17: i32 = select %14, %15, %16
  ret %17
}
";
        let f = check(src, &grid());
        assert_eq!(ops(&f).iter().filter(|&&o| o == Opcode::Cmp).count(), 1);
        assert!(!ops(&f).contains(&Opcode::And));
        assert!(!ops(&f).contains(&Opcode::Or));
    }

    // TRLC-LINKS: REQ-TC-591
    #[test]
    fn guard_conjunction_splits_and_inverts_fallback() {
        let src = "func @t(u32, u32, u32) -> i32 {
bb0(%0: u32, %1: u32, %2: u32) guard 1 disjoint test:
  %3: i1 = cmp.lt %0, %1
  %4: i1 = cmp.lt %1, %2
  %5: i1 = cmp.gt %0, %2
  %6: i1 = or %4, %5
  %7: i1 = and %3, %6
  cbr %7, bb1(), bb2()
bb1():
  %8: i32 = const 1
  ret %8
bb2() guard 1 disjoint fallback:
  %9: i32 = const 0
  ret %9
bb3():
  cbr %7, bb1(), bb2()
}
";
        let f = check(src, &grid());
        let all_ops: Vec<Opcode> = f
            .blocks
            .iter()
            .flat_map(|b| b.insts.iter().map(|i| i.op))
            .collect();
        assert!(!all_ops.contains(&Opcode::And), "{f}");
        assert!(!all_ops.contains(&Opcode::Or), "{f}");
        assert_eq!(
            crate::guard::fallback_kind(&f, 2),
            Some(crate::guard::GuardKind::Disjoint),
            "{f}"
        );
        let Term::CondBr(_, taken, _) = &f.blocks[0].term else {
            panic!("expected cbr in bb0");
        };
        assert_eq!(taken.block, Block(2), "fallback must be taken edge\n{f}");
    }
}
