// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Arithmetic on 0/1 integers that only their value ranges show to be flags (REQ-TC-412):
//! Faust's state flags (`iRec11[0] = c ? 1 : iRec11[1] * (1 - x)`, the armed flag of a
//! crossing detector) are loaded words, not `conv` of a compare, so [`crate::boolarith`] does
//! not see them; the producer's `range` facts do ([`crate::vrange`]). Described in
//! docs/faust.md (Value ranges).
//!
//! The rules (exact on 32-bit integers; `a`, `b` have the range 0..=1, `y` any `i32`/`u32`):
//!
//! | rule | before | after | when |
//! |---|---|---|---|
//! | B1 | `mul a, (sub 1, b)` | `sub a, b` | `b` is 0 or `a` |
//! | B2 | `mul (sub 1, b), y` | `select (cmp.ne b, 0), 0, y` | the `sub` used only there |
//!
//! `b` is 0 or `a` when it is `a`, the constant 0, `select c, t, 0` / `select c, 0, t` with
//! `t` such a value, or `mul`/`and` of `a` and a 0/1 value (B1: a flag and "the flag and not
//! a subset of it" is the flag minus the subset). B2 keeps one compare instead of a multiply:
//! the backend tests a 0/1 word for zero without materialising the `i1` (sharc-cc isel) and
//! writes the zero under the flag (`select_zero`). Both keep the multiply's result value, so
//! later passes see the same values. Off with `SIR_BOOL_RANGE=0` (measurements).

use crate::ir::*;
use crate::vrange::Ranges;
use std::collections::BTreeMap;

/// Depth of the "0 or `a`" search through selects and products.
const DEPTH: u32 = 4;

/// The function's definitions, use counts and value ranges.
struct Cx {
    defs: BTreeMap<Value, Inst>,
    uses: BTreeMap<Value, u32>,
    ranges: Ranges,
}

// TRLC-LINKS: REQ-TC-412
/// Applies B1 and B2 to every block; returns whether anything changed.
pub fn bool_range(f: &mut Function) -> bool {
    if std::env::var_os("SIR_BOOL_RANGE").is_some_and(|v| v == "0") {
        return false;
    }
    let range = |r: &Region| matches!(r.kind, RegionKind::Range { .. });
    if !f.attrs.regions.iter().any(range) || crate::facts::fact_off("range") {
        return false;
    }
    let ranges = crate::vrange::ranges(f);
    let mut cx = Cx {
        defs: f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| i.result.map(|r| (r, i.clone())))
            .collect(),
        uses: use_counts(f),
        ranges,
    };
    let mut changed = false;
    for b in 0..f.blocks.len() {
        changed |= cx.block(f, b);
    }
    changed
}

// TRLC-LINKS: REQ-TC-412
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

impl Cx {
    // TRLC-LINKS: REQ-TC-412
    /// The rules on block `b`.
    fn block(&mut self, f: &mut Function, b: usize) -> bool {
        let old = std::mem::take(&mut f.blocks[b].insts);
        let mut out = Vec::with_capacity(old.len());
        let mut changed = false;
        for i in old {
            match self.rewrite(f, &i) {
                Some(new) => {
                    out.extend(new);
                    changed = true;
                }
                None => out.push(i),
            }
        }
        f.blocks[b].insts = out;
        changed
    }

    // TRLC-LINKS: REQ-TC-412
    /// B1 or B2 on a plain 32-bit `mul`.
    fn rewrite(&mut self, f: &mut Function, i: &Inst) -> Option<Vec<Inst>> {
        let t = i.ty?;
        if i.op != Opcode::Mul || i.flags.sat || !matches!(t, Type::I32 | Type::U32) {
            return None;
        }
        let (x, y) = (i.args[0], i.args[1]);
        self.subset_diff(i, x, y)
            .or_else(|| self.subset_diff(i, y, x))
            .or_else(|| self.zero_under(f, i, (x, y)))
            .or_else(|| self.zero_under(f, i, (y, x)))
    }

    // TRLC-LINKS: REQ-TC-412
    /// `b` when `s` is `sub 1, b`.
    fn one_minus(&self, s: Value) -> Option<Value> {
        let d = self.defs.get(&s)?;
        let one = |v: Value| {
            self.defs
                .get(&v)
                .is_some_and(|c| c.op == Opcode::Const && matches!(c.imm, Imm::Int(1)))
        };
        (d.op == Opcode::Sub && !d.flags.sat && one(d.args[0])).then(|| d.args[1])
    }

    // TRLC-LINKS: REQ-TC-412
    /// B1: `mul a, s` with `s = sub 1, b`, `a` 0/1 and `b` 0 or `a` -> `sub a, b`.
    fn subset_diff(&mut self, i: &Inst, a: Value, s: Value) -> Option<Vec<Inst>> {
        let b = self.one_minus(s)?;
        if !self.ranges.is_bool(a) || !self.zero_or(b, a, DEPTH) {
            return None;
        }
        self.dec(s);
        Some(vec![Inst {
            op: Opcode::Sub,
            args: vec![a, b],
            ..i.clone()
        }])
    }

    // TRLC-LINKS: REQ-TC-412
    /// B2: `mul s, y` with `s = sub 1, b` used only here and `b` 0/1 -> `select (cmp.ne b,
    /// 0), 0, y`.
    fn zero_under(
        &mut self,
        f: &mut Function,
        i: &Inst,
        (s, y): (Value, Value),
    ) -> Option<Vec<Inst>> {
        let b = self.one_minus(s)?;
        if !self.ranges.is_bool(b) || self.uses.get(&s) != Some(&1) {
            return None;
        }
        let t = i.ty?;
        let (z, z2, c) = (f.new_value(t), f.new_value(t), f.new_value(Type::I1));
        self.dec(s);
        Some(vec![
            konst(z, t, 0),
            konst(z2, f.ty(b), 0),
            Inst {
                result: Some(c),
                ty: Some(Type::I1),
                op: Opcode::Cmp,
                flags: Flags::default(),
                imm: Imm::Cond(Cond::Ne),
                args: vec![b, z2],
            },
            Inst {
                op: Opcode::Select,
                args: vec![c, z, y],
                ..i.clone()
            },
        ])
    }

    // TRLC-LINKS: REQ-TC-412
    /// One use of `v` fewer.
    fn dec(&mut self, v: Value) {
        if let Some(n) = self.uses.get_mut(&v) {
            *n = n.saturating_sub(1);
        }
    }

    // TRLC-LINKS: REQ-TC-412
    /// Whether `b` is always 0 or `a` (searching `depth` definitions deep).
    fn zero_or(&self, b: Value, a: Value, depth: u32) -> bool {
        if b == a {
            return true;
        }
        let Some(d) = self.defs.get(&b).filter(|_| depth > 0) else {
            return false;
        };
        let sub = |v: Value| self.zero_or(v, a, depth - 1);
        match d.op {
            Opcode::Const => self.is_zero(b),
            Opcode::Select => self.either(sub, (d.args[1], d.args[2]), |e| self.is_zero(e)),
            Opcode::Mul | Opcode::And if !d.flags.sat => {
                self.either(sub, (d.args[0], d.args[1]), |y| self.ranges.is_bool(y))
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-412
    /// Whether `sub` holds for one of `x`, `y` and `other` for the other one.
    fn either(
        &self,
        sub: impl Fn(Value) -> bool,
        (x, y): (Value, Value),
        other: impl Fn(Value) -> bool,
    ) -> bool {
        [(x, y), (y, x)]
            .into_iter()
            .any(|(p, q)| sub(p) && other(q))
    }

    // TRLC-LINKS: REQ-TC-412
    /// Whether `v` is the integer constant 0.
    fn is_zero(&self, v: Value) -> bool {
        self.defs
            .get(&v)
            .is_some_and(|c| c.op == Opcode::Const && matches!(c.imm, Imm::Int(0)))
    }
}

// TRLC-LINKS: REQ-TC-412
/// `r: t = const n`.
fn konst(r: Value, t: Type, n: i64) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(t),
        op: Opcode::Const,
        flags: Flags::default(),
        imm: Imm::Int(n),
        args: Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::Interp;
    use crate::{parse_module, verify_module, Val};

    /// Word 0 is a flag `a`; `%1` and `%2` select whether the subset `b` is set.
    const SRC: &str = "func @t(ptr.dm noalias 2, i32, i32, i32) -> i32 range %0 0 1 0 1 {
bb0(%0: ptr.dm, %1: i32, %2: i32, %3: i32):
  %4: i32 = load %0
  %5: i32 = const 0
  %6: i1 = cmp.lt %1, %2
  %7: i32 = select %6, %4, %5
  %8: i32 = const 1
  %9: i32 = sub %8, %7
  %10: i32 = mul %4, %9
  %11: i32 = mul %9, %3
  %12: i32 = add %10, %11
  ret %12
}
func @main(i32, i32, i32, i32) -> i32 export {
bb0(%0: i32, %1: i32, %2: i32, %3: i32):
  %4: ptr.dm = addr @w
  store %4, %0
  %5: i32 = call @t(%4, %1, %2, %3)
  ret %5
}
global @w: dm 2
";

    // TRLC-LINKS: REQ-TC-412
    #[test]
    fn flag_products_become_differences_and_selects() {
        let m = parse_module(SRC).unwrap();
        let mut m2 = m.clone();
        assert!(bool_range(&mut m2.funcs[0]));
        crate::opt::dce(&mut m2.funcs[0]);
        verify_module(&m2).unwrap();
        let ops: Vec<Opcode> = m2.funcs[0].blocks[0].insts.iter().map(|i| i.op).collect();
        assert!(!ops.contains(&Opcode::Mul), "{:?}", ops);
        let ys = [0u32, 1, 7, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF];
        let xs = [(0u32, 1u32), (1, 0), (5, 5)];
        let inputs = [0u32, 1]
            .into_iter()
            .flat_map(|a| xs.map(|(x, y)| (a, x, y)))
            .flat_map(|(a, x, y)| ys.map(|z| [Val::W(a), Val::W(x), Val::W(y), Val::W(z)]));
        for args in inputs {
            let p = Interp::new(&m).call("main", &args).unwrap();
            let mut it = Interp::new(&m2);
            it.enable_fact_checks();
            assert_eq!(p, it.call("main", &args).unwrap(), "{:?}", args);
        }
    }

    // TRLC-LINKS: REQ-TC-412
    #[test]
    fn nothing_without_a_range() {
        let mut m = parse_module(&SRC.replace(" range %0 0 1 0 1", "")).unwrap();
        assert!(!bool_range(&mut m.funcs[0]));
        // a select of another word is no subset of the flag, nor a flag: both products stay
        let src = SRC.replace("%7: i32 = select %6, %4, %5", "%7: i32 = select %6, %1, %5");
        let mut m = parse_module(&src).unwrap();
        bool_range(&mut m.funcs[0]);
        let muls = m.funcs[0].blocks[0]
            .insts
            .iter()
            .filter(|i| i.op == Opcode::Mul)
            .count();
        assert_eq!(muls, 2);
    }
}
