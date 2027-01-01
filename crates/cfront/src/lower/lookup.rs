// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Reads of private constant tables that need no memory access of their own: a table of a
//! table's values becomes one table, a linear one a computation.

use super::{FnLower, RVal, R};
use crate::ast::{CastKind, Expr, ExprKind, SymbolId};
use crate::types::{IntKind, Type as CType, TypeKind};
use sir::{Global, InitWord, Opcode, Space, Type};
use ExprKind::{Cast, Deref, PtrAdd, Var};

/// The index expressions of an array access with the words that each one steps, innermost
/// first.
type Strides<'e> = Vec<(&'e Expr, u32)>;

// TRLC-LINKS: REQ-TC-051
/// A constant, nonvolatile `unsigned`. Check element qualifiers with this:
/// the outer array type need not carry the element's const qualifier.
fn constant_unsigned(t: &CType) -> bool {
    matches!(t.kind, TypeKind::Int(IntKind::UInt)) && t.quals.is_const && !t.quals.is_volatile
}

// TRLC-LINKS: REQ-TC-051
/// `g` is private to the module and has plain words in data memory.
fn private_words(g: &Global) -> bool {
    let placed = g.export || g.section.is_some();
    !placed && !g.wide && g.space == Space::Dm
}

// TRLC-LINKS: REQ-TC-051
/// The words of `values` at the indices that the words of `indices` are.
fn compose(values: &Global, indices: &Global) -> Option<Vec<InitWord>> {
    let data = values.init.as_ref()?;
    let value = |i: &InitWord| {
        let InitWord::Word(n) = i else { return None };
        let InitWord::Word(bits) = data.get(*n as usize)? else {
            return None;
        };
        Some(InitWord::Word(*bits))
    };
    indices.init.as_ref()?.iter().map(value).collect()
}

impl FnLower<'_, '_> {
    // TRLC-LINKS: REQ-TC-051
    /// The private table that is the variable `id`.
    fn table(&self, id: SymbolId) -> Option<&Global> {
        let g = self.cx.m.global(self.cx.names.get(&id)?)?;
        private_words(g).then_some(g)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A private, nonvolatile unsigned lookup: the table and the index.
    fn unsigned_lookup<'e>(&self, x: &'e Expr) -> Option<(&Global, &'e Expr)> {
        let attrs = &self.b.func.attrs;
        if attrs.no_opt || attrs.opt_size || self.cx.how.array_marks {
            return None;
        }
        let Deref(p) = &x.kind else { return None };
        let PtrAdd(base, index) = &p.kind else {
            return None;
        };
        let Cast(CastKind::ArrayToPointer, array) = &base.kind else {
            return None;
        };
        let Var(outer) = array.kind else { return None };
        let g = self.table(outer)?;
        constant_unsigned(&x.ty).then_some((g, index))
    }

    // TRLC-LINKS: REQ-TC-051
    /// A regular sequence needs no table cursor. Work modulo 2^32 so a
    /// descending or wrapping progression is exact for every valid index.
    fn linear_lookup<'e>(&self, x: &'e Expr) -> Option<(&'e Expr, u32, u32)> {
        let (g, index) = self.unsigned_lookup(x)?;
        let data = g.init.as_deref()?;
        let [InitWord::Word(a), InitWord::Word(b), _, ..] = data else {
            return None;
        };
        let step = b.wrapping_sub(*a);
        let at = |k: usize| InitWord::Word(a.wrapping_add(step.wrapping_mul(k as u32)));
        let linear = data.iter().enumerate().all(|(k, w)| *w == at(k));
        (data.len() == g.words as usize && linear).then_some((index, *a, step))
    }

    // TRLC-LINKS: REQ-TC-051
    /// The array variable and the indices of the element `item`, while the declared row
    /// strides are still available.
    fn element<'e>(&self, item: &'e Expr) -> Option<(SymbolId, Strides<'e>)> {
        let mut offsets = vec![];
        let mut cursor = item;
        while let Deref(p) = &cursor.kind {
            let PtrAdd(base, sub) = &p.kind else {
                return None;
            };
            let Cast(CastKind::ArrayToPointer, a) = &base.kind else {
                return None;
            };
            offsets.push((sub.as_ref(), self.cx.size(&cursor.ty)));
            cursor = a;
        }
        match cursor.kind {
            Var(array) if !offsets.is_empty() => Some((array, offsets)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Compose `values[indices[i][j]]`: the name of the composed table and the indices. Only
    /// the two reads disappear: the original index expressions still run once each, in order.
    fn composed_lookup<'e>(&mut self, x: &'e Expr) -> Option<(String, Strides<'e>)> {
        let (values, index) = self.unsigned_lookup(x)?;
        let Cast(CastKind::LValueToRValue, item) = &index.kind else {
            return None;
        };
        if !constant_unsigned(&item.ty) {
            return None;
        }
        let (array, offsets) = self.element(item)?;
        let indices = self.table(array).filter(|t| t.words <= 256)?;
        let name = format!("{}.via.{}", values.name, indices.name);
        if self.cx.m.global(&name).is_none() {
            let composed = Global {
                name: name.clone(),
                init: Some(compose(values, indices)?),
                readonly: true,
                facts: Default::default(),
                ..indices.clone()
            };
            self.cx.m.globals.push(composed);
        }
        Some((name, offsets))
    }

    // TRLC-LINKS: REQ-TC-051
    /// The value of the lvalue `x` if it is an element of a table that is composed or linear.
    pub(super) fn table_read(&mut self, x: &Expr) -> R<Option<RVal>> {
        if let Some((name, offsets)) = self.composed_lookup(x) {
            let mut p = self.b.addr(Space::Dm, &name, 0);
            for (sub, stride) in offsets.into_iter().rev() {
                let v = self.scalar(sub)?;
                let i = self.b.conv(v, Type::I32);
                let off = self.scale_index(i, stride);
                p = self.b.ptradd(p, off);
            }
            return Ok(Some(RVal::Scalar(self.b.load(Type::U32, p))));
        }
        let Some((index, first, step)) = self.linear_lookup(x) else {
            return Ok(None);
        };
        let i = self.scalar(index)?;
        let i = self.b.conv(i, Type::U32);
        let stride = self.b.iconst(Type::U32, i64::from(step));
        let offset = self.b.bin(Opcode::Mul, i, stride);
        let start = self.b.iconst(Type::U32, i64::from(first));
        let value = self.b.bin(Opcode::Add, offset, start);
        Ok(Some(RVal::Scalar(value)))
    }
}
