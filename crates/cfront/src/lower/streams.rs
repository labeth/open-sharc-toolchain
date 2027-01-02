// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! `for` loops that interleave or deinterleave restricted streams, whose memory accesses are
//! independent by the C rules of `restrict`.

use super::FnLower;
use crate::ast::{BinOp, Expr, ExprKind, IncDec, Stmt, StmtKind, SymbolId};
use ExprKind::{Assign, Binary, Cast, CompoundAssign, Deref, IntConst, PtrAdd, Var};

// TRLC-LINKS: REQ-TC-051
/// `e` without its conversions.
fn bare(mut e: &Expr) -> &ExprKind {
    while let Cast(_, inner) = &e.kind {
        e = inner;
    }
    &e.kind
}

// TRLC-LINKS: REQ-TC-051
/// The pointer variable and the index of `p[index]`.
fn indexed(e: &Expr) -> Option<(SymbolId, &ExprKind)> {
    let Deref(ptr) = bare(e) else { return None };
    let PtrAdd(base, index) = &ptr.kind else {
        return None;
    };
    let Var(id) = bare(base) else { return None };
    Some((*id, bare(index)))
}

// TRLC-LINKS: REQ-TC-051
/// The counter of a loop `index < constant; index++`. The scheduler applies the independence
/// of the streams to the entire hardware loop, so neither the test nor the latch may
/// introduce another memory stream.
fn counter(cond: Option<&Expr>, step: Option<&Expr>) -> Option<SymbolId> {
    let Binary(BinOp::Lt, iv, bound) = bare(cond?) else {
        return None;
    };
    let ExprKind::IncDec(IncDec::PostInc | IncDec::PreInc, counter) = &step?.kind else {
        return None;
    };
    let Var(index) = counter.kind else {
        return None;
    };
    let tested = matches!(bare(iv), Var(i) if *i == index) && matches!(bare(bound), IntConst(_));
    (tested && !counter.ty.quals.is_volatile).then_some(index)
}

// TRLC-LINKS: REQ-TC-051
/// The pointer that statement `s` steps by `width` words.
fn stepped(s: &Stmt, width: usize) -> Option<SymbolId> {
    let StmtKind::Expr(step) = &s.kind else {
        return None;
    };
    let CompoundAssign {
        op: BinOp::Add,
        lhs,
        rhs,
        ..
    } = &step.kind
    else {
        return None;
    };
    let Var(frame) = lhs.kind else { return None };
    matches!(bare(rhs), IntConst(n) if *n == width as i64).then_some(frame)
}

/// The counter and the packed stream of a loop, and the pointers that `restrict` keeps apart.
struct Lanes<'a> {
    index: SymbolId,
    frame: SymbolId,
    restricted: &'a [SymbolId],
}

impl Lanes<'_> {
    // TRLC-LINKS: REQ-TC-051
    /// The row of statement `s` that copies between `frame[k]` and `row[index]`, from the
    /// frame if `split`.
    fn row(&self, (k, s): (usize, &Stmt), split: bool) -> Option<SymbolId> {
        let StmtKind::Expr(e) = &s.kind else {
            return None;
        };
        let Assign(to, from) = &e.kind else {
            return None;
        };
        if split && [to, from].iter().any(|x| x.ty.quals.is_volatile) {
            return None;
        }
        let (packed, planar) = if split { (from, to) } else { (to, from) };
        let (row, Var(i)) = indexed(planar)? else {
            return None;
        };
        let (p, IntConst(off)) = indexed(packed)? else {
            return None;
        };
        let own_row = row != self.frame && self.restricted.contains(&row);
        let lane = (*i, p, *off) == (self.index, self.frame, k as i64);
        (own_row && lane).then_some(row)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Every statement copies one lane. Only read-only rows can occur more than once.
    fn copied(&self, lanes: &[Stmt], split: bool) -> bool {
        let rows = lanes.iter().enumerate().map(|l| self.row(l, split));
        let Some(rows) = rows.collect::<Option<Vec<_>>>() else {
            return false;
        };
        let repeated = |(k, row)| rows[..k].contains(row);
        !(split && rows.iter().enumerate().any(repeated))
    }
}

impl FnLower<'_, '_> {
    // TRLC-LINKS: REQ-TC-051
    /// Interleave or deinterleave restricted streams: copy between frame[k]
    /// and row[i], then frame += width. Only use restrict declarations
    /// from the same block: a nested restricted pointer may derive from an outer one.
    pub(super) fn separate_streams(
        &self,
        cond: Option<&Expr>,
        step: Option<&Expr>,
        body: &Stmt,
    ) -> bool {
        let Some(index) = counter(cond, step) else {
            return false;
        };
        let StmtKind::Compound(stmts) = &body.kind else {
            return false;
        };
        let Some((last, lanes)) = stmts.split_last() else {
            return false;
        };
        let Some(frame) = stepped(last, lanes.len()) else {
            return false;
        };
        let restricted = &self.restricted;
        if restricted.contains(&index) || !restricted.contains(&frame) {
            return false;
        }
        let streams = Lanes {
            index,
            frame,
            restricted,
        };
        streams.copied(lanes, false) || streams.copied(lanes, true)
    }
}
