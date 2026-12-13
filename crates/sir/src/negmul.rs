// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Negated products with a constant factor: `neg (mul c, x)` becomes `mul (-c), x` (Faust's
//! `-(0.3f * env)`, C's `-(k * x)`), one operation instead of two.
//!
//! Exact for every input in both float formats: the SHARC multiplier works on sign and
//! magnitude, so the product's magnitude (rounding, overflow to infinity, flush to zero) does
//! not depend on the operands' signs and its sign is the XOR of theirs (PGR 11-50); `neg`
//! only flips the sign (PGR 11-30). Both give the all-ones NaN for a NaN operand or
//! `0 * inf`. The constant's negation is its sign bit flipped (`arith::fneg` of a constant
//! is folded the same way). The product must have no other use, so no work is added.
//! Design: research asm-ref/trk/GAP2.md row E (E4); decision ADR-TC-BOOKKEEP-VALUES.

use crate::ir::*;
use std::collections::BTreeMap;

/// What the rule needs to know about a value's definition.
#[derive(Clone, Copy)]
struct Prod {
    /// The constant factor's bits and the other factor.
    c: i64,
    x: Value,
    flags: Flags,
}

// TRLC-LINKS: REQ-TC-310
/// Rewrites `neg (mul c, x)` (binary32, `c` a constant, the product used only there) into
/// `mul (-c), x`; returns whether anything changed.
pub fn fold_neg_mul(f: &mut Function) -> bool {
    if std::env::var("SIR_NEGMUL").is_ok_and(|v| v == "0") {
        return false;
    }
    let prods = products(f);
    let uses = use_counts(f);
    let mut changed = false;
    for b in 0..f.blocks.len() {
        changed |= fold_block(f, b, (&prods, &uses));
    }
    if changed {
        crate::opt::dce(f);
    }
    changed
}

// TRLC-LINKS: REQ-TC-310
/// [`fold_neg_mul`] on block `b`, with the function's products and use counts.
fn fold_block(
    f: &mut Function,
    b: usize,
    (prods, uses): (&BTreeMap<Value, Prod>, &BTreeMap<Value, u32>),
) -> bool {
    let old = std::mem::take(&mut f.blocks[b].insts);
    let mut out = Vec::with_capacity(old.len() + 1);
    let mut changed = false;
    for i in old {
        let Some(p) = negated_product(&i, prods, uses) else {
            out.push(i);
            continue;
        };
        out.extend(rewrite(f, &i, p));
        changed = true;
    }
    f.blocks[b].insts = out;
    changed
}

// TRLC-LINKS: REQ-TC-310
/// The binary32 products by a constant: result -> constant factor and other factor.
fn products(f: &Function) -> BTreeMap<Value, Prod> {
    let consts: BTreeMap<Value, i64> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| match (i.result, i.op, i.ty, &i.imm) {
            (Some(r), Opcode::Const, Some(Type::F32), Imm::Int(n)) => Some((r, *n)),
            _ => None,
        })
        .collect();
    let mut out = BTreeMap::new();
    for i in f.blocks.iter().flat_map(|b| b.insts.iter()) {
        let (Some(r), Opcode::Mul, Some(Type::F32)) = (i.result, i.op, i.ty) else {
            continue;
        };
        let [a, b] = i.args[..] else { continue };
        let pick = match (consts.get(&a), consts.get(&b)) {
            (Some(c), _) => Some((*c, b)),
            (None, Some(c)) => Some((*c, a)),
            _ => None,
        };
        if let Some((c, x)) = pick {
            out.insert(
                r,
                Prod {
                    c,
                    x,
                    flags: i.flags,
                },
            );
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-310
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

// TRLC-LINKS: REQ-TC-310
/// The product `i` negates, if the rule applies to `i`.
fn negated_product(
    i: &Inst,
    prods: &BTreeMap<Value, Prod>,
    uses: &BTreeMap<Value, u32>,
) -> Option<Prod> {
    if i.op != Opcode::Neg || i.ty != Some(Type::F32) || i.flags.sat {
        return None;
    }
    let m = *i.args.first()?;
    let p = prods.get(&m)?;
    (uses.get(&m) == Some(&1)).then_some(*p)
}

// TRLC-LINKS: REQ-TC-310
/// `r = neg m` as `c' = const -c; r = mul c', x` (with the product's flags).
fn rewrite(f: &mut Function, i: &Inst, p: Prod) -> [Inst; 2] {
    let nc = f.new_value(Type::F32);
    let flipped = (p.c as u32 ^ 0x8000_0000) as i64;
    let konst = Inst {
        result: Some(nc),
        ty: Some(Type::F32),
        op: Opcode::Const,
        flags: Flags::default(),
        imm: Imm::Int(flipped),
        args: Vec::new(),
    };
    let mul = Inst {
        op: Opcode::Mul,
        flags: p.flags,
        imm: Imm::None,
        args: vec![nc, p.x],
        ..i.clone()
    };
    [konst, mul]
}
