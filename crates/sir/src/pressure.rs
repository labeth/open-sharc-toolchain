// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! R-register pressure of a loop body (R0 to R15, docs/abi.md): the measure by which the loop
//! memory passes decide whether a body has room for one more word in a register.

use crate::ir::*;
use std::collections::BTreeSet;

/// Whether a value of type `t` lives in an R register (one word, not a pointer).
// TRLC-LINKS: REQ-TC-144
fn r_class(t: Type) -> bool {
    matches!(
        t,
        Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::F32 | Type::F40
    )
}

// TRLC-LINKS: REQ-TC-144
/// The most R-register values live at one point of the blocks `body`. Constants do not count:
/// the backend rematerialises them.
pub(crate) fn peak(f: &Function, body: &BTreeSet<usize>) -> usize {
    let consts: BTreeSet<Value> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == Opcode::Const)
        .filter_map(|i| i.result)
        .collect();
    let counted = |v: Value| r_class(f.ty(v)) && !consts.contains(&v);
    let live_out = live_out(f, &counted);
    body.iter()
        .map(|b| block_peak(&f.blocks[*b], live_out[*b].clone(), &counted))
        .max()
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-144
/// The most values live at one point of `blk`, walked backwards from its live-out set.
fn block_peak(
    blk: &BlockData,
    mut live: BTreeSet<Value>,
    counted: &dyn Fn(Value) -> bool,
) -> usize {
    live.extend(blk.term.uses().into_iter().filter(|v| counted(*v)));
    let mut max = live.len();
    for i in blk.insts.iter().rev() {
        if let Some(r) = i.result {
            live.remove(&r);
        }
        live.extend(i.args.iter().copied().filter(|v| counted(*v)));
        max = max.max(live.len());
    }
    max
}

// TRLC-LINKS: REQ-TC-144
/// Live-out sets of every block for the values `counted` accepts (block parameters are
/// defined at their block's start; branch arguments are used at the end of the branch).
fn live_out(f: &Function, counted: &dyn Fn(Value) -> bool) -> Vec<BTreeSet<Value>> {
    let n = f.blocks.len();
    let (gen, kill): (Vec<_>, Vec<_>) = f.blocks.iter().map(|b| gen_kill(b, counted)).unzip();
    let mut out: Vec<BTreeSet<Value>> = vec![BTreeSet::new(); n];
    let mut inn: Vec<BTreeSet<Value>> = vec![BTreeSet::new(); n];
    let mut changed = true;
    while changed {
        changed = false;
        for bi in (0..n).rev() {
            let o = block_out(f, (bi, &inn), counted);
            let mut i: BTreeSet<Value> = gen[bi].clone();
            i.extend(o.iter().filter(|v| !kill[bi].contains(v)).copied());
            changed |= o != out[bi] || i != inn[bi];
            out[bi] = o;
            inn[bi] = i;
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-144
/// Values of block `b` used before any definition in it (`gen`, counted ones only) and the
/// values it defines, parameters included (`kill`).
fn gen_kill(b: &BlockData, counted: &dyn Fn(Value) -> bool) -> (BTreeSet<Value>, BTreeSet<Value>) {
    let mut gen = BTreeSet::new();
    let mut defs: BTreeSet<Value> = b.params.iter().copied().collect();
    for i in &b.insts {
        gen.extend(
            i.args
                .iter()
                .copied()
                .filter(|a| counted(*a) && !defs.contains(a)),
        );
        defs.extend(i.result);
    }
    let cond = match &b.term {
        Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) => Some(*c),
        _ => None,
    };
    gen.extend(cond.filter(|u| counted(*u) && !defs.contains(u)));
    (gen, defs)
}

// TRLC-LINKS: REQ-TC-144
/// Live-out set of block `bi` from its successors' live-in sets `inn`: their live-in values
/// other than their parameters, and the counted branch arguments.
fn block_out(
    f: &Function,
    (bi, inn): (usize, &[BTreeSet<Value>]),
    counted: &dyn Fn(Value) -> bool,
) -> BTreeSet<Value> {
    let mut o = BTreeSet::new();
    for t in f.blocks[bi].term.targets() {
        let s = t.block.0 as usize;
        let ps = &f.blocks[s].params;
        o.extend(inn[s].iter().filter(|v| !ps.contains(v)).copied());
        o.extend(t.args.iter().copied().filter(|v| counted(*v)));
    }
    o
}

/// Every use of `v` in block `blk` reads `r` instead.
// TRLC-LINKS: REQ-TC-144, REQ-TC-208
pub(crate) fn subst_value(blk: &mut BlockData, v: Value, r: Value) {
    let swap = |x: &mut Value| {
        if *x == v {
            *x = r;
        }
    };
    blk.insts
        .iter_mut()
        .flat_map(|i| i.args.iter_mut())
        .for_each(swap);
    if let Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) = &mut blk.term {
        swap(c);
    }
    blk.term
        .targets_mut()
        .into_iter()
        .flat_map(|t| t.args.iter_mut())
        .for_each(swap);
}
