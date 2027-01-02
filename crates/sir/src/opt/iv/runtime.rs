// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Strength reduction of indexed addresses whose stride or distance is known only at run time
//! (`super::strength_reduce`, docs/architecture.md).

use super::{counter_step, match_ptradd_index, SimpleLoop};
use crate::ir::*;
use crate::opt::util::{apply_subst, const_of, def_of, defined_in_body, Emitter};
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
fn inst(f: &Function, v: Value) -> Option<&Inst> {
    def_of(f, v).map(|(b, k)| &f.blocks[b].insts[k])
}

/// The indexed addresses of one block with bases from outside the loop: the bases indexed by
/// the counter `j`, and by gap those indexed by `j + gap` with the positions of the addresses.
#[derive(Default)]
struct GapStreams {
    plain: BTreeSet<Value>,
    shifted: BTreeMap<Value, BTreeMap<Value, Vec<usize>>>,
}

impl GapStreams {
    // TRLC-LINKS: REQ-TC-053, REQ-TC-216
    /// The streams of block `b` of loop `lp` over its counter `p`.
    fn of(f: &Function, lp: &SimpleLoop, (b, p): (usize, Value)) -> GapStreams {
        let mut streams = GapStreams::default();
        for (j, i) in f.blocks[b].insts.iter().enumerate() {
            if i.op != Opcode::PtrAdd || defined_in_body(f, &lp.body, i.args[0]) {
                continue;
            }
            let base = i.args[0];
            match match_ptradd_index(f, (&lp.body, p, Type::U32), i.args[1]) {
                Some((1, None, false, true)) => {
                    streams.plain.insert(base);
                }
                Some((1, Some(gap), false, true)) if const_of(f, gap).is_none() => {
                    let bases = streams.shifted.entry(gap).or_default();
                    bases.entry(base).or_default().push(j);
                }
                _ => {}
            }
        }
        streams
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-216
    /// The first gap that exactly two bases use, both also without it.
    fn pair(self) -> Option<(Value, BTreeMap<Value, Vec<usize>>)> {
        let plain = self.plain;
        self.shifted
            .into_iter()
            .find(|(_, bases)| bases.len() == 2 && bases.keys().all(|b| plain.contains(b)))
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// The unsigned counters of `lp` with a loop-invariant increment known only at run time.
fn runtime_counters(f: &Function, lp: &SimpleLoop) -> Vec<Value> {
    let Term::Br(next) = &f.blocks[lp.latch].term else {
        return Vec::new();
    };
    let runtime = |v| const_of(f, v).is_none() && !defined_in_body(f, &lp.body, v);
    let steps = |p, next| {
        inst(f, next)
            .filter(|i| i.op == Opcode::Add && !i.flags.sat)
            .is_some_and(|i| i.args[0] == p && runtime(i.args[1]))
    };
    let params = f.blocks[lp.h].params.iter().zip(&next.args);
    params
        .filter(|(p, next)| f.ty(**p) == Type::U32 && steps(**p, **next))
        .map(|(p, _)| *p)
        .collect()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// When two streams use both j and j + gap with a runtime increment,
/// bias their bases once so all four accesses can use one modifier.
pub(super) fn share_runtime_index(f: &mut Function, lp: &SimpleLoop) -> bool {
    let &[entry] = lp.entries.as_slice() else {
        return false;
    };
    let found = runtime_counters(f, lp).into_iter().find_map(|p| {
        lp.body.iter().find_map(|&b| {
            let (gap, bases) = GapStreams::of(f, lp, (b, p)).pair()?;
            Some((p, b, gap, bases))
        })
    });
    let Some((p, b, gap, bases)) = found else {
        return false;
    };
    let mut index = Vec::new();
    let idx = Emitter { f, out: &mut index }.push(Opcode::Conv, Type::I32, vec![p]);
    let mut out = Vec::new();
    let mut em = Emitter { f, out: &mut out };
    let off = em.push(Opcode::Conv, Type::I32, vec![gap]);
    for (base, uses) in bases {
        let ptr = em.push(Opcode::PtrAdd, em.f.ty(base), vec![base, off]);
        for j in uses {
            em.f.blocks[b].insts[j].args = vec![ptr, idx];
        }
    }
    f.blocks[entry].insts.extend(out);
    f.blocks[b].insts.splice(0..0, index);
    crate::opt::licm(f);
    true
}

/// A loop with the values that enter it and those of its back edge.
struct Edges<'a> {
    f: &'a Function,
    lp: &'a SimpleLoop,
    init: &'a Target,
    next: &'a Target,
}

/// Addresses `base + (i * stride) * width` of a zero-based unit counter `i`, all equal.
struct StridedField {
    base: Value,
    ty: Type,
    stride: Value,
    width: i64,
    addresses: BTreeSet<Value>,
}

impl Edges<'_> {
    // TRLC-LINKS: REQ-TC-053, REQ-TC-216
    /// `p` is a counter that starts at 0 and steps by 1.
    fn unit_counter(&self, p: Value) -> bool {
        let f = self.f;
        let Some(k) = f.blocks[self.lp.h].params.iter().position(|&v| v == p) else {
            return false;
        };
        matches!(f.ty(p), Type::U32 | Type::I32)
            && const_of(f, self.init.args[k]) == Some(0)
            && counter_step(f, p, self.next.args[k]) == Some(1)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-216
    /// The stride and width of an index `(i * stride) * width`.
    fn strided(&self, idx: Value) -> Option<(Value, i64)> {
        let f = self.f;
        let product = |i: &&Inst| i.op == Opcode::Mul && !i.flags.sat;
        let scale = inst(f, idx).filter(product)?;
        if scale.ty != Some(Type::I32) {
            return None;
        }
        let width = const_of(f, scale.args[1])?;
        let mut mul = inst(f, scale.args[0])?;
        if mul.op == Opcode::Conv && f.ty(mul.args[0]) == Type::U32 && !mul.flags.sat {
            mul = inst(f, mul.args[0])?;
        }
        let mul = Some(mul).filter(product)?;
        let (p, stride) = (mul.args[0], mul.args[1]);
        let invariant = !defined_in_body(f, &self.lp.body, stride);
        (self.unit_counter(p) && invariant).then_some((stride, width))
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-216
    /// The instructions of the loop that add an index to an address.
    fn indexed(&self) -> impl Iterator<Item = &Inst> + Clone {
        let body = self.lp.body.iter();
        body.flat_map(|&b| &self.f.blocks[b].insts)
            .filter(|i| i.op == Opcode::PtrAdd)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-216
    /// The first strided address of the loop with all its repetitions.
    fn field(&self) -> Option<StridedField> {
        let (first, (stride, width)) = self
            .indexed()
            .filter(|i| !defined_in_body(self.f, &self.lp.body, i.args[0]))
            .find_map(|i| Some((i, self.strided(i.args[1])?)))?;
        let base = first.args[0];
        let addresses = self
            .indexed()
            .filter(|i| i.args[0] == base && self.strided(i.args[1]) == Some((stride, width)))
            .filter_map(|i| i.result)
            .collect();
        Some(StridedField {
            base,
            ty: first.ty?,
            stride,
            width,
            addresses,
        })
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// For a zero-based unit counter, `base + (i * stride) * width` starts at
/// base. Compute the word stride once, sharing one pointer across fields.
pub(super) fn reduce_runtime_stride(f: &mut Function, lp: &SimpleLoop) -> bool {
    let &[entry] = lp.entries.as_slice() else {
        return false;
    };
    let (Term::Br(init), Term::Br(next)) = (&f.blocks[entry].term, &f.blocks[lp.latch].term) else {
        return false;
    };
    let edges = Edges { f, lp, init, next };
    let Some(field) = edges.field() else {
        return false;
    };
    let mut out = Vec::new();
    let mut em = Emitter { f, out: &mut out };
    let stride = if em.f.ty(field.stride) == Type::U32 {
        em.push(Opcode::Conv, Type::I32, vec![field.stride])
    } else {
        field.stride
    };
    let width = em.konst(Type::I32, field.width);
    let step = em.push(Opcode::Mul, Type::I32, vec![stride, width]);
    f.blocks[entry].insts.extend(out);
    let q = f.add_param(Block(lp.h as u32), field.ty);
    let map: BTreeMap<_, _> = field.addresses.into_iter().map(|v| (v, q)).collect();
    for &j in &lp.body {
        f.blocks[j]
            .insts
            .retain(|i| !i.result.is_some_and(|v| map.contains_key(&v)));
    }
    apply_subst(f, &map);
    let mut out = Vec::new();
    let qn = Emitter { f, out: &mut out }.push(Opcode::PtrAdd, field.ty, vec![q, step]);
    f.blocks[lp.latch].insts.extend(out);
    for (j, v) in [(entry, field.base), (lp.latch, qn)] {
        if let Term::Br(t) = &mut f.blocks[j].term {
            t.args.push(v);
        }
    }
    true
}
