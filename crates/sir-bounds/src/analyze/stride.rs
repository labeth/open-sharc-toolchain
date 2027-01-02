// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Which places in the records of a table an access can reach: `t[i].field`, and `t[i].list[j]`
//! with a short range of `j`. A store there leaves the other fields of every record as they are.

use std::collections::BTreeSet;

use sir::{Opcode, Value};

use super::{Analyzer, Vals};
use crate::dom::*;
use crate::linrel::PLin;
use crate::mem::Stride;

/// Most places in a record that an access keeps apart: an array of a record as long as this.
const PLACES_MAX: usize = 64;
/// Most pointer sums that are followed back to the record.
const SUMS_MAX: u32 = 4;

// TRLC-LINKS: REQ-TC-120
/// The values of `i`, when there are few.
fn few_values(i: &Int) -> Option<Vec<i128>> {
    if i.is_bot() {
        return None;
    }
    if let Some(v) = i.values() {
        return (v.len() <= PLACES_MAX).then(|| v.to_vec());
    }
    let step = i.step.max(1);
    let few = (i.hi - i.lo) / step < PLACES_MAX as i128;
    few.then(|| (i.lo..=i.hi).step_by(step as usize).collect())
}

// TRLC-LINKS: REQ-TC-120
/// The places of `s` moved by each of `by`.
fn moved_places(s: &Stride, by: &[i128]) -> Option<Stride> {
    let sums = s.at.iter().flat_map(|a| by.iter().map(move |b| a + b));
    let at: BTreeSet<i128> = sums.map(|x| x.rem_euclid(s.step)).collect();
    (at.len() <= PLACES_MAX).then_some(Stride { step: s.step, at })
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// The stride of an access through `p`, which points into one object.
    pub(super) fn stride_of(&self, fi: usize, p: Value, vals: Vals) -> Option<Stride> {
        self.places((fi, p, 0), vals)
    }

    // TRLC-LINKS: REQ-TC-120
    fn places(&self, (fi, p, depth): (usize, Value, u32), vals: Vals) -> Option<Stride> {
        let l = self.rels[fi].plin[p.0 as usize];
        if l.inv.is_some() || depth > SUMS_MAX {
            return None;
        }
        let of_counter = self.counted(&l, vals);
        of_counter.or_else(|| self.places_of_sum((fi, depth), &l, vals))
    }

    // TRLC-LINKS: REQ-TC-120
    /// `base + off + k*i` with a base at a constant place: (|k|, the remainder by it).
    fn counted(&self, l: &PLin, vals: Vals) -> Option<Stride> {
        let (_, k) = l.var.filter(|(_, k)| k.abs() > 1)?;
        let c = one_offset(&vals.get(l.base))?.as_const()?;
        Some(Stride::one(k.abs(), c + l.off))
    }

    // TRLC-LINKS: REQ-TC-120
    /// `base + off + k*i` with a base in the records of a table and few values of `i`.
    fn places_of_sum(&self, (fi, depth): (usize, u32), l: &PLin, vals: Vals) -> Option<Stride> {
        let base = self.places_of_base((fi, l.base, depth), vals)?;
        let by = match l.var {
            None => vec![0],
            Some((i, k)) => few_values(vals.get(i).as_int()?)?
                .into_iter()
                .map(|v| k * v)
                .collect(),
        };
        let by: Vec<i128> = by.into_iter().map(|v| v + l.off).collect();
        moved_places(&base, &by)
    }

    // TRLC-LINKS: REQ-TC-120
    /// The places of a pointer without a relation of its own: by its offset, or by the sum that it is.
    fn places_of_base(&self, (fi, b, depth): (usize, Value, u32), vals: Vals) -> Option<Stride> {
        if let Some((k, r)) = one_offset(&vals.get(b))?.stride() {
            return Some(Stride::one(k, r));
        }
        let d = self.def_of(fi, b)?;
        let from = self.places((fi, *d.args.first()?, depth + 1), vals);
        match d.op {
            Opcode::PtrAdd => moved_places(&from?, &few_values(vals.get(d.args[1]).as_int()?)?),
            Opcode::Bitcast => from,
            _ => None,
        }
    }
}

// TRLC-LINKS: REQ-TC-120
/// The offset of a pointer into one object.
fn one_offset(p: &AbsVal) -> Option<Int> {
    let AbsVal::Ptr(p) = p else { return None };
    let one = !p.any && p.targets.len() == 1;
    p.targets.values().next().filter(|_| one).cloned()
}
