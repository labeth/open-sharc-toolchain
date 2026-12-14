// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Loading a value again (docs/design/ksyn.md 5.5, REQ-TC-892): a loaded value whose
//! readers are far apart is loaded a second time from its own object, before the first of
//! the later readers; nothing is stored. The uses after a write of the object keep the
//! first load. Under the choice of the exact times (REQ-TC-909) a second load is offered and
//! the times take it or not ([`realize`]).

use crate::desc::{Desc, Stmt};
use crate::spill::{renamable, rename, Spill};

/// A second load placed in the statement list: the value, the load's object and broadcast
/// flag, the new value and the statements that read it.
struct Again {
    val: usize,
    obj: usize,
    bcast: bool,
    new: usize,
    reads: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-892, REQ-TC-909
/// Description `d` with the second loads of `plan` (each [`Spill::again`]; its `direct`
/// statements keep the first load). A plan entry that would move no read is left out; one
/// not taken ([`Spill::skip`]) keeps its value's index and loads nothing.
pub fn apply(d: &Desc, plan: &[Spill]) -> Desc {
    let mut out = d.clone();
    let mut done: Vec<Again> = Vec::new();
    for (s, new) in placed(d, plan) {
        let k = out.vals.len();
        out.vals.push(format!("{}~l{k}", d.vals[s.val]));
        debug_assert_eq!(k, new.new);
        if !s.skip {
            done.push(new);
        }
    }
    out.stmts = stmts(d, &done);
    out
}

// TRLC-LINKS: REQ-TC-892, REQ-TC-909
/// The second loads of `plan` that [`apply`] places on `d` (the first per value that moves a
/// read), each with its entry; their new values follow `d`'s in this order.
fn placed<'p>(d: &Desc, plan: &'p [Spill]) -> Vec<(&'p Spill, Again)> {
    let mut out: Vec<(&Spill, Again)> = Vec::new();
    for s in plan.iter().filter(|s| s.again) {
        if out.iter().any(|a| a.1.val == s.val) {
            continue;
        }
        let Some((obj, bcast, reads)) = moved(d, s) else {
            continue;
        };
        let new = d.vals.len() + out.len();
        out.push((
            s,
            Again {
                val: s.val,
                obj,
                bcast,
                new,
                reads,
            },
        ));
    }
    out
}

// TRLC-LINKS: REQ-TC-909
/// For each entry of `plan`, the value its second load makes on `d` with [`apply`] (`None`:
/// left out), paired with the value loaded first.
pub fn offered(d: &Desc, plan: &[Spill]) -> Vec<Option<(usize, usize)>> {
    let placed = placed(d, plan);
    let of = |s: &Spill| {
        let hit = placed.iter().find(|p| std::ptr::eq(p.0, s))?;
        Some((hit.1.new, hit.1.val))
    };
    plan.iter().map(of).collect()
}

// TRLC-LINKS: REQ-TC-909
/// The description `cand` (second loads `pairs`, each a new value and the value loaded
/// first) without the second loads of the new values `skipped`: their load statements go and
/// their readers read the first load again; every value keeps its index. On a description
/// [`apply`] made from `d` with every entry taken, this is [`apply`] of `d` with the entries
/// of `skipped` marked [`Spill::skip`].
pub fn realize(cand: &Desc, pairs: &[(usize, usize)], skipped: &[usize]) -> Desc {
    let mut out = cand.clone();
    let back: Vec<(usize, usize)> = (pairs.iter())
        .filter(|p| skipped.contains(&p.0))
        .copied()
        .collect();
    let gone = |s: &Stmt| matches!(s, Stmt::Load { dst, .. } if back.iter().any(|p| p.0 == *dst));
    out.stmts = (cand.stmts.iter())
        .filter(|s| !gone(s))
        .map(|s| back.iter().fold(s.clone(), |s, &(n, v)| rename(&s, n, v)))
        .collect();
    out
}

// TRLC-LINKS: REQ-TC-892
/// The object, broadcast flag and moved readers of the second load `s`: the statements
/// after the load that read the value where another may stand in, are not `direct` and
/// come before the first write of the object; `None` when there are none.
pub fn moved(d: &Desc, s: &Spill) -> Option<(usize, bool, Vec<usize>)> {
    let (def, obj, bcast) = d.stmts.iter().enumerate().find_map(|(j, st)| match *st {
        Stmt::Load { dst, obj, bcast } if dst == s.val && !d.scratch(obj) => Some((j, obj, bcast)),
        _ => None,
    })?;
    let end = (def + 1..d.stmts.len())
        .find(|&j| writes(d, &d.stmts[j], obj))
        .unwrap_or(d.stmts.len());
    let reads: Vec<usize> = (def + 1..end)
        .filter(|j| !s.direct.contains(j) && renamable(d, &d.stmts[*j], s.val))
        .collect();
    (!reads.is_empty()).then_some((obj, bcast, reads))
}

// TRLC-LINKS: REQ-TC-892
/// Whether statement `s` may write object `obj`: a store to it, a scatter into its region,
/// a guard whose routine may store to it.
fn writes(d: &Desc, s: &Stmt, obj: usize) -> bool {
    let region = d.objs[obj].region;
    match s {
        Stmt::Store { obj: o, .. } => *o == obj,
        Stmt::Scatter { obj: o, .. } => d.objs[*o].region == region,
        Stmt::Guard { writes, .. } => writes.as_ref().is_none_or(|w| w.contains(&obj)),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-892
/// The statements of `d` with each second load just before its first reader and its
/// readers renamed.
fn stmts(d: &Desc, done: &[Again]) -> Vec<Stmt> {
    let mut out = Vec::new();
    for (j, s) in d.stmts.iter().enumerate() {
        for a in done.iter().filter(|a| a.reads.first() == Some(&j)) {
            out.push(Stmt::Load {
                dst: a.new,
                obj: a.obj,
                bcast: a.bcast,
            });
        }
        let s = done
            .iter()
            .filter(|a| a.reads.contains(&j))
            .fold(s.clone(), |s, a| rename(&s, a.val, a.new));
        out.push(s);
    }
    out
}
