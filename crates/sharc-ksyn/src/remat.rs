// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Rematerialization (REQ-TC-856, docs/design/ksyn.md 5.4): a rewrite of the description
//! that makes a computed value again after the exit guard from the values its computes
//! start from (loads, pins, invariants), instead of holding it in a register across the
//! guard or spilling it.
//!
//! The computes of the value's cone are cloned, with fresh values, just before the first
//! statement after the guard that reads it, and those reads take the clone. The cone's
//! loaded values are loads, which the scheduler loads again when their uses are far apart,
//! so the rewrite adds computes and no statements that touch memory. Like a spill, the
//! rewrite is validated against the description before it ([`crate::prep::Ctx::rewritten`]).

use crate::desc::{Desc, Stmt};

/// The most computes a cone may clone.
pub const MAX_CONE: usize = 8;

// TRLC-LINKS: REQ-TC-856
/// The exit guard's statement.
fn guard(d: &Desc) -> Option<usize> {
    d.stmts
        .iter()
        .position(|s| matches!(s, Stmt::Guard { exit: true, .. }))
}

/// What makes a value of a cone: nothing (a pin or an invariant), a load or a compute at a
/// statement, or something a cone may not clone (a gather, a compute writing a pin).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Maker {
    Leaf,
    Load(usize),
    Op(usize),
    Refused,
}

// TRLC-LINKS: REQ-TC-856
/// The maker of value `v`.
fn maker(d: &Desc, v: usize) -> Maker {
    if d.is_pinned(v) {
        return Maker::Leaf;
    }
    let pinned = |dsts: &[usize]| dsts.iter().any(|&w| d.is_pinned(w));
    let found = d.stmts.iter().enumerate().find_map(|(j, s)| match s {
        Stmt::Op { dsts, .. } if dsts.contains(&v) => Some(if pinned(dsts) {
            Maker::Refused
        } else {
            Maker::Op(j)
        }),
        Stmt::Load { dst, .. } if *dst == v => Some(Maker::Load(j)),
        Stmt::Gather { dst, .. } if *dst == v => Some(Maker::Refused),
        _ => None,
    });
    found.unwrap_or(Maker::Leaf)
}

/// A cone being collected: its computes' statements and its loaded values.
#[derive(Default)]
struct Cone {
    ops: Vec<usize>,
    loads: Vec<usize>,
    todo: Vec<(usize, usize)>,
}

impl Cone {
    // TRLC-LINKS: REQ-TC-856
    /// Take value `x` read at statement `reader` into the cone; `false` when it may not be.
    fn visit(&mut self, d: &Desc, x: usize, reader: usize) -> bool {
        match maker(d, x) {
            Maker::Leaf => true,
            Maker::Refused => false,
            Maker::Load(j) | Maker::Op(j) if j > reader => false,
            Maker::Load(_) => {
                if !self.loads.contains(&x) {
                    self.loads.push(x);
                }
                true
            }
            Maker::Op(j) => self.add_op(d, j),
        }
    }

    // TRLC-LINKS: REQ-TC-856
    /// Take the compute at statement `j` into the cone, its operands to visit.
    fn add_op(&mut self, d: &Desc, j: usize) -> bool {
        if self.ops.contains(&j) {
            return true;
        }
        let Stmt::Op { srcs, .. } = &d.stmts[j] else {
            return false;
        };
        self.ops.push(j);
        self.todo.extend(srcs.iter().map(|&s| (s, j)));
        self.ops.len() <= MAX_CONE
    }
}

// TRLC-LINKS: REQ-TC-856
/// The computes that make `v` from loads, pins and invariants, in statement order, and the
/// loaded values they read; `None` when `v` is not a compute's or its cone holds a gather,
/// writes a pinned value, reads a value of the iteration before, or has more than
/// [`MAX_CONE`] computes.
pub fn cone(d: &Desc, v: usize) -> Option<(Vec<usize>, Vec<usize>)> {
    let Maker::Op(j) = maker(d, v) else {
        return None;
    };
    let mut c = Cone::default();
    let mut ok = c.add_op(d, j);
    while let (true, Some((x, reader))) = (ok, c.todo.pop()) {
        ok = c.visit(d, x, reader);
    }
    c.ops.sort_unstable();
    c.loads.sort_unstable();
    ok.then_some((c.ops, c.loads))
}

// TRLC-LINKS: REQ-TC-856, REQ-TC-857
/// Whether `v` may be made again after the exit guard (a cone and reads that take a clone).
pub fn eligible(d: &Desc, v: usize) -> bool {
    cone(d, v).is_some() && reads_after(d, v).is_some()
}

// TRLC-LINKS: REQ-TC-856
/// The statements after the exit guard that read `v`, when a clone may stand in at every
/// one of them; `None` when there is none or one may not take a clone.
pub fn reads_after(d: &Desc, v: usize) -> Option<Vec<usize>> {
    let g = guard(d)?;
    let reads: Vec<usize> = (g + 1..d.stmts.len())
        .filter(|&j| crate::spill::reads(&d.stmts[j], v))
        .collect();
    let all = reads
        .iter()
        .all(|&j| crate::spill::renamable(d, &d.stmts[j], v));
    (all && !reads.is_empty()).then_some(reads)
}

// TRLC-LINKS: REQ-TC-856
/// The loaded values of `v`'s cone that no statement after the exit guard reads yet (the
/// loads a rematerialization may add).
pub fn extra_loads(d: &Desc, v: usize) -> usize {
    let Some(((_, loads), g)) = cone(d, v).zip(guard(d)) else {
        return 0;
    };
    let read = |x: usize| d.stmts[g + 1..].iter().any(|s| crate::spill::reads(s, x));
    loads.into_iter().filter(|&x| !read(x)).count()
}

/// One rematerialization placed: the clone statements (inserted before `first`), the
/// clone of the value, and the statements that read the clone.
struct Placed {
    val: usize,
    clone: usize,
    first: usize,
    stmts: Vec<Stmt>,
    reads: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-856
/// Description `d` with values `vals` made again after the exit guard (values whose cone or
/// reads do not allow it are left out). Values keep their indices; the clones follow them.
pub fn apply(d: &Desc, vals: &[usize]) -> Desc {
    let mut out = d.clone();
    let mut placed: Vec<Placed> = Vec::new();
    for (k, &v) in vals.iter().enumerate() {
        let (Some((ops, _)), Some(reads)) = (cone(d, v), reads_after(d, v)) else {
            continue;
        };
        let (stmts, map) = clones(&mut out, &ops, k);
        let Some(&(_, clone)) = map.iter().find(|m| m.0 == v) else {
            continue;
        };
        placed.push(Placed {
            val: v,
            clone,
            first: reads[0],
            stmts,
            reads,
        });
    }
    let mut stmts = Vec::new();
    for (j, s) in d.stmts.iter().enumerate() {
        for p in placed.iter().filter(|p| p.first == j) {
            stmts.extend(p.stmts.iter().cloned());
        }
        let s = placed
            .iter()
            .filter(|p| p.reads.contains(&j))
            .fold(s.clone(), |s, p| crate::spill::rename(&s, p.val, p.clone));
        stmts.push(s);
    }
    out.stmts = dead_free(&out, stmts);
    out
}

// TRLC-LINKS: REQ-TC-856
/// The computes at statements `ops` of `out` (its statements still the description's) again,
/// with fresh values (suffix `~mK`), and the map from each value to its clone.
fn clones(out: &mut Desc, ops: &[usize], k: usize) -> (Vec<Stmt>, Vec<(usize, usize)>) {
    let mut map: Vec<(usize, usize)> = Vec::new();
    let mut stmts = Vec::new();
    for &j in ops {
        let Stmt::Op { opc, dsts, srcs } = out.stmts[j].clone() else {
            continue;
        };
        let cloned = |s: &usize| map.iter().find(|m| m.0 == *s).map_or(*s, |m| m.1);
        let srcs = srcs.iter().map(cloned).collect();
        let mut fresh = Vec::new();
        for w in dsts {
            out.vals.push(format!("{}~m{k}", out.vals[w]));
            map.push((w, out.vals.len() - 1));
            fresh.push(out.vals.len() - 1);
        }
        stmts.push(Stmt::Op {
            opc,
            dsts: fresh,
            srcs,
        });
    }
    (stmts, map)
}

// TRLC-LINKS: REQ-TC-856
/// `stmts` without the computes no statement reads any more (a value read only after the
/// guard moves there instead of being made twice).
fn dead_free(d: &Desc, mut stmts: Vec<Stmt>) -> Vec<Stmt> {
    loop {
        let dead = stmts.iter().position(|s| match s {
            Stmt::Op { dsts, .. } => dsts
                .iter()
                .all(|&w| !d.is_pinned(w) && !stmts.iter().any(|t| crate::spill::reads(t, w))),
            _ => false,
        });
        match dead {
            Some(j) => {
                stmts.remove(j);
            }
            None => return stmts,
        }
    }
}
