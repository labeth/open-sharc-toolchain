// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Groups the operations of straight code by the rounding they demand, where that saves
//! switches: `float` and 40-bit operations that do not depend on each other often alternate in
//! the source (two filters in one loop).
//!
//! In each run of instructions that may move, the demands are taken in one mode for as long as
//! the dependences allow, then in the other. For two kinds of operation that greedy order has
//! the fewest changes among all orders that start with a given kind, so trying both starts is
//! enough. The instructions without a demand follow the group of their first user, those
//! without a user the group of their last input. The order changes only where it has fewer
//! changes than the program's, counting the way back round for the body of a loop.

use super::{Lifted, Need};
use crate::mir::{Comp, MFunc, Reg, MI};
use crate::sched::FLAG_ALL;

/// Longer runs keep their order (the dependences are pairwise).
const LONGEST: usize = 400;

// TRLC-LINKS: REQ-TC-1542
/// Reorders the runs of `code`, whose instructions have the demands `needs`; `mf` is the
/// function they are of. The demands move with their instructions.
pub(super) fn cluster(mf: &MFunc, code: &mut Lifted, needs: &mut [Need]) {
    let mut s = 0;
    while s < code.insts.len() {
        let n = code.insts[s..]
            .iter()
            .take_while(|m| movable(mf, m))
            .count();
        if let Some(order) = better_order(code, needs, (s, s + n)) {
            let old: Vec<_> = order
                .iter()
                .map(|&k| (code.insts[s + k].clone(), code.wide[s + k], needs[s + k]))
                .collect();
            for (k, (mi, wide, need)) in old.into_iter().enumerate() {
                (code.insts[s + k], code.wide[s + k], needs[s + k]) = (mi, wide, need);
            }
        }
        s += n + 1;
    }
}

// TRLC-LINKS: REQ-TC-1542
/// Whether `mi` may move within its run: a computation, move or memory access on virtual
/// registers. Moves of argument, result and frame registers keep their place.
fn movable(mf: &MFunc, mi: &MI) -> bool {
    let kind = match mi {
        MI::Comp(_, Comp::Fixup(..)) => false,
        MI::Comp(..) | MI::Mov(..) | MI::Li(..) | MI::Ld(..) | MI::St(..) => true,
        MI::Modify(..) | MI::ModifyM(..) | MI::SlotAddr(..) => true,
        // A line marker goes with the instruction behind it; a loop's marker stays.
        MI::Loc(..) => mi.wcet_loop().is_none(),
        _ => false,
    };
    let (d, u) = mi.defs_uses();
    let fixed = |r: &Reg| !r.is_virtual() && !matches!(r, Reg::Sys(_));
    let moves_fixed = matches!(mi, MI::Mov(..)) && u.iter().any(fixed);
    let circular = |r: &Reg| mf.is_circ(*r);
    kind && !d.iter().any(fixed) && !moves_fixed && !d.iter().chain(&u).any(circular)
}

/// The changes of mode along `modes` (`true`: 40-bit), back to the start with `round`.
fn changes(mut modes: impl Iterator<Item = bool>, round: bool) -> usize {
    let Some(first) = modes.next() else { return 0 };
    let (mut last, mut n) = (first, 0);
    for m in modes {
        n += usize::from(m != last);
        last = m;
    }
    n + usize::from(round && last != first)
}

// TRLC-LINKS: REQ-TC-1542
/// The order (indices from `s`) of the run `s..e` with fewer changes of mode than it has.
fn better_order(code: &Lifted, needs: &[Need], (s, e): (usize, usize)) -> Option<Vec<usize>> {
    let need = &needs[s..e];
    let demands = need.iter().filter(|n| **n != Need::Any);
    let round = matches!(code.insts.get(e), Some(MI::LoopEnd(_)));
    let now = changes(demands.map(|n| *n == Need::R40), round);
    let real = |m: &&MI| !matches!(m, MI::Loc(..));
    if now < 2 || code.insts[s..e].iter().filter(real).count() > LONGEST {
        return None;
    }
    let ops = &code.insts[s..e];
    let preds = dependences(ops, flags_read_after(&code.insts[e..]));
    let mut best: Option<(usize, Vec<usize>)> = None;
    for start in [false, true] {
        let group = groups(need, &preds, start);
        let mut order: Vec<usize> = (0..ops.len()).collect();
        order.sort_by_key(|&k| (group[k], k));
        let modes = order.iter().filter(|&&k| need[k] != Need::Any);
        let n = changes(modes.map(|&k| need[k] == Need::R40), round);
        if n < best.as_ref().map_or(now, |b| b.0) {
            best = Some((n, order));
        }
    }
    best.map(|b| b.1)
}

// TRLC-LINKS: REQ-TC-1542
/// The group of each instruction when group 0 is in mode `start`: no instruction is in a group
/// before one of its inputs' (module doc).
fn groups(need: &[Need], preds: &[Vec<usize>], start: bool) -> Vec<usize> {
    let mut group: Vec<usize> = Vec::with_capacity(need.len());
    for (k, n) in need.iter().enumerate() {
        let after = preds[k].iter().map(|&p| group[p]).max().unwrap_or(0);
        let mode = start ^ (after % 2 == 1);
        let other = *n != Need::Any && (*n == Need::R40) != mode;
        group.push(after + usize::from(other));
    }
    // The first user's group for the instructions without a demand.
    let mut first_user = vec![usize::MAX; need.len()];
    for k in (0..need.len()).rev() {
        if need[k] == Need::Any && first_user[k] != usize::MAX {
            group[k] = first_user[k];
        }
        for &p in &preds[k] {
            first_user[p] = first_user[p].min(group[k]);
        }
    }
    group
}

// TRLC-LINKS: REQ-TC-1542
/// Whether the flags are read after the run, before control goes elsewhere.
fn flags_read_after(rest: &[MI]) -> bool {
    for mi in rest {
        if crate::blockdeps::reads_flags(mi) {
            return true;
        }
        if mi.is_branch() || matches!(mi, MI::Label(_)) {
            return false;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-1542
/// For each of `ops` the earlier ones it must stay behind: those it shares a written register
/// with (any two that touch PX or another system register), every earlier memory access (they
/// keep their order, volatile or not), its line marker, and what keeps the flags of each reader.
fn dependences(ops: &[MI], flags_live: bool) -> Vec<Vec<usize>> {
    let regs: Vec<_> = ops.iter().map(MI::defs_uses).collect();
    let system = |k: usize| {
        let (d, u) = &regs[k];
        d.iter().chain(u).any(|r| matches!(r, Reg::Sys(_)))
    };
    let memory = |k: usize| matches!(ops[k], MI::Ld(..) | MI::St(..));
    let hit = |x: &[Reg], y: &[Reg]| x.iter().any(|r| y.contains(r));
    let mut preds: Vec<Vec<usize>> = (0..ops.len())
        .map(|b| {
            let after = |&a: &usize| {
                let ((da, ua), (db, ub)) = (&regs[a], &regs[b]);
                hit(da, ub)
                    || hit(da, db)
                    || hit(ua, db)
                    || (system(a) && system(b))
                    || (memory(a) && memory(b))
                    || (a + 1 == b && matches!(ops[a], MI::Loc(..)))
            };
            (0..b).filter(after).collect()
        })
        .collect();
    for g in FLAG_ALL {
        for (a, b) in flag_order(ops, (g, flags_live)) {
            preds[b].push(a);
        }
    }
    preds
}

// TRLC-LINKS: REQ-TC-1542
/// The pairs (earlier, later) that keep the flags of group `g`: a reader stays behind its
/// writer, the writers before that one ahead of it, and the later writers behind the reader.
/// Flags read behind the run (`live`) are its last writer's.
fn flag_order(ops: &[MI], (g, live): (u8, bool)) -> Vec<(usize, usize)> {
    let writes = |k: &usize| crate::sched::flags_written(&ops[*k]).contains(&g);
    let reads = |k: &usize| crate::blockdeps::flag_groups_read(&ops[*k]).contains(&g);
    let writers: Vec<usize> = (0..ops.len()).filter(writes).collect();
    let mut out = Vec::new();
    let mut behind = |last: Option<usize>| {
        if let Some(w) = last {
            out.extend(writers.iter().filter(|k| **k < w).map(|&k| (k, w)));
        }
    };
    if live {
        behind(writers.last().copied());
    }
    let readers: Vec<(usize, Option<usize>)> = (0..ops.len())
        .filter(reads)
        .map(|r| (r, writers.iter().copied().rfind(|w| *w < r)))
        .collect();
    readers.iter().for_each(|(_, w)| behind(*w));
    for (r, w) in readers {
        out.extend(w.map(|w| (w, r)));
        out.extend(writers.iter().filter(|k| **k > r).map(|&k| (r, k)));
    }
    out
}
