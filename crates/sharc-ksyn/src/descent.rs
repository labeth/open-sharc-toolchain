// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The II descent (docs/design/ksyn.md 5.10, REQ-TC-1200): once the core's sweep found a
//! schedule, the IIs just below it run again, each seeded with the times of the best schedule
//! so far placed again at the lower II in their own order. A fresh placement at a tighter II
//! loses the short lifetimes the found schedule has (trk's quiet kernel: about 750 live
//! register-rows at II 75, 1000 to 1500 for the fresh placements at 70 to 74, against 15
//! registers a row); the seed keeps them, and the rounds after it repair as the sweep's do.

use std::collections::BTreeSet;

use crate::core::{seeded_rounds_at_ii, Hit, Ran, Seed, Start, Watch};
use crate::ims::{Carry, Ims};
use crate::ir::Unit;
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::rows::{At, Params, Rows};

/// How far the descent goes: not below the II `lb`, at most `depth` IIs below the best
/// schedule at a time, each run within `effort` engine steps (none: unlimited).
pub(crate) struct Descent {
    pub lb: i32,
    pub depth: i32,
    pub effort: Option<u64>,
}

// TRLC-LINKS: REQ-TC-1200
/// The II descent from `hit` (the sweep's schedule) as far as `how` allows: a schedule found
/// becomes the best and the descent goes on below it. The best schedule found, `hit` when
/// none below it.
pub(crate) fn descend(cx: &Ctx, start: &Start, (hit, how, who): (Hit, &Descent, &str)) -> Hit {
    let never = || false;
    let watch = Watch {
        cap: how.effort.unwrap_or(u64::MAX),
        settled: &never,
    };
    let mut best = hit;
    while let Some(lower) = below((cx, start), (&best, how, &watch), who) {
        best = lower;
    }
    best
}

// TRLC-LINKS: REQ-TC-1200
/// The first schedule of the IIs from `best`'s II less 1 down to less `how.depth` (not below
/// `how.lb`), each seeded from `best`; `None` when none has one.
fn below(
    (cx, start): (&Ctx, &Start),
    (best, how, watch): (&Hit, &Descent, &Watch),
    who: &str,
) -> Option<Hit> {
    let at = best.sched.ii;
    let d = crate::spill::apply_rounds(cx.d, &best.spills);
    let rcx = Ctx::rewritten(&d, cx.orig, cx.m);
    for ii in (how.lb.max(at - how.depth)..at).rev() {
        let Some(times) = seed(&rcx, &best.params, (at, ii)) else {
            continue;
        };
        let from = Seed {
            rounds: best.spills.clone(),
            params: best.params.clone(),
            carry: Carry::seeded(d.stmts.clone(), times),
        };
        let ran = seeded_rounds_at_ii(cx, start, (ii, Some(watch), from));
        if start.log {
            eprintln!("descent {at} -> {ii}: {}", ran_text(&ran));
        }
        if crate::phase::on() {
            eprintln!(
                "phases {who} descent ii {ii}: effort {:.3e} rounds {} | {}",
                ran.spent as f64,
                ran.starts.len(),
                ran.phases.text()
            );
        }
        if let Ok(Some(h)) = ran.hit {
            return Some(h);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-1200
/// The times `p.times` (a schedule at `at`) placed again at `to` by [`retimed`]: from the
/// latest node down, then from the earliest up, around the schedule's first time, its middle
/// and its last; the first that places every node. `None` when none does or a node has no
/// time.
fn seed(cx: &Ctx, p: &Params, (at, to): (i32, i32)) -> Option<Vec<Option<At>>> {
    let times = &p.times;
    let n = cx.g.ops.len();
    let placed = || times.iter().flatten().map(|a| a.0);
    let (lo, hi) = (placed().min()?, placed().max()?);
    let tries = [lo, (lo + hi) / 2, hi]
        .into_iter()
        .flat_map(|q| [(true, q), (false, q)]);
    for (back, pivot) in tries {
        let mut s = Ims::new(Rows::new(cx, p, to), None)?;
        if times.len() != n || (0..n).any(|o| s.rows.is_node(o) && times[o].is_none()) {
            return None;
        }
        if retimed(&mut s, times, (at, back, pivot)) {
            let at = |o: usize| s.rows.is_node(o).then(|| s.rows.placed(o)).flatten();
            return Some((0..n).map(at).collect());
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-1200
/// Place the nodes of `times` (a schedule at the II `from`) in the order of their times
/// (`back`: the latest first), the nodes that take whole instructions (the guard, register
/// transfers) before the others: each at the time nearest its old time scaled to this II
/// around `pivot` where the table has room, on its old bus when it can, within one II and its
/// window from the placed nodes. The nodes left go to iterative modulo scheduling. Whether
/// every node is placed with every edge kept.
pub(crate) fn retimed(
    s: &mut Ims,
    times: &[Option<At>],
    (from, back, pivot): (i32, bool, i32),
) -> bool {
    let ii = s.rows.ii;
    let whole = |o: usize| !matches!(s.rows.cx.unit(o), Unit::Mul | Unit::Alu | Unit::Mem);
    let mut order: Vec<(bool, i32, usize)> = (0..s.rows.cx.g.ops.len())
        .filter(|&o| s.rows.is_node(o))
        .filter_map(|o| Some((!whole(o), times.get(o).copied().flatten()?.0, o)))
        .collect();
    order.sort_unstable_by_key(|&(w, t, o)| (w, if back { -t } else { t }, o));
    let mut left = BTreeSet::new();
    for (_, t0, o) in order {
        let want = pivot + ((t0 - pivot) * ii).div_euclid(from.max(1));
        let bus = times[o].map_or(Bus::Dm, |a| a.1);
        if !put_near(s, (o, bus), (want, back)) {
            left.insert((s.rank[o], o));
        }
    }
    (left.is_empty() && s.edges_hold()) || s.iterate(left)
}

// TRLC-LINKS: REQ-TC-1200
/// Node `o` (`bus`: where it was) at the first time with room from `want` (`back`: down, else
/// up) within one II and its window; whether it found one.
fn put_near(s: &mut Ims, (o, bus): (usize, Bus), (want, back): (i32, bool)) -> bool {
    let ii = s.rows.ii;
    let (lo, hi) = s.window(o);
    let mem = s.rows.cx.unit(o) == Unit::Mem;
    let mut fits = |t: i32| (mem && s.rows.put_on(o, t, bus)) || s.rows.put(o, t);
    if back {
        let top = want.min(hi);
        (lo.max(top - ii + 1)..=top).rev().any(&mut fits)
    } else {
        let low = want.max(lo);
        (low..=hi.min(low + ii - 1)).any(&mut fits)
    }
}

// TRLC-LINKS: REQ-TC-1200
/// What a seeded run gave, for the engine's log.
fn ran_text(ran: &Ran) -> String {
    match &ran.hit {
        Ok(Some(h)) => format!("II {} ({} rounds)", h.sched.ii, ran.judged),
        Ok(None) => format!("none ({} rounds)", ran.judged),
        Err(c) => format!("capped {}", c.0),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::search::{search_why, Budget};
    use sharc_isa::target::Cpu;

    /// Two chains through a record, a table and a stream: a few rows of each kind.
    const CHAINS: &str = "
kernel chains
lanes 2
region C table bus=any
region S record bus=pm
region IO stream step=1 circ bus=dm
obj C.k x=1.0f y=1.0f
obj C.j x=0.5f y=0.5f
obj S.s
obj S.r
u = load IO@0
k = load C.k
j = load C.j
s = load S.s
r = load S.r
t = fmul u k
n = fadd t s
m = fmul n j
q = fsub m r
store S.s n
store S.r q
store IO@0 q
";

    // TRLC-LINKS: REQ-TC-1200
    /// A schedule found at II `ii` placed again at `2 ii` around time 0 (from the earliest
    /// node up) lands every node at twice its time: the order and the spacing are kept.
    #[test]
    fn retimed_scales_the_times() {
        let d = crate::ksd::parse(CHAINS).expect("parses");
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let cx = Ctx::new(&d, crate::model::Model::new(cpu));
            let b = Budget {
                ii_span: 16,
                stages: 3,
                core: 2,
                swing: true,
                chains: true,
                jobs: 1,
                ..Budget::default()
            };
            let f = search_why(&cx, b).expect("schedules");
            let p = f.knobs.core.expect("the core's");
            let rd = crate::spill::apply_rounds(&d, &f.spills);
            let rcx = Ctx::rewritten(&rd, &d, cx.m);
            let ii = f.sched.ii;
            let mut s = Ims::new(Rows::new(&rcx, &p, 2 * ii), None).expect("ims");
            assert!(retimed(&mut s, &p.times, (ii, false, 0)), "{cpu:?}");
            let moved = (0..p.times.len())
                .filter(|&o| s.rows.is_node(o))
                .find(|&o| s.rows.t[o] != p.times[o].map(|a| 2 * a.0));
            assert_eq!(moved, None, "{cpu:?}");
        }
    }
}
