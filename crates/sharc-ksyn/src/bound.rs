// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Lower bounds of the initiation interval (docs/design/ksyn.md 3.3), each with the limit
//! that sets it, so a search that stops at a bound, or a description that cannot reach it,
//! says which limit of the machine or of the engine is in the way.

use crate::desc::{Bus, RegionKind};
use crate::ir::{Kind, Unit};
use crate::prep::Ctx;

/// One lower bound of II and the limit behind it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limit {
    pub ii: i32,
    /// What sets it, in words (the counts that give `ii`).
    pub why: String,
}

/// Every lower bound of a description's II.
#[derive(Clone, Debug)]
pub struct Bounds {
    pub limits: Vec<Limit>,
}

impl Bounds {
    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// The bounds of `cx` for a search that keeps each iteration within `stages` IIs.
    pub fn of(cx: &Ctx, stages: i32) -> Bounds {
        let mut limits = vec![compute(cx), buses(cx), recurrence(cx)];
        limits.push(path(cx, stages));
        limits.extend(exit_tail(cx, stages));
        Bounds { limits }
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// The binding bound (the first of the highest).
    pub fn top(&self) -> &Limit {
        let hi = self.limits.iter().map(|l| l.ii).max().unwrap_or(1);
        self.limits
            .iter()
            .find(|l| l.ii == hi)
            .expect("bounds are never empty")
    }

    // TRLC-LINKS: REQ-TC-840
    /// One line: every bound, the binding one first.
    pub fn text(&self) -> String {
        let top = self.top();
        let rest: Vec<String> = self
            .limits
            .iter()
            .filter(|l| *l != top)
            .map(|l| format!("{} ({})", l.ii, l.why))
            .collect();
        format!("{} ({}); also {}", top.ii.max(1), top.why, rest.join(", "))
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-840
/// Compute instructions: one compute field per instruction, holding one op or a
/// multiplier/ALU pair of the multifunction table; a select's compare takes the ALU field and
/// its copy a whole instruction; a guard counts two (its empty instruction, and the
/// compute-free one before it on SHARC+, counted on both CPUs as the search always has).
fn compute(cx: &Ctx) -> Limit {
    let [mf_mul, mf_alu, lone, solo] = (0..cx.g.ops.len())
        .map(|o| compute_of(cx, o))
        .fold([0; 4], |a, b| std::array::from_fn(|i| a[i] + b[i]));
    Limit {
        ii: lone + solo + i32::max(mf_mul, mf_alu),
        why: format!(
            "compute: {mf_mul} multifunction multiplies, {mf_alu} multifunction ALU ops, \
             {lone} single-field ops, {solo} instructions alone"
        ),
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-840
/// What op `o` adds to [`compute`]'s counts: multifunction multiplies, multifunction ALU
/// ops, single-field ops and instructions alone.
fn compute_of(cx: &Ctx, o: usize) -> [i32; 4] {
    match (cx.unit(o), cx.roles[o].is_some()) {
        (Unit::Mul, true) => [1, 0, 0, 0],
        (Unit::Alu, true) => [0, 1, 0, 0],
        (Unit::Mul | Unit::Alu, false) => [0, 0, 1, 0],
        (Unit::Call, _) => [0, 0, 0, 2],
        (Unit::Sel, _) => [0, 0, 1, 1],
        // a conditional lane store: no compute beside it (REQ-TC-902)
        _ if cx.tf_lane(o) => [0, 0, 0, 1],
        _ => [0; 4],
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-840
/// Data buses: one DM and one PM access per instruction; a region the description puts on a
/// bus keeps it, a region on either bus takes one bus for all its accesses (tables choose per
/// access); gathers, guards, selects' copies, register transfers and lane stores take whole
/// instructions' memory slots. PM accesses past the conflict cache's entries (`sets x ways`,
/// `Machine::pm_conflict`) each stall at least one cycle per iteration (REQ-TC-894).
fn buses(cx: &Ctx) -> Limit {
    let d = cx.d;
    let (per_region, alone) = accesses(cx);
    let pm = cx.m.pm();
    let mut load = BusLoad {
        cap: (pm.sets * pm.ways) as i32,
        ..BusLoad::default()
    };
    for (r, reg) in d.regions.iter().enumerate() {
        load.add(reg, per_region[r]);
    }
    let names = |b: Bus| {
        let v: Vec<&str> = (0..d.regions.len())
            .filter(|&r| d.regions[r].bus == b && per_region[r] > 0)
            .map(|r| d.regions[r].name.as_str())
            .collect();
        v.join(" ")
    };
    let (ii, capped) = (load.split(), load.capped());
    let cache = if capped {
        format!(", {} PM accesses without conflict stalls", load.cap)
    } else {
        String::new()
    };
    Limit {
        ii: ii + alone,
        why: format!(
            "data buses: {} accesses on DM only [{}], {} on PM only [{}], {} on either, \
             {alone} instructions without another access{cache}",
            load.dm,
            names(Bus::Dm),
            load.pm,
            names(Bus::Pm),
            load.free + load.whole.iter().sum::<i32>()
        ),
    }
}

// TRLC-LINKS: REQ-TC-840
/// Loads and stores per region, and the instructions that take both memory slots (gathers,
/// guards, selects' copies, register transfers; a lane store two: its transfer to the
/// scratch DAG register and its one-word store; a conditional lane store one).
fn accesses(cx: &Ctx) -> (Vec<i32>, i32) {
    let mut per_region = vec![0i32; cx.d.regions.len()];
    let mut alone = 0;
    for (o, op) in cx.g.ops.iter().enumerate() {
        match op.kind {
            Kind::Store { lane: Some(_), .. } if cx.tf_lane(o) => alone += 1,
            Kind::Store { lane: Some(_), .. } | Kind::Load { via: true, .. } => alone += 2,
            Kind::Load { obj, .. } | Kind::Store { obj, .. } => {
                per_region[cx.d.objs[obj].region] += 1
            }
            _ => {
                let solo = matches!(
                    cx.unit(o),
                    Unit::Gather | Unit::Call | Unit::Sel | Unit::Move
                );
                alone += i32::from(solo)
            }
        }
    }
    (per_region, alone)
}

/// Accesses by the bus they may take.
#[derive(Default)]
struct BusLoad {
    /// On DM only, on PM only, split at will (tables).
    dm: i32,
    pm: i32,
    free: i32,
    /// Per region on either bus: its accesses, all on one bus.
    whole: Vec<i32>,
    /// PM accesses the conflict cache holds without stalls.
    cap: i32,
}

impl BusLoad {
    // TRLC-LINKS: REQ-TC-840
    /// Count `n` accesses of region `reg`.
    fn add(&mut self, reg: &crate::desc::Region, n: i32) {
        match (reg.bus, reg.kind) {
            (Bus::Dm, _) => self.dm += n,
            (Bus::Pm, _) => self.pm += n,
            (Bus::Any, RegionKind::Table) => self.free += n,
            (Bus::Any, _) => self.whole.push(n),
        }
    }

    // TRLC-LINKS: REQ-TC-840
    /// The fewest cycles the accesses take (exact, over the reachable DM sums of `whole`).
    fn split(&self) -> i32 {
        let total: i32 = self.whole.iter().sum();
        let mut reach = vec![false; total as usize + 1];
        reach[0] = true;
        for &w in &self.whole {
            for s in (w as usize..reach.len()).rev() {
                reach[s] |= reach[s - w as usize];
            }
        }
        (0..=total)
            .filter(|&s| reach[s as usize])
            .map(|s| self.busier(self.dm + s, self.pm + total - s))
            .min()
            .unwrap_or(self.dm.max(self.pm))
    }

    // TRLC-LINKS: REQ-TC-840, REQ-TC-894
    /// The fewest cycles with `a` accesses on DM and `b` on PM, the free ones split at
    /// will: the busier bus, plus a stall per PM access past the conflict cache.
    fn busier(&self, a: i32, b: i32) -> i32 {
        (0..=self.free)
            .map(|x| self.cycles(a + self.free - x, b + x))
            .min()
            .unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-894
    /// The cycles of `d` DM and `p` PM accesses.
    fn cycles(&self, d: i32, p: i32) -> i32 {
        d.max(p) + (p - self.cap).max(0)
    }

    // TRLC-LINKS: REQ-TC-894
    /// Whether the conflict cache raises the bound (without it the busier bus alone).
    fn capped(&self) -> bool {
        let open = BusLoad {
            cap: i32::MAX,
            whole: self.whole.clone(),
            ..*self
        };
        open.split() < self.split()
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-840
/// Recurrences: the latency around every memory or register cycle over its distance.
fn recurrence(cx: &Ctx) -> Limit {
    Limit {
        ii: cx.rec_mii(),
        why: "recurrence: latency around a loop-carried cycle".into(),
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-840
/// The iteration's critical path: the engine keeps each iteration's ops within `stages`
/// IIs (the emitter's limit, docs/design/ksyn.md 5), so the latency-weighted longest path
/// plus its last instruction fits in that window.
fn path(cx: &Ctx, stages: i32) -> Limit {
    let h = cx.height.iter().copied().max().unwrap_or(0);
    Limit {
        ii: (h + 1 + stages.max(1) - 1) / stages.max(1),
        why: format!(
            "critical path: {} cycles of latency within {} stage(s) of an iteration",
            h + 1,
            stages.max(1)
        ),
    }
}

// TRLC-LINKS: REQ-TC-820, REQ-TC-840
/// An exit guard's tail: every store of the iteration follows the guard (docs/design/ksyn.md
/// 3.6), so the latency up to the guard, its instruction and the stores' instructions (two
/// per instruction, a lane store two instructions, a conditional one one) fit within the
/// stages.
fn exit_tail(cx: &Ctx, stages: i32) -> Option<Limit> {
    if !cx.d.exit_guard() {
        return None;
    }
    let g = cx.g.ops.iter().position(|o| o.kind == Kind::Guard)?;
    let depth = depths(cx);
    let (mut plain, mut lane, mut tf) = (0, 0, 0);
    for (o, op) in cx.g.ops.iter().enumerate() {
        match op.kind {
            Kind::Store { obj, .. } if cx.d.scratch(obj) => {}
            Kind::Store { lane: Some(_), .. } if cx.tf_lane(o) => tf += 1,
            Kind::Store { lane: Some(_), .. } => lane += 1,
            Kind::Store { .. } => plain += 1,
            _ => {}
        }
    }
    let tail = depth[g] + 1 + 2 * lane + tf + (plain + 1) / 2;
    let lane = lane + tf;
    let st = stages.max(1);
    Some(Limit {
        ii: (tail + st - 1) / st,
        why: format!(
            "exit guard tail: {} cycles to the guard, its instruction, {plain} stores and \
             {lane} lane stores after it within {st} stage(s)",
            depth[g]
        ),
    })
}

// TRLC-LINKS: REQ-TC-845
/// Computed values that cross an exit guard in registers: made by an op the guard depends
/// on and read by one it does not (an op after the guard, or one whose result is held
/// until a store after it). Each holds a register at the guard unless spilled or computed
/// again from loads; `None` without an exit guard.
pub fn guard_live(cx: &Ctx) -> Option<Vec<usize>> {
    if !cx.d.exit_guard() {
        return None;
    }
    let g = cx.g.ops.iter().position(|o| o.kind == Kind::Guard)?;
    let loads = |k: usize| matches!(cx.g.ops[k].kind, Kind::Load { .. });
    let before = |k: usize| k == g || cx.precedes(k, g);
    let crosses = |v: usize| {
        cx.g.prod[v].is_some_and(|p| before(p) && !loads(p))
            && cx.g.uses[v].iter().any(|&(u, _)| !before(u))
    };
    Some((0..cx.d.vals.len()).filter(|&v| crosses(v)).collect())
}

// TRLC-LINKS: REQ-TC-840
/// Latency-weighted longest path from the iteration's start to each op (same-iteration
/// edges run forward in description order).
fn depths(cx: &Ctx) -> Vec<i32> {
    let mut d = vec![0i32; cx.g.ops.len()];
    for o in 0..cx.g.ops.len() {
        let forward = cx.outs[o]
            .iter()
            .map(|&e| cx.g.edges[e])
            .filter(|e| e.dist == 0 && e.to > o);
        for e in forward {
            d[e.to] = d[e.to].max(d[o] + e.lat);
        }
    }
    d
}
