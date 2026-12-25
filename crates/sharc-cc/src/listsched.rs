// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! List scheduling of straight-line code for SHARC+ (`-mcpu=adsp-2156x`), on virtual registers
//! before allocation, after modulo scheduling ([`crate::sched::pipeline`]).
//!
//! Every run of consecutive simple operations (those a pipelined loop body may hold,
//! [`crate::sched::straight_op`]) is reordered within its dependences
//! ([`crate::sched::straight_deps`], refined outside SIMD regions by [`crate::addrspan::Spans`]
//! and distinct stack/absolute addresses): at each cycle the ready operation with the longest
//! latency-weighted path to the end of the run goes next (critical-path list scheduling), so
//! independent work fills the stall cycles of two-cycle results and DAG loads. Ties keep
//! program order.
//!
//! The ADSP-2146x keeps its program order (its results are ready in the next instruction for
//! almost everything, and its output is held byte-identical by the golden guard).

use crate::addrspan::{Span, Spans};
use crate::mir::{Addr, Class, MFunc, Reg, MI};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

// TRLC-LINKS: REQ-TC-095, REQ-TC-607
/// Reorders the straight-line runs of `mf` for the target in effect (SHARC+ only).
pub fn run(mf: &mut MFunc) {
    if !crate::target::cpu().has_dp() {
        return;
    }
    let plans = plan_runs(mf);
    for (k, new_ord) in plans {
        let run: Vec<MI> = mf.insts[k..k + new_ord.len()].to_vec();
        for (j, o) in new_ord.into_iter().enumerate() {
            mf.insts[k + j] = run[o].clone();
        }
    }
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-352, REQ-TC-680
/// Computes new orders for all eligible straight-line runs while `mf` is immutable so one
/// [`Spans`] analysis serves the whole function.
fn plan_runs(mf: &MFunc) -> Vec<(usize, Vec<usize>)> {
    let spans = Spans::new(mf);
    let taken = address_taken_slots(mf);
    let simd = simd_flags(mf);
    let live = simd
        .iter()
        .any(|&s| s)
        .then(|| SimdLiveCtx::build(mf, &simd));
    let mut out = Vec::new();
    let mut k = 0;
    while k < mf.insts.len() {
        let n = mf.insts[k..]
            .iter()
            .take_while(|mi| crate::sched::straight_op(mi))
            .count();
        if n >= 3 {
            let deps = run_deps(mf, &mf.insts[k..k + n], (&spans, &taken, simd[k]));
            let ord = order_run((mf, live.as_ref()), (k, n, simd[k]), &deps);
            out.push((k, ord));
        }
        k += n.max(1);
    }
    out
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-680
fn order_run(
    (mf, live): (&MFunc, Option<&SimdLiveCtx>),
    (k, n, is_simd): (usize, usize, bool),
    deps: &[(usize, usize, i32)],
) -> Vec<usize> {
    match live {
        Some(ctx) if is_simd => order_simd((mf, ctx), (k, n), deps),
        _ => order(n, deps),
    }
}

// TRLC-LINKS: REQ-TC-095
/// Per instruction: whether it executes inside a `SimdOn..SimdOff` region.
fn simd_flags(mf: &MFunc) -> Vec<bool> {
    let mut on = false;
    mf.insts
        .iter()
        .map(|mi| {
            match mi {
                MI::SimdOn(..) => on = true,
                MI::SimdOff(_) => on = false,
                _ => {}
            }
            on
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-095
/// Stack slots whose address escapes via `MI::SlotAddr`.
fn address_taken_slots(mf: &MFunc) -> BTreeSet<u32> {
    mf.insts
        .iter()
        .filter_map(|mi| match mi {
            MI::SlotAddr(_, s, _) => Some(*s),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-352
/// Dependences of straight-line `ops`, dropping memory-only edges between accesses proven
/// disjoint by [`Spans`], stack slots, or global symbols (outside SIMD regions).
fn run_deps(
    mf: &MFunc,
    ops: &[MI],
    (spans, taken, simd): (&Spans, &BTreeSet<u32>, bool),
) -> Vec<(usize, usize, i32)> {
    let mut deps = crate::sched::straight_deps(mf, (ops, simd));
    if simd {
        return deps;
    }
    let op_spans: Vec<Option<Span>> = ops
        .iter()
        .map(|mi| access(mi).and_then(|a| spans.of(a)))
        .collect();
    deps.retain(|&(f, t, _)| {
        !mem_apart(
            (&ops[f], op_spans[f]),
            (&ops[t], op_spans[t]),
            (spans, taken),
        )
    });
    deps
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-352
/// Plain load/store address of `mi`.
fn access(mi: &MI) -> Option<&Addr> {
    match mi {
        MI::Ld(_, _, a) | MI::St(_, _, a) => Some(a),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-352
/// Whether `x` and `y` share any defined/used register.
fn share_registers(x: &MI, y: &MI) -> bool {
    let (dx, ux) = x.defs_uses();
    let (dy, uy) = y.defs_uses();
    let hit = |d: &[Reg], o: &[Reg]| d.iter().any(|r| o.contains(r));
    hit(&dx, &uy) || hit(&dx, &dy) || hit(&dy, &ux)
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-352
/// Whether plain accesses `x` and `y` have no register dependence and provably disjoint
/// memory addresses (scalar mode only).
fn mem_apart(
    (x, sx): (&MI, Option<Span>),
    (y, sy): (&MI, Option<Span>),
    (spans, taken): (&Spans, &BTreeSet<u32>),
) -> bool {
    let (Some(ax), Some(ay)) = (access(x), access(y)) else {
        return false;
    };
    if share_registers(x, y) {
        return false;
    }
    addrs_apart((ax, sx), (ay, sy), (spans, taken))
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-352
/// Address disjointness via `Spans`, stack slots, or absolute symbols.
fn addrs_apart(
    (ax, sx): (&Addr, Option<Span>),
    (ay, sy): (&Addr, Option<Span>),
    (spans, taken): (&Spans, &BTreeSet<u32>),
) -> bool {
    if sx.zip(sy).is_some_and(|(a, b)| spans.apart(&a, &b)) {
        return true;
    }
    slot_or_abs_apart(ax, ay, taken)
}

// TRLC-LINKS: REQ-TC-095
/// Disjointness of `Addr::Slot` (private or distinct) and distinct `Addr::Abs`.
fn slot_or_abs_apart(ax: &Addr, ay: &Addr, taken: &BTreeSet<u32>) -> bool {
    match (ax, ay) {
        (Addr::Slot(s1, w1), Addr::Slot(s2, w2)) => s1 != s2 || w1 != w2,
        (Addr::Abs(s1, o1), Addr::Abs(s2, o2)) => s1 != s2 || o1 != o2,
        (Addr::Slot(s, _), _) | (_, Addr::Slot(s, _)) => !taken.contains(s),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-260
/// The list-scheduled order of `n` operations under `deps` (from, to, latency; from < to):
/// at each cycle the ready operation with the longest path to the end goes first, ties in
/// program order. Linear in the dependences apart from the ready queues' logarithm.
fn order(n: usize, deps: &[(usize, usize, i32)]) -> Vec<usize> {
    let g = Graph::new(n, deps);
    let prio = g.critical_paths();
    let mut st = State::new(&g, &prio);
    let mut order = Vec::with_capacity(n);
    while let Some(k) = st.pick(&prio) {
        st.place(&g, k, &prio);
        order.push(k);
    }
    order
}

/// The dependences of a run as adjacency lists, built once: (successor, latency) per
/// operation, and the number of dependences into each (one per edge, repeats counted).
struct Graph {
    succ: Vec<Vec<(usize, i32)>>,
    npred: Vec<usize>,
}

impl Graph {
    // TRLC-LINKS: REQ-TC-095, REQ-TC-260
    /// The graph of `n` operations and the edges (from, to, latency), from before to.
    fn new(n: usize, deps: &[(usize, usize, i32)]) -> Graph {
        let mut g = Graph {
            succ: vec![Vec::new(); n],
            npred: vec![0; n],
        };
        for &(f, t, lat) in deps {
            g.succ[f].push((t, lat));
            g.npred[t] += 1;
        }
        g
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-260
    /// Latency-weighted longest path from each operation to the end of the run (edges go
    /// forward in program order, so one backward pass sees every successor's path first).
    fn critical_paths(&self) -> Vec<i32> {
        let n = self.succ.len();
        let mut p = vec![1i32; n];
        for k in (0..n).rev() {
            let succ = self.succ[k].iter();
            p[k] = succ.map(|&(t, lat)| lat.max(1) + p[t]).max().unwrap_or(1);
        }
        p
    }
}

/// The list scheduler's progress. An operation whose predecessors are all placed is ready
/// at a fixed cycle (the latest predecessor start plus its latency): it waits in `waiting`
/// (ordered by ready cycle, longer path, program order) until the current cycle reaches it,
/// then joins `avail` (longer path, program order). At each step the operation of the
/// smallest (max(ready, cycle), -path, index) starts: the first of `avail` if any (all of
/// them start at `cycle`, all waiting ones later), else the first waiting one.
struct State {
    left: Vec<usize>,
    ready: Vec<i32>,
    waiting: BinaryHeap<Reverse<(i32, i32, usize)>>,
    avail: BinaryHeap<Reverse<(i32, usize)>>,
    cycle: i32,
}

impl State {
    // TRLC-LINKS: REQ-TC-095, REQ-TC-260
    /// Nothing placed: the operations without predecessors are ready at cycle 0.
    fn new(g: &Graph, prio: &[i32]) -> State {
        let n = g.npred.len();
        let mut st = State {
            left: g.npred.clone(),
            ready: vec![0; n],
            waiting: BinaryHeap::new(),
            avail: BinaryHeap::new(),
            cycle: 0,
        };
        for k in (0..n).filter(|&k| g.npred[k] == 0) {
            st.waiting.push(Reverse((0, -prio[k], k)));
        }
        st
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-260
    /// The operation that starts next (`None` when every operation is placed).
    fn pick(&mut self, prio: &[i32]) -> Option<usize> {
        while let Some(&Reverse((r, _, k))) = self.waiting.peek() {
            if r > self.cycle {
                break;
            }
            self.waiting.pop();
            self.avail.push(Reverse((-prio[k], k)));
        }
        if let Some(Reverse((_, k))) = self.avail.pop() {
            return Some(k);
        }
        let Reverse((r, _, k)) = self.waiting.pop()?;
        self.cycle = r;
        Some(k)
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-260
    /// Starts `k` at the current cycle and releases the successors it was the last
    /// unplaced predecessor of.
    fn place(&mut self, g: &Graph, k: usize, prio: &[i32]) {
        let s = self.cycle;
        self.cycle = s + 1;
        for &(t, lat) in &g.succ[k] {
            self.ready[t] = self.ready[t].max(s + lat);
            self.left[t] -= 1;
            if self.left[t] == 0 {
                self.waiting.push(Reverse((self.ready[t], -prio[t], t)));
            }
        }
    }
}

/// Precomputed R-class liveness and SIMD-body membership for pressure-bounded scheduling
/// inside `SimdOn..SimdOff` regions.
struct SimdLiveCtx {
    cfg: crate::regalloc::Cfg,
    r_segs: BTreeMap<Reg, Vec<(usize, usize)>>,
    region_of: Vec<Option<usize>>,
    region_regs: Vec<BTreeSet<Reg>>,
}

impl SimdLiveCtx {
    // TRLC-LINKS: REQ-TC-680
    /// Builds function-wide R-class liveness segments and per-SIMD-body referenced sets.
    fn build(mf: &MFunc, simd: &[bool]) -> SimdLiveCtx {
        let cfg = crate::regalloc::cfg(mf);
        let r_segs = crate::regalloc::segments(mf, &cfg)
            .into_iter()
            .filter(|(r, _)| mf.class_of(*r) == Some(Class::R))
            .collect();
        let (region_of, region_regs) = collect_simd_body_regs(mf, simd);
        SimdLiveCtx {
            cfg,
            r_segs,
            region_of,
            region_regs,
        }
    }

    // TRLC-LINKS: REQ-TC-680
    fn block_of(&self, k: usize) -> usize {
        self.cfg
            .blocks
            .partition_point(|&(s, _)| s <= k)
            .saturating_sub(1)
    }

    // TRLC-LINKS: REQ-TC-680
    fn is_live_out(&self, (k, n): (usize, usize), r: Reg) -> bool {
        let Some(segs) = self.r_segs.get(&r) else {
            return false;
        };
        let bi = self.block_of(k);
        let (_, e) = self.cfg.blocks[bi];
        if k + n < e {
            let p = 2 * (k + n);
            return segs.iter().any(|&(a, b)| a <= p && p <= b);
        }
        self.cfg.succs[bi].iter().any(|&sb| {
            let p = 2 * self.cfg.blocks[sb].0;
            segs.iter().any(|&(a, _)| a == p)
        })
    }

    // TRLC-LINKS: REQ-TC-680
    fn is_live_at_entry(&self, k: usize, r: Reg) -> bool {
        let p = 2 * k;
        self.r_segs
            .get(&r)
            .is_some_and(|segs| segs.iter().any(|&(a, b)| a <= p && p <= b))
    }

    // TRLC-LINKS: REQ-TC-680
    /// Counts live-through R-class registers not referenced in `k..k+n` that still occupy
    /// physical R registers inside the SIMD region (physical `Reg::R(_)` or virtual registers
    /// referenced elsewhere in the same `SimdOn..SimdOff` body).
    fn fixed_live_through(&self, (k, n): (usize, usize), touched: &BTreeSet<Reg>) -> usize {
        let ri = self.region_of[k];
        self.r_segs
            .keys()
            .filter(|&&r| !touched.contains(&r))
            .filter(|&&r| self.is_live_at_entry(k, r) && self.is_live_out((k, n), r))
            .filter(|&&r| {
                matches!(r, Reg::R(_)) || ri.is_some_and(|id| self.region_regs[id].contains(&r))
            })
            .count()
    }
}

// TRLC-LINKS: REQ-TC-680
/// Collects the R-class registers referenced inside each contiguous SIMD body (excluding
/// `MI::SimdOn` itself, whose PEy source operands die on entry).
fn collect_simd_body_regs(mf: &MFunc, simd: &[bool]) -> (Vec<Option<usize>>, Vec<BTreeSet<Reg>>) {
    let mut region_of = vec![None; mf.insts.len()];
    let mut region_regs: Vec<BTreeSet<Reg>> = Vec::new();
    let mut cur: Option<usize> = None;
    for (i, mi) in mf.insts.iter().enumerate() {
        if !simd[i] {
            cur = None;
            continue;
        }
        if matches!(mi, MI::SimdOn(..)) {
            region_regs.push(BTreeSet::new());
            cur = Some(region_regs.len() - 1);
            continue;
        }
        let id = *cur.get_or_insert_with(|| {
            region_regs.push(BTreeSet::new());
            region_regs.len() - 1
        });
        region_of[i] = Some(id);
        add_r_regs(mf, mi, &mut region_regs[id]);
    }
    (region_of, region_regs)
}

// TRLC-LINKS: REQ-TC-680
fn add_r_regs(mf: &MFunc, mi: &MI, out: &mut BTreeSet<Reg>) {
    let (d, u) = mi.defs_uses();
    for r in d.into_iter().chain(u) {
        if mf.class_of(r) == Some(Class::R) {
            out.insert(r);
        }
    }
}

// TRLC-LINKS: REQ-TC-680
fn unique_r_regs(mf: &MFunc, regs: &[Reg]) -> Vec<Reg> {
    let mut out = Vec::new();
    for &r in regs {
        if mf.class_of(r) == Some(Class::R) && !out.contains(&r) {
            out.push(r);
        }
    }
    out
}

/// Exact per-value R-class liveness model for a single straight-line SIMD run.
/// Each register version (live-in or defined by an instruction in the run) gets a unique ID
/// so exact live count and peak pressure can be tracked dynamically under any valid order.
struct RunPressure {
    op_uses: Vec<Vec<usize>>,
    op_defs: Vec<Vec<usize>>,
    rem_uses: Vec<usize>,
    live_out: Vec<bool>,
    init_live: usize,
}

impl RunPressure {
    // TRLC-LINKS: REQ-TC-680
    fn build(mf: &MFunc, ctx: &SimdLiveCtx, (k, n): (usize, usize)) -> RunPressure {
        let mut b = PressureBuilder::new(n);
        for (i, mi) in mf.insts[k..k + n].iter().enumerate() {
            b.record_inst(mf, i, mi);
        }
        b.finish(ctx, (k, n))
    }

    // TRLC-LINKS: REQ-TC-680
    /// Returns `(live_at_def, next_live)` if `op` executes with current live count `live`
    /// and remaining use counts `rem`.
    fn op_effect(&self, op: usize, live: usize, rem: &[usize]) -> (usize, usize) {
        let killed = self.op_uses[op]
            .iter()
            .filter(|&&u| rem[u] == 1 && !self.live_out[u])
            .count();
        let after_kill = live - killed;
        let at_def = after_kill + self.op_defs[op].len();
        let kept = self.op_defs[op]
            .iter()
            .filter(|&&d| self.rem_uses[d] > 0 || self.live_out[d])
            .count();
        (at_def, after_kill + kept)
    }

    // TRLC-LINKS: REQ-TC-680
    /// Exact peak live R-register count achieved by executing operations in `ord`.
    fn simulate_peak(&self, ord: &[usize]) -> usize {
        let mut rem = self.rem_uses.clone();
        let mut live = self.init_live;
        let mut peak = live;
        for &op in ord {
            let (at_def, next_live) = self.op_effect(op, live, &rem);
            peak = peak.max(at_def);
            for &u in &self.op_uses[op] {
                rem[u] -= 1;
            }
            live = next_live;
        }
        peak
    }
}

/// Incremental builder for [`RunPressure`].
struct PressureBuilder {
    op_uses: Vec<Vec<usize>>,
    op_defs: Vec<Vec<usize>>,
    rem_uses: Vec<usize>,
    live_in: Vec<bool>,
    live_out: Vec<bool>,
    cur_val: BTreeMap<Reg, usize>,
}

impl PressureBuilder {
    // TRLC-LINKS: REQ-TC-680
    fn new(n: usize) -> PressureBuilder {
        PressureBuilder {
            op_uses: vec![Vec::new(); n],
            op_defs: vec![Vec::new(); n],
            rem_uses: Vec::new(),
            live_in: Vec::new(),
            live_out: Vec::new(),
            cur_val: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-680
    fn new_val(&mut self, is_live_in: bool) -> usize {
        let id = self.rem_uses.len();
        self.rem_uses.push(0);
        self.live_in.push(is_live_in);
        self.live_out.push(false);
        id
    }

    // TRLC-LINKS: REQ-TC-680
    fn record_inst(&mut self, mf: &MFunc, i: usize, mi: &MI) {
        let (defs, uses) = mi.defs_uses();
        for r in unique_r_regs(mf, &uses) {
            let id = match self.cur_val.get(&r).copied() {
                Some(id) => id,
                None => {
                    let id = self.new_val(true);
                    self.cur_val.insert(r, id);
                    id
                }
            };
            self.op_uses[i].push(id);
            self.rem_uses[id] += 1;
        }
        for r in unique_r_regs(mf, &defs) {
            let id = self.new_val(false);
            self.cur_val.insert(r, id);
            self.op_defs[i].push(id);
        }
    }

    // TRLC-LINKS: REQ-TC-680
    fn finish(mut self, ctx: &SimdLiveCtx, span: (usize, usize)) -> RunPressure {
        for (&r, &id) in &self.cur_val {
            if ctx.is_live_out(span, r) {
                self.live_out[id] = true;
            }
        }
        let touched: BTreeSet<Reg> = self.cur_val.keys().copied().collect();
        let fixed = ctx.fixed_live_through(span, &touched);
        let init_live = fixed + self.live_in.iter().filter(|&&x| x).count();
        RunPressure {
            op_uses: self.op_uses,
            op_defs: self.op_defs,
            rem_uses: self.rem_uses,
            live_out: self.live_out,
            init_live,
        }
    }
}

/// Dynamic pressure-bounded list scheduler state for a straight-line SIMD run.
struct BoundedState<'a> {
    left: Vec<usize>,
    ready: Vec<i32>,
    avail: Vec<usize>,
    rem: Vec<usize>,
    live: usize,
    peak: usize,
    cycle: i32,
    press: &'a RunPressure,
}

impl<'a> BoundedState<'a> {
    // TRLC-LINKS: REQ-TC-680
    fn new(g: &Graph, press: &'a RunPressure) -> BoundedState<'a> {
        let n = g.npred.len();
        let avail = (0..n).filter(|&k| g.npred[k] == 0).collect();
        BoundedState {
            left: g.npred.clone(),
            ready: vec![0; n],
            avail,
            rem: press.rem_uses.clone(),
            live: press.init_live,
            peak: press.init_live,
            cycle: 0,
            press,
        }
    }

    // TRLC-LINKS: REQ-TC-680
    fn pick(&mut self, prio: &[i32], cap: usize, min_press: bool) -> Option<usize> {
        if self.avail.is_empty() {
            return None;
        }
        let pos = if min_press {
            self.pick_min_pressure(prio)
        } else {
            self.pick_bounded(prio, cap)
        };
        let k = self.avail.swap_remove(pos);
        self.cycle = self.cycle.max(self.ready[k]);
        Some(k)
    }

    // TRLC-LINKS: REQ-TC-680
    fn pick_min_pressure(&self, prio: &[i32]) -> usize {
        (0..self.avail.len())
            .min_by_key(|&pos| {
                let k = self.avail[pos];
                let (at_def, next) = self.press.op_effect(k, self.live, &self.rem);
                (at_def, next, self.ready[k].max(self.cycle), -prio[k], k)
            })
            .expect("avail is non-empty")
    }

    // TRLC-LINKS: REQ-TC-680
    fn pick_bounded(&self, prio: &[i32], cap: usize) -> usize {
        let cp = (0..self.avail.len())
            .min_by_key(|&pos| {
                let k = self.avail[pos];
                (self.ready[k].max(self.cycle), -prio[k], k)
            })
            .expect("avail is non-empty");
        let (cp_at_def, _) = self.press.op_effect(self.avail[cp], self.live, &self.rem);
        if cp_at_def <= cap {
            return cp;
        }
        (0..self.avail.len())
            .min_by_key(|&pos| {
                let k = self.avail[pos];
                let (at_def, next) = self.press.op_effect(k, self.live, &self.rem);
                let over = at_def > cap;
                let excess = if over { at_def } else { 0 };
                (
                    over,
                    excess,
                    next > self.live,
                    self.ready[k].max(self.cycle),
                    next,
                    -prio[k],
                    k,
                )
            })
            .expect("avail is non-empty")
    }

    // TRLC-LINKS: REQ-TC-680
    fn place(&mut self, g: &Graph, k: usize) {
        let (at_def, next) = self.press.op_effect(k, self.live, &self.rem);
        self.peak = self.peak.max(at_def);
        for &u in &self.press.op_uses[k] {
            self.rem[u] -= 1;
        }
        self.live = next;
        let s = self.cycle;
        self.cycle = s + 1;
        for &(t, lat) in &g.succ[k] {
            self.ready[t] = self.ready[t].max(s + lat);
            self.left[t] -= 1;
            if self.left[t] == 0 {
                self.avail.push(t);
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-680
fn schedule_simd(
    (g, prio, press): (&Graph, &[i32], &RunPressure),
    cap: usize,
    min_press: bool,
) -> (Vec<usize>, usize) {
    let mut st = BoundedState::new(g, press);
    let mut ord = Vec::with_capacity(g.npred.len());
    while let Some(k) = st.pick(prio, cap, min_press) {
        st.place(g, k);
        ord.push(k);
    }
    (ord, st.peak)
}

// TRLC-LINKS: REQ-TC-680
/// Tries descending soft caps from `hard_cap` down to `hard_cap - 4`, returning either the
/// first schedule whose peak fits within `hard_cap` or the lowest-peak schedule seen.
fn try_soft_caps(ctx: (&Graph, &[i32], &RunPressure), hard_cap: usize) -> (Vec<usize>, usize) {
    let mut best: Option<(Vec<usize>, usize)> = None;
    for soft_cap in (hard_cap.saturating_sub(4)..=hard_cap).rev() {
        let (ord, peak) = schedule_simd(ctx, soft_cap, false);
        if peak <= hard_cap {
            return (ord, peak);
        }
        if best.as_ref().is_none_or(|b| peak < b.1) {
            best = Some((ord, peak));
        }
    }
    best.expect("soft_cap range is non-empty")
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-680
/// Pressure-bounded list schedule for a straight-line run inside a SIMD region: schedules by
/// critical path while R-register pressure stays within the physical R-register budget,
/// throttles to non-increasing-pressure ready ops at the cap, retries tighter soft caps or
/// minimum-pressure order on multi-chain dead-ends, and never raises peak above `hard_cap`
/// (or above original program order if already over budget).
fn order_simd(
    (mf, ctx): (&MFunc, &SimdLiveCtx),
    span: (usize, usize),
    deps: &[(usize, usize, i32)],
) -> Vec<usize> {
    let g = Graph::new(span.1, deps);
    let prio = g.critical_paths();
    let press = RunPressure::build(mf, ctx, span);
    let hard_cap = crate::regalloc::order(Class::R).len();
    let (mut best_ord, mut best_peak) = try_soft_caps((&g, &prio, &press), hard_cap);
    if best_peak <= hard_cap {
        return best_ord;
    }
    let (mp_ord, mp_peak) = schedule_simd((&g, &prio, &press), hard_cap, true);
    if mp_peak < best_peak {
        (best_ord, best_peak) = (mp_ord, mp_peak);
    }
    let orig: Vec<usize> = (0..span.1).collect();
    if press.simulate_peak(&orig) <= best_peak {
        return orig;
    }
    best_ord
}

#[cfg(test)]
mod tests {
    use super::{order, plan_runs, run, simd_flags, RunPressure, SimdLiveCtx};
    use crate::mir::{Addr, Class, Comp, Imm, MFunc, Op2, Reg, MI};

    // TRLC-LINKS: REQ-TC-095, REQ-TC-260
    fn reference(n: usize, deps: &[(usize, usize, i32)]) -> Vec<usize> {
        let mut prio = vec![1i32; n];
        for k in (0..n).rev() {
            let succ = deps.iter().filter(|d| d.0 == k);
            prio[k] = succ.map(|&(_, t, l)| l.max(1) + prio[t]).max().unwrap_or(1);
        }
        let mut start: Vec<Option<i32>> = vec![None; n];
        let ready_at = |k: usize, start: &[Option<i32>]| {
            let mut preds = deps.iter().filter(|d| d.1 == k);
            preds.try_fold(0, |r, &(f, _, l)| start[f].map(|s| r.max(s + l)))
        };
        let (mut out, mut cycle) = (Vec::new(), 0);
        while let Some((k, r)) = (0..n)
            .filter(|&k| start[k].is_none())
            .filter_map(|k| ready_at(k, &start).map(|r| (k, r)))
            .min_by_key(|&(k, r)| (r.max(cycle), -prio[k], k))
        {
            start[k] = Some(r.max(cycle));
            cycle = r.max(cycle) + 1;
            out.push(k);
        }
        out
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-260
    fn random_deps(seed: u64, n: usize, per: usize) -> Vec<(usize, usize, i32)> {
        let mut x = seed | 1;
        let mut next = move || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        let mut v = Vec::new();
        for _ in 0..n * per {
            let (a, b) = (next() as usize % n, next() as usize % n);
            if a != b {
                v.push((a.min(b), a.max(b), (next() % 4) as i32));
            }
        }
        v
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-260
    #[test]
    fn same_order_as_reference() {
        for seed in 1..300u64 {
            let n = 1 + (seed as usize * 7) % 60;
            let deps = random_deps(seed, n, 1 + seed as usize % 4);
            assert_eq!(order(n, &deps), reference(n, &deps), "seed {seed}");
        }
    }

    // TRLC-LINKS: REQ-TC-095
    #[test]
    fn independent_ops_keep_program_order() {
        assert_eq!(order(4, &[]), vec![0, 1, 2, 3]);
        let deps = [(0, 2, 2), (2, 3, 1)];
        assert_eq!(order(4, &deps), vec![0, 1, 2, 3]);
        assert_eq!(order(3, &[(1, 2, 2)]), vec![1, 0, 2]);
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-352, REQ-TC-607
    /// A masked delay-line store does not block a disjoint struct load heading a long chain.
    #[test]
    fn spans_allow_hoisting_across_delay_store() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let v = Reg::V;
            let mut mf = MFunc {
                vclass: vec![Class::R; 16],
                insts: vec![
                    MI::Mov(None, v(0), Reg::R(4)),
                    MI::Modify(v(1), v(0), 66),
                    MI::Li(v(2), Imm::Num(255)),
                    MI::Comp(None, Comp::Op2(Op2::And, v(3), v(9), v(2))),
                    MI::Label(1),
                    // Store into ring [66..321], then load from state word 400 heading a chain.
                    MI::St(v(5), false, Addr::PreM(v(1), v(3))),
                    MI::Ld(v(6), false, Addr::Off(v(0), 400)),
                    MI::Comp(None, Comp::Op2(Op2::FAdd, v(7), v(6), v(8))),
                    MI::Comp(None, Comp::Op2(Op2::FMul, v(10), v(7), v(8))),
                ],
                ..Default::default()
            };
            mf.vclass[0] = Class::I1;
            mf.vclass[1] = Class::I1;
            mf.vclass[3] = Class::M1;
            let plans = plan_runs(&mf);
            let (_, ord) = plans
                .iter()
                .find(|(k, _)| *k == 5)
                .expect("run after label");
            // Load (local index 1) hoists ahead of the disjoint delay-line store (local index 0).
            assert_eq!(ord[0], 1, "order: {ord:?}");
        });
    }

    // TRLC-LINKS: REQ-TC-680
    fn fop(op: Op2, d: Reg, (a, b): (Reg, Reg)) -> MI {
        MI::Comp(None, Comp::Op2(op, d, a, b))
    }

    // TRLC-LINKS: REQ-TC-680
    /// Emits one 25-op Hermite cubic interpolation chain matching `rot_wide.sir`'s
    /// SIMD body structure (4 delay taps + 2 Swaps + 19 FP ops).
    fn emit_hermite_half(mf: &mut MFunc, ptrs: (Reg, Reg), coefs: [Reg; 5]) -> Reg {
        let [c0, c1, c2, c3, frac] = coefs;
        let t0 = mf.vreg(Class::R);
        let t1 = mf.vreg(Class::R);
        let t2 = mf.vreg(Class::R);
        let t3 = mf.vreg(Class::R);
        let mut r = || mf.vreg(Class::R);
        let (d0, m0, d1, m1, s0) = (r(), r(), r(), r(), r());
        let (p1, a0, m2, a1, m3) = (r(), r(), r(), r(), r());
        let (m4, a2, sub, p2, d2) = (r(), r(), r(), r(), r());
        let (m5, a3, p3, out) = (r(), r(), r(), r());
        mf.insts.extend([
            MI::Ld(t0, false, Addr::Off(ptrs.0, 0)),
            MI::Ld(t1, false, Addr::Off(ptrs.1, 0)),
            MI::Swap(t1, t0),
            MI::Ld(t2, false, Addr::Off(ptrs.0, 2)),
            MI::Ld(t3, false, Addr::Off(ptrs.1, 2)),
            MI::Swap(t3, t2),
            fop(Op2::FSub, d0, (t2, t1)),
            fop(Op2::FMul, m0, (c0, d0)),
            fop(Op2::FSub, d1, (t0, t3)),
            fop(Op2::FMul, m1, (c1, d1)),
            fop(Op2::FAdd, s0, (m1, m0)),
            fop(Op2::FMul, p1, (s0, frac)),
            fop(Op2::FAdd, a0, (p1, t3)),
            fop(Op2::FMul, m2, (c2, t1)),
            fop(Op2::FAdd, a1, (a0, m2)),
            fop(Op2::FMul, m3, (c3, t2)),
            fop(Op2::FMul, m4, (c1, t0)),
            fop(Op2::FAdd, a2, (m3, m4)),
            fop(Op2::FSub, sub, (a1, a2)),
            fop(Op2::FMul, p2, (frac, sub)),
            fop(Op2::FSub, d2, (t1, t3)),
            fop(Op2::FMul, m5, (c1, d2)),
            fop(Op2::FAdd, a3, (p2, m5)),
            fop(Op2::FMul, p3, (frac, a3)),
            fop(Op2::FAdd, out, (t2, p3)),
        ]);
        out
    }

    // TRLC-LINKS: REQ-TC-680
    /// Builds a 50-op dual-Hermite function (matching `rot_wide.sir`'s 13-live-reg body whose
    /// unconstrained critical-path schedule hits 18 > 16 R-regs), optionally inside SimdOn..Off.
    fn build_hermite_func(with_simd: bool) -> (MFunc, usize, usize) {
        let mut mf = MFunc::default();
        let (p0, p1, q0, q1) = (
            mf.vreg(Class::I1),
            mf.vreg(Class::I1),
            mf.vreg(Class::I1),
            mf.vreg(Class::I1),
        );
        let coefs = [0; 6].map(|_| mf.vreg(Class::R));
        for (idx, p) in [p0, p1, q0, q1].into_iter().enumerate() {
            mf.insts.push(MI::Li(p, Imm::Num(idx as u32 * 16)));
        }
        for (idx, c) in coefs.into_iter().enumerate() {
            mf.insts.push(MI::Li(c, Imm::Num(0x3f00_0000 + idx as u32)));
        }
        if with_simd {
            let pairs = coefs.into_iter().map(|c| (c, c)).collect();
            mf.insts.push(MI::SimdOn(pairs, 0));
        } else {
            mf.insts.push(MI::Label(1));
        }
        let body_start = mf.insts.len();
        let [c0, c1, c2, c3, f1, f2] = coefs;
        let out1 = emit_hermite_half(&mut mf, (p0, p1), [c0, c1, c2, c3, f1]);
        let out2 = emit_hermite_half(&mut mf, (q0, q1), [c0, c1, c2, c3, f2]);
        let body_len = mf.insts.len() - body_start;
        if with_simd {
            mf.insts.push(MI::SimdOff(0));
            let (y1, y2) = (mf.vreg(Class::R), mf.vreg(Class::R));
            mf.insts.push(MI::FromS(y1, out1));
            mf.insts.push(MI::FromS(y2, out2));
            mf.insts
                .push(MI::Use(vec![out1, y1, out2, y2, c0, c1, c2, c3]));
        } else {
            mf.insts.push(MI::Label(2));
            mf.insts.push(MI::Use(vec![out1, out2, c0, c1, c2, c3]));
        }
        mf.insts.push(MI::Ret);
        (mf, body_start, body_len)
    }

    // TRLC-LINKS: REQ-TC-680
    /// Dual-Hermite SIMD body (orig peak 13, unconstrained critical-path peak 18 > 16) stays
    /// within the 16-R-register budget under pressure-bounded SIMD scheduling and allocates
    /// cleanly, while the identical non-SIMD run keeps its unconstrained schedule unchanged.
    #[test]
    fn simd_hermite_region_stays_within_r_budget_and_allocates_clean() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let (mut simd_mf, k, n) = build_hermite_func(true);
            let simd = simd_flags(&simd_mf);
            let ctx = SimdLiveCtx::build(&simd_mf, &simd);
            let press = RunPressure::build(&simd_mf, &ctx, (k, n));
            let deps = crate::sched::straight_deps(&simd_mf, (&simd_mf.insts[k..k + n], true));
            let orig: Vec<usize> = (0..n).collect();
            let unb = order(n, &deps);
            assert!(press.simulate_peak(&orig) <= 13);
            assert!(
                press.simulate_peak(&unb) > 16,
                "expected unconstrained order to exceed 16 R-regs"
            );

            let plans = plan_runs(&simd_mf);
            let (_, bounded) = plans.iter().find(|(s, _)| *s == k).expect("SIMD run");
            let bpeak = press.simulate_peak(bounded);
            assert!(bpeak <= 16, "bounded peak {bpeak} > 16");
            assert_ne!(bounded, &orig, "should still reorder to hide latency");

            run(&mut simd_mf);
            crate::regalloc::allocate_dp(&mut simd_mf).expect("regalloc should succeed");
            assert!(
                crate::simd::regions_clean(&simd_mf),
                "SIMD region must stay stack-free after pressure-bounded listsched"
            );

            // Non-SIMD twin must stay identical to unconstrained critical-path order.
            let (plain_mf, pk, pn) = build_hermite_func(false);
            let plain_plans = plan_runs(&plain_mf);
            let (_, plain_ord) = plain_plans.iter().find(|(s, _)| *s == pk).expect("run");
            let plain_deps =
                crate::sched::straight_deps(&plain_mf, (&plain_mf.insts[pk..pk + pn], false));
            assert_eq!(plain_ord, &order(pn, &plain_deps));
        });
    }

    // TRLC-LINKS: REQ-TC-095
    /// In a SIMD region a load also reads the next word: a store there comes after it.
    #[test]
    fn a_simd_load_stays_before_a_store_to_its_second_word() {
        let (p, a, b) = (Reg::I(1), Reg::R(1), Reg::R(2));
        let load = MI::Ld(a, false, Addr::Off(p, 0));
        let store = |offset: i32| MI::St(b, false, Addr::Off(p, offset));
        let ordered = |simd: bool, offset: i32| {
            let ops = [load.clone(), store(offset)];
            let deps = crate::sched::straight_deps(&MFunc::default(), (&ops, simd));
            deps.iter().any(|d| (d.0, d.1) == (0, 1))
        };
        assert!(ordered(true, 1));
        assert!(!ordered(true, 2));
        assert!(!ordered(false, 1));
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-680
    /// A low-pressure SIMD run whose unconstrained critical-path schedule stays within 16 R-regs
    /// keeps full critical-path hoisting identically to `order`.
    #[test]
    fn simd_low_pressure_run_keeps_critical_path_order() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let mut mf = MFunc::default();
            let (p, c) = (mf.vreg(Class::I1), mf.vreg(Class::R));
            let (a, b, d, e) = (
                mf.vreg(Class::R),
                mf.vreg(Class::R),
                mf.vreg(Class::R),
                mf.vreg(Class::R),
            );
            mf.insts = vec![
                MI::Li(p, Imm::Num(0)),
                MI::Li(c, Imm::Num(0x3f80_0000)),
                MI::SimdOn(vec![(c, c)], 0),
                MI::Ld(a, false, Addr::Off(p, 0)),
                MI::Ld(b, false, Addr::Off(p, 2)),
                fop(Op2::FMul, d, (b, c)),
                fop(Op2::FAdd, e, (d, a)),
                MI::SimdOff(0),
                MI::Use(vec![e]),
                MI::Ret,
            ];
            let k = 3;
            let n = 4;
            let plans = plan_runs(&mf);
            let (_, got) = plans.iter().find(|(s, _)| *s == k).expect("SIMD run");
            let deps = crate::sched::straight_deps(&mf, (&mf.insts[k..k + n], true));
            assert_eq!(got, &order(n, &deps));
            // `Ld(b)` (local 1) hoists before `Ld(a)` (local 0) because `b` heads the longer chain.
            assert_eq!(got[0], 1, "expected critical-path hoist: {got:?}");
        });
    }

    // TRLC-LINKS: REQ-TC-680
    /// Live-through physical `Reg::R(_)` overhead is counted in `RunPressure`, reducing the
    /// virtual R-register headroom so total R pressure stays within 16.
    #[test]
    fn simd_pressure_counts_physical_r_overhead() {
        let mut mf = MFunc::default();
        let p = mf.vreg(Class::I1);
        let (a, b, c) = (mf.vreg(Class::R), mf.vreg(Class::R), mf.vreg(Class::R));
        mf.insts = vec![
            MI::Li(p, Imm::Num(0)),
            MI::Li(Reg::R(4), Imm::Num(1)),
            MI::Li(Reg::R(8), Imm::Num(2)),
            MI::SimdOn(vec![], 0),
            MI::Ld(a, false, Addr::Off(p, 0)),
            MI::Ld(b, false, Addr::Off(p, 2)),
            fop(Op2::FAdd, c, (a, b)),
            MI::SimdOff(0),
            MI::Use(vec![c, Reg::R(4), Reg::R(8)]),
            MI::Ret,
        ];
        let simd = simd_flags(&mf);
        let ctx = SimdLiveCtx::build(&mf, &simd);
        let press = RunPressure::build(&mf, &ctx, (4, 3));
        // 2 physical R-regs live-through + 2 loaded operands before FAdd = 4.
        assert_eq!(press.init_live, 2);
        assert_eq!(press.simulate_peak(&[0, 1, 2]), 4);
    }
}
