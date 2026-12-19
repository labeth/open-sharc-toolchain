// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Exact live-register and MF role-group evaluator for `KSYN_SWING` (REQ-TC-913): mirrors
//! `crate::color` (pins, `Select`-coalesced units, load splits, `Rows::orient` narrowing,
//! SHARC+ `unread` profiles, and cyclic `[w+1..=e]` intervals) so candidate selection and
//! local register repair minimize the exact overflows that `color::color` checks.

use std::collections::BTreeMap;

use super::wave;
use crate::desc::Opc;
use crate::ims::Ims;
use crate::ir::{Kind, Unit};
use crate::model::ROLES;
use crate::mrt::{Bus, Mrt};
use crate::prep::commutes;
use crate::rows::{Claim, Rows};
use sharc_isa::machine::Hazard;

/// Sentinel write time for pinned values (matches `crate::color::PIN_W`).
const PIN_W: i32 = -1_000_000;

/// Lexicographic pressure score minimized by candidate ranking and local register repair:
/// `(conflicts, file_excess + grp_excess, file_excess, at_file_cap, max_file, max_grp, sum_live)`.
pub(crate) type EvalScore = (usize, usize, usize, usize, usize, usize, i64);

/// Simulated split-load chunk `(load_op, time, bus, uses)` matching `Ims::split_loads`.
pub(super) type SimLoad = (usize, i32, Bus, Vec<(usize, usize)>);

/// Summary tally returned by [`State::tally_pressure`].
struct PressureTally {
    score: EvalScore,
    file_excess: usize,
    grp_excess: usize,
    grp_peaks: [usize; 4],
    hot_file_rows: Vec<usize>,
    tight_file_rows: Vec<usize>,
    hot_grp_rows: Vec<(usize, usize)>,
}

/// One register-allocated unit's live interval and role binding in [`EvalReport`].
pub(crate) struct UnitInfo {
    pub(crate) val: usize,
    pub(crate) w: i32,
    pub(crate) e: i32,
    pub(crate) prod_op: Option<usize>,
    pub(crate) last_reader: Option<usize>,
    pub(crate) bound_group: Option<usize>,
    pub(crate) mask: u16,
    pub(crate) cells: Vec<u64>,
    pub(crate) life: u32,
}

/// Complete exact liveness & MF-group report mirroring `crate::color`.
pub(crate) struct EvalReport {
    pub(crate) ii: i32,
    pub(crate) full_mask: u16,
    pub(crate) score: EvalScore,
    pub(crate) file_excess: usize,
    pub(crate) grp_excess: usize,
    pub(crate) file_cap: usize,
    pub(crate) grp_caps: [usize; 4],
    pub(crate) grp_peaks: [usize; 4],
    pub(crate) hot_file_rows: Vec<usize>,
    pub(crate) tight_file_rows: Vec<usize>,
    pub(crate) hot_grp_rows: Vec<(usize, usize)>,
    pub(crate) units: Vec<UnitInfo>,
}

/// Internal instance entry while building [`EvalReport`].
struct Inst {
    val: usize,
    w: i32,
    e: i32,
    prod_op: Option<usize>,
    last_reader: Option<usize>,
    unit: usize,
}

/// Working state mirroring `crate::color::Color`.
struct State<'s, 'c, 'a> {
    s: &'s Ims<'c, 'a>,
    inst: Vec<Inst>,
    of_val: Vec<Option<usize>>,
    of_use: BTreeMap<(usize, usize), usize>,
    mask: Vec<u16>,
    reg: Vec<Option<u8>>,
    conflicts: usize,
}

// TRLC-LINKS: REQ-TC-913
/// Evaluate exact cyclic file and MF-group pressure of `s` (matching `crate::color`).
pub(crate) fn evaluate(s: &Ims) -> EvalReport {
    crate::phase::time(crate::phase::Phase::Eval, || evaluated(s))
}

// TRLC-LINKS: REQ-TC-913
/// [`evaluate`] uncounted.
fn evaluated(s: &Ims) -> EvalReport {
    let mut st = State {
        s,
        inst: Vec::new(),
        of_val: vec![None; s.rows.cx.d.vals.len()],
        of_use: BTreeMap::new(),
        mask: Vec::new(),
        reg: Vec::new(),
        conflicts: 0,
    };
    st.build_instances();
    st.apply_groups();
    st.apply_unread();
    st.build_report()
}

// TRLC-LINKS: REQ-TC-913
/// Whether `score` has zero MF conflicts and zero register-file or role-group overflow rows.
pub(crate) fn fits_color_bounds(score: EvalScore) -> bool {
    score.0 == 0 && score.1 == 0
}

// TRLC-LINKS: REQ-TC-913
/// Whether `score` also has at least 1 free register of headroom (`max_file < file_cap`),
/// eliminating circular-arc wrap conflicts at exact capacity.
pub(crate) fn has_headroom(score: EvalScore) -> bool {
    score.0 == 0 && score.1 == 0 && score.3 == 0
}

// TRLC-LINKS: REQ-TC-913
/// Whether cyclic bitset `cells` contains modulo row `q`.
pub(crate) fn has_row(cells: &[u64], q: usize) -> bool {
    (cells[q / 64] >> (q % 64)) & 1 != 0
}

impl State<'_, '_, '_> {
    // TRLC-LINKS: REQ-TC-913
    /// Schedule time of op `o` in `self.s`.
    fn at(&self, o: usize) -> i32 {
        self.s.rows.t[o].unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-913
    /// Append one instance and initialize its register mask to `!pinned`.
    fn push(&mut self, val: usize, w: i32, prod_op: Option<usize>) {
        let unit = self.inst.len();
        self.inst.push(Inst {
            val,
            w,
            e: w + 1,
            prod_op,
            last_reader: None,
            unit,
        });
        self.mask.push(!self.s.rows.cx.pinned);
        self.reg.push(None);
    }

    // TRLC-LINKS: REQ-TC-913
    /// Populate pinned, computed, and load instances (using `s.loads` or simulating `p.gap`),
    /// then compute end times and coalesce `Select` units.
    fn build_instances(&mut self) {
        self.push_pins_and_defs();
        if self.s.loads.is_empty() {
            self.push_simulated_loads();
        } else {
            self.push_actual_loads();
        }
        self.compute_ends();
    }

    // TRLC-LINKS: REQ-TC-913
    /// Push pinned value instances and all non-load producer instances.
    fn push_pins_and_defs(&mut self) {
        let cx = self.s.rows.cx;
        for p in &cx.d.pins {
            self.of_val[p.val] = Some(self.inst.len());
            self.push(p.val, PIN_W, None);
            let k = self.inst.len() - 1;
            self.reg[k] = Some(p.reg);
            self.mask[k] = 1u16 << p.reg;
        }
        for o in (0..cx.g.ops.len()).filter(|&o| !self.s.rows.is_load(o)) {
            let t = self.at(o);
            for &v in &cx.g.ops[o].dsts {
                self.of_val[v] = Some(self.inst.len());
                self.push(v, t, Some(o));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-913
    /// Push load instances from populated `self.s.loads` (post-`split_loads`).
    fn push_actual_loads(&mut self) {
        let cx = self.s.rows.cx;
        for l in &self.s.loads {
            let k = self.inst.len();
            self.push(cx.g.ops[l.op].dsts[0], l.t, Some(l.op));
            self.of_use.extend(l.uses.iter().map(|&u| (u, k)));
        }
    }

    // TRLC-LINKS: REQ-TC-913
    /// Simulate `Ims::split_loads` bit-for-bit (including `!e.data` order edges and MRT bus
    /// capacity on a cloned `Mrt`) so pre-`split_loads` scoring matches `color()` exactly.
    fn push_simulated_loads(&mut self) {
        let chunks = simulate_loads(self.s);
        let cx = self.s.rows.cx;
        for (l, t, _, uses) in chunks {
            let k = self.inst.len();
            self.push(cx.g.ops[l].dsts[0], t, Some(l));
            self.of_use.extend(uses.into_iter().map(|u| (u, k)));
        }
    }

    // TRLC-LINKS: REQ-TC-913
    /// Instance read by operand `pos` of op `u`.
    fn src(&self, u: usize, pos: usize) -> usize {
        let v = self.s.rows.cx.g.ops[u].srcs[pos];
        self.of_use
            .get(&(u, pos))
            .copied()
            .or(self.of_val[v])
            .unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-913
    /// Compute last-read times (and latest reader op) and coalesce `Select` units.
    fn compute_ends(&mut self) {
        let cx = self.s.rows.cx;
        for u in (0..cx.g.ops.len()).filter(|&u| !self.s.rows.is_load(u)) {
            self.update_op_reads(u);
            if cx.unit(u) == Unit::Sel {
                let d = self.of_val[cx.g.ops[u].dsts[0]].unwrap_or(0);
                let e = self.src(u, 3);
                self.inst[d].unit = self.inst[e].unit;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-913
    /// Update end time and latest reader for every operand read by op `u`.
    fn update_op_reads(&mut self, u: usize) {
        let n = self.s.rows.cx.g.ops[u].srcs.len();
        for pos in 0..n {
            let k = self.src(u, pos);
            let rt = self.s.read_time((u, pos));
            if rt >= self.inst[k].e {
                self.inst[k].e = rt;
                self.inst[k].last_reader = Some(u);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-913
    /// Narrow operand masks for every packed `(mul, alu)` pair using `Rows::orient` hints.
    fn apply_groups(&mut self) {
        let r = &self.s.rows;
        let pairs: Vec<(usize, usize)> = (0..r.ii)
            .filter_map(|t| Some((r.mrt.at(t).mul?, r.mrt.at(t).alu?)))
            .collect();
        for (m, a) in pairs {
            for o in [m, a] {
                let first = self.s.rows.orient(o).unwrap_or(false);
                let swaps = commutes(&self.s.rows.cx.g.ops[o].kind);
                let ok = self.narrow_op(o, first) || (swaps && self.narrow_op(o, !first));
                self.conflicts += usize::from(!ok);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-913
    /// Narrow operands of packed op `o` under orientation `swap`; returns `false` on empty mask.
    fn narrow_op(&mut self, o: usize, swap: bool) -> bool {
        let cx = self.s.rows.cx;
        let Some(roles) = cx.roles[o].as_ref() else {
            return false;
        };
        let n = roles.len();
        let mut want = [(0usize, 0u16); 2];
        for (k, role) in roles.iter().enumerate() {
            let pos = if swap && n == 2 { 1 - k } else { k };
            let u = self.inst[self.src(o, pos)].unit;
            let g = cx.m.group(*role);
            if !unit_accepts((&self.reg, &self.mask), (u, g)) {
                return false;
            }
            want[k] = (u, g);
        }
        want[..n].iter().for_each(|&(u, g)| self.mask[u] &= g);
        true
    }

    // TRLC-LINKS: REQ-TC-913
    /// Apply SHARC+ `TwoCycleResult` unnamed-read exclusions (mirrors `crate::color::unread`).
    fn apply_unread(&mut self) {
        let cx = self.s.rows.cx;
        let (ii, far) = (self.s.rows.ii, cx.m.clear_dist(Hazard::TwoCycleResult));
        if far <= 1 {
            return;
        }
        let (reads, slow) = self.profiles();
        for o in slow {
            let w = self.at(o);
            let keep = reads
                .iter()
                .filter(|r| (1..far).contains(&(r.0 - w).rem_euclid(ii)))
                .fold(0u16, |m, r| m | r.1);
            self.keep_out(o, keep);
        }
    }

    // TRLC-LINKS: REQ-TC-913
    /// Collect unnamed-read profiles and two-cycle writers (mirrors `crate::color::profiles`).
    fn profiles(&self) -> (Vec<(i32, u16)>, Vec<usize>) {
        let cx = self.s.rows.cx;
        let r = &self.s.rows;
        let mut known: BTreeMap<(Opc, bool), (u16, bool)> = BTreeMap::new();
        let (mut reads, mut slow) = (Vec::new(), Vec::new());
        for o in (0..cx.g.ops.len()).filter(|&o| !r.is_load(o)) {
            let (unnamed, two) = op_profile(r, (o, self.at(o)), &mut known);
            if unnamed != 0 {
                reads.push((self.at(o), unnamed));
            }
            if two {
                slow.push(o);
            }
        }
        (reads, slow)
    }

    // TRLC-LINKS: REQ-TC-913
    /// Exclude `keep` registers from results of op `o` when another register remains.
    fn keep_out(&mut self, o: usize, keep: u16) {
        let cx = self.s.rows.cx;
        for k in cx.g.ops[o].dsts.iter().filter_map(|&v| self.of_val[v]) {
            let u = self.inst[k].unit;
            if self.mask[u] & !keep != 0 {
                self.mask[u] &= !keep;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-913
    /// Build cyclic bitsets, tally file and 4 MF-group row pressures, and return [`EvalReport`].
    fn build_report(&self) -> EvalReport {
        let cx = self.s.rows.cx;
        let (cells, sum_live) = self.build_cells();
        let units = self.build_unit_infos(&cells);
        let file_cap = (16 - cx.pinned.count_ones()) as usize;
        let grp_caps = ROLES.map(|r| (cx.m.group(r) & !cx.pinned).count_ones() as usize);
        let t = self.tally_pressure(&units, (file_cap, grp_caps), sum_live);
        EvalReport {
            ii: self.s.rows.ii,
            full_mask: !cx.pinned,
            score: t.score,
            file_excess: t.file_excess,
            grp_excess: t.grp_excess,
            file_cap,
            grp_caps,
            grp_peaks: t.grp_peaks,
            hot_file_rows: t.hot_file_rows,
            tight_file_rows: t.tight_file_rows,
            hot_grp_rows: t.hot_grp_rows,
            units,
        }
    }

    // TRLC-LINKS: REQ-TC-913
    /// Cyclic bitset per unit over `(w + 1)..=min(e, w + ii)` and total register-cycles.
    fn build_cells(&self) -> (Vec<Vec<u64>>, i64) {
        let ii = self.s.rows.ii;
        let words = (ii as usize).div_ceil(64);
        let mut cells = vec![vec![0u64; words]; self.inst.len()];
        let mut sum = 0i64;
        for x in self.inst.iter().filter(|x| x.w > PIN_W) {
            sum += i64::from((x.e - x.w).max(0));
            for t in x.w + 1..=x.e.min(x.w + ii) {
                let q = t.rem_euclid(ii) as usize;
                cells[x.unit][q / 64] |= 1u64 << (q % 64);
            }
        }
        (cells, sum)
    }

    // TRLC-LINKS: REQ-TC-913
    /// Summarize every active non-pinned unit with its cyclic bitset and bound MF role group.
    fn build_unit_infos(&self, cells: &[Vec<u64>]) -> Vec<UnitInfo> {
        let cx = self.s.rows.cx;
        let gmasks = ROLES.map(|r| cx.m.group(r));
        (0..self.inst.len())
            .filter(|&u| self.inst[u].unit == u && self.reg[u].is_none())
            .map(|u| {
                let x = &self.inst[u];
                let bound_group = gmasks.iter().position(|&g| self.mask[u] & !g == 0);
                let life = cells[u].iter().map(|w| w.count_ones()).sum();
                UnitInfo {
                    val: x.val,
                    w: x.w,
                    e: x.e,
                    prod_op: x.prod_op,
                    last_reader: x.last_reader,
                    bound_group,
                    mask: self.mask[u],
                    cells: cells[u].clone(),
                    life,
                }
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-913
    /// Tally exact file and MF-group overflows across `0..ii` and collect hottest/tight rows.
    fn tally_pressure(
        &self,
        units: &[UnitInfo],
        (fcap, gcap): (usize, [usize; 4]),
        sum_live: i64,
    ) -> PressureTally {
        let ii = self.s.rows.ii as usize;
        let mut file = vec![0usize; ii];
        let mut grp: [Vec<usize>; 4] = std::array::from_fn(|_| vec![0usize; ii]);
        for u in units {
            add_unit_counts(u, ii, (&mut file, &mut grp));
        }
        let (file_excess, max_f, hot_file_rows, tight_file_rows) = summarize_rows(&file, fcap);
        let (grp_excess, grp_peaks, hot_grp_rows) = summarize_groups(&grp, &gcap);
        let max_g = grp_peaks.into_iter().max().unwrap_or(0);
        let at_cap = tight_file_rows.len() + hot_file_rows.len();
        let score = (
            self.conflicts,
            file_excess + grp_excess,
            file_excess,
            at_cap,
            max_f,
            max_g,
            sum_live,
        );
        PressureTally {
            score,
            file_excess,
            grp_excess,
            grp_peaks,
            hot_file_rows,
            tight_file_rows,
            hot_grp_rows,
        }
    }
}

/// Mutable accumulator while simulating `Ims::split_load` for one load op.
struct SimLoadAcc<'a> {
    mrt: &'a mut Mrt,
    out: &'a mut Vec<SimLoad>,
    cur_t: i32,
    cur_bus: Bus,
    cur_uses: Vec<(usize, usize)>,
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Exact read-only simulation of `Ims::split_loads` on a cloned `Mrt`: returns
/// `(load_op, t, bus, uses)` matching `Ims::split_loads` bit-for-bit.
pub(super) fn simulate_loads(s: &Ims) -> Vec<SimLoad> {
    let r = &s.rows;
    let mut mrt = r.mrt.clone();
    let mut out = Vec::new();
    for l in (0..r.cx.g.ops.len()).filter(|&l| r.is_load(l)) {
        sim_one_load(s, l, (&mut mrt, &mut out));
    }
    out
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Simulate `Ims::split_load` for one load node `l`, updating `mrt` with any split claims.
fn sim_one_load(s: &Ims, l: usize, (mrt, out): (&mut Mrt, &mut Vec<SimLoad>)) {
    let r = &s.rows;
    let Some(t0) = r.t[l] else {
        return;
    };
    let mut reads: Vec<(i32, usize, usize)> = r.cx.g.uses[r.cx.g.ops[l].dsts[0]]
        .iter()
        .map(|&(u, pos)| (s.read_time((u, pos)), u, pos))
        .collect();
    reads.sort_unstable();
    let ord_hi = order_hi(r, l);
    let mut acc = SimLoadAcc {
        mrt,
        out,
        cur_t: t0,
        cur_bus: r.bus_at(l, t0).unwrap_or(Bus::Dm),
        cur_uses: Vec::new(),
    };
    for read in reads {
        sim_read_step(s, (l, ord_hi, read), &mut acc);
    }
    if !acc.cur_uses.is_empty() {
        acc.out.push((l, acc.cur_t, acc.cur_bus, acc.cur_uses));
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Process one sorted read `(rt, u, pos)` of load `l`, splitting onto a new bus slot if needed.
fn sim_read_step(
    s: &Ims,
    (l, ord_hi, (rt, u, pos)): (usize, i32, (i32, usize, usize)),
    acc: &mut SimLoadAcc,
) {
    let end = acc.cur_uses.last().map_or(acc.cur_t, |&x| s.read_time(x));
    let keep_clean = acc.cur_uses.is_empty();
    if let Some((nt, nb)) = try_sim_split((&s.rows, acc.mrt), (l, end, rt, ord_hi), keep_clean) {
        if !keep_clean {
            acc.out
                .push((l, acc.cur_t, acc.cur_bus, std::mem::take(&mut acc.cur_uses)));
        }
        (acc.cur_t, acc.cur_bus) = (nt, nb);
    }
    acc.cur_uses.push((u, pos));
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Attempt a virtual split of load `l` for read `rt` after `end`, updating `mrt` on success.
fn try_sim_split(
    (r, mrt): (&Rows, &mut Mrt),
    (l, end, rt, ord_hi): (usize, i32, i32, i32),
    keep_clean: bool,
) -> Option<(i32, Bus)> {
    if is_laid_load(r, l) || rt - end <= r.p.gap {
        return None;
    }
    let hi = (rt - r.cx.m.load_lat()).min(ord_hi);
    let (nt, nb) = wave::again_slot_on((mrt, r), (l, keep_clean), (end + 1, hi))?;
    mark_sim_access((mrt, r), l, (nt, nb));
    Some((nt, nb))
}

// TRLC-LINKS: REQ-TC-913
/// Upper time bound imposed on splits of load `l` by non-data order edges (`Ims::again`).
fn order_hi(r: &Rows, l: usize) -> i32 {
    let (g, ii) = (&r.cx.g, r.ii);
    let at = |o: usize| r.t[r.node_of(o).0].map(|t| t + r.node_of(o).1);
    r.cx.outs[l]
        .iter()
        .map(|&e| g.edges[e])
        .filter(|e| !e.data)
        .filter_map(|e| Some(at(e.to)? + e.dist as i32 * ii - e.lat))
        .fold(i32::MAX, i32::min)
}

// TRLC-LINKS: REQ-TC-913
/// Apply virtual split-load access claims `(t, bus)` onto cloned `mrt`.
fn mark_sim_access((mrt, r): (&mut Mrt, &Rows), l: usize, (t, bus): (i32, Bus)) {
    for (u, c) in r.access(l, t, bus) {
        match c {
            Claim::Bus(b) => mrt.put_bus(u, b, l),
            Claim::Solo => mrt.at_mut(u).solo_mem = true,
            Claim::NoComp => mrt.at_mut(u).no_comp = true,
            _ => {}
        }
    }
}

// TRLC-LINKS: REQ-TC-913
/// Whether unit `u` accepts role mask `g` under pinned register or current register mask.
fn unit_accepts((reg, mask): (&[Option<u8>], &[u16]), (u, g): (usize, u16)) -> bool {
    match reg[u] {
        Some(r) => (g >> r) & 1 != 0,
        None => mask[u] & g != 0,
    }
}

// TRLC-LINKS: REQ-TC-913
/// Whether load `l` is on a laid-out region under chain-step counting (mirrors `Ims::laid_load`).
fn is_laid_load(r: &Rows, l: usize) -> bool {
    r.p.chains && crate::rows::region_of(r.cx, l).is_some_and(|g| crate::laid::laid(r.cx, g))
}

// TRLC-LINKS: REQ-TC-913
/// Cached SHARC+ unnamed-read and two-cycle-writer profile of compute op `o` at time `t`.
fn op_profile(
    r: &Rows,
    (o, t): (usize, i32),
    known: &mut BTreeMap<(Opc, bool), (u16, bool)>,
) -> (u16, bool) {
    let cx = r.cx;
    let Kind::Compute(opc) = cx.g.ops[o].kind else {
        return (0, false);
    };
    let sl = r.mrt.at(t);
    let packed = sl.alu == Some(o) && sl.mul.is_some();
    *known.entry((opc, packed)).or_insert_with(|| {
        crate::timing_plus::compute_profile(opc, packed, cx.m.cpu).unwrap_or_default()
    })
}

// TRLC-LINKS: REQ-TC-913
/// Add unit `u`'s cyclic row occupancy into `file` and (when bound) its role group `grp`.
fn add_unit_counts(u: &UnitInfo, ii: usize, (file, grp): (&mut [usize], &mut [Vec<usize>; 4])) {
    for q in (0..ii).filter(|&q| has_row(&u.cells, q)) {
        file[q] += 1;
        if let Some(g) = u.bound_group {
            grp[g][q] += 1;
        }
    }
}

// TRLC-LINKS: REQ-TC-913
/// Total excess, peak count, over-capacity rows, and exact-capacity (`== cap`) rows.
fn summarize_rows(cnt: &[usize], cap: usize) -> (usize, usize, Vec<usize>, Vec<usize>) {
    let excess: usize = cnt.iter().map(|&c| c.saturating_sub(cap)).sum();
    let max_c = cnt.iter().copied().max().unwrap_or(0);
    let mut hot: Vec<usize> = (0..cnt.len()).filter(|&q| cnt[q] > cap).collect();
    hot.sort_by_key(|&q| (std::cmp::Reverse(cnt[q]), q));
    let tight: Vec<usize> = (0..cnt.len()).filter(|&q| cnt[q] == cap).collect();
    (excess, max_c, hot, tight)
}

// TRLC-LINKS: REQ-TC-913
/// Total excess, per-group peaks, and over-capacity `(group, row)` pairs across the 4 MF groups.
fn summarize_groups(
    grp: &[Vec<usize>; 4],
    caps: &[usize; 4],
) -> (usize, [usize; 4], Vec<(usize, usize)>) {
    let (mut excess, mut peaks, mut hot) = (0usize, [0usize; 4], Vec::new());
    for g in 0..4 {
        peaks[g] = tally_group(g, (&grp[g], caps[g]), (&mut excess, &mut hot));
    }
    hot.sort_by_key(|&(g, q)| (std::cmp::Reverse(grp[g][q] - caps[g]), g, q));
    (excess, peaks, hot)
}

// TRLC-LINKS: REQ-TC-913
/// Tally excess and over-capacity rows for one MF role group `g`, returning its peak occupancy.
fn tally_group(
    g: usize,
    (cnt, cap): (&[usize], usize),
    (excess, hot): (&mut usize, &mut Vec<(usize, usize)>),
) -> usize {
    let mut peak = 0usize;
    for (q, &c) in cnt.iter().enumerate() {
        peak = peak.max(c);
        if c > cap {
            *excess += c - cap;
            hot.push((g, q));
        }
    }
    peak
}

// TRLC-LINKS: REQ-TC-913
/// Compact one-line summary of file and per-group peaks and over-cap row counts for `KSYN_CLIMBLOG`.
pub(crate) fn summary_line(rep: &EvalReport) -> String {
    format!(
        "file={}/{} (over={} ex={}) grp={:?}/{:?} (over={} ex={}) conf={}",
        rep.score.4,
        rep.file_cap,
        rep.hot_file_rows.len(),
        rep.file_excess,
        rep.grp_peaks,
        rep.grp_caps,
        rep.hot_grp_rows.len(),
        rep.grp_excess,
        rep.score.0,
    )
}
