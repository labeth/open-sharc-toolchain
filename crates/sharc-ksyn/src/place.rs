// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Placing one op at one time: unit and bus slots, multifunction register groups, operand
//! registers (planning the loads they need), result registers, hazards; then committing.

use crate::desc::{Opc, RegionKind};
use crate::ir::{data_lat, fixed_operand, gather_lead, Kind, Unit};
use crate::model::Role;
use crate::mrt::Bus;
use crate::prep::commutes;
use crate::regs::{Hold, Read};
use crate::sched::{Attempt, Part, PartKind, VInst};
use sharc_isa::machine::Hazard;

/// Where an operand comes from.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Src {
    /// A value instance already in a register.
    Vi(usize),
    /// A load to place (op, time, bus, register).
    Load(LoadPlan),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct LoadPlan {
    pub op: usize,
    pub t: i32,
    pub bus: Bus,
    pub reg: u8,
    pub share: bool,
}

// TRLC-LINKS: REQ-TC-781
/// The live instance of an operand (`usize::MAX` for a load still to place).
fn src_vi(s: &Src) -> usize {
    match s {
        Src::Vi(v) => *v,
        Src::Load(_) => usize::MAX,
    }
}

// TRLC-LINKS: REQ-TC-781
/// The register an operand will be read from.
fn src_reg(a: &Attempt, s: &Src) -> u8 {
    match s {
        Src::Vi(v) => a.vis[*v].reg,
        Src::Load(l) => l.reg,
    }
}

impl Attempt<'_, '_> {
    // TRLC-LINKS: REQ-TC-781
    /// Try to place op `o` at `c`.
    pub(crate) fn try_op(&mut self, o: usize, c: i32) -> bool {
        if !self.slot_open(c) || c > self.latest(o) {
            return false;
        }
        match self.cx.unit(o) {
            Unit::Mul | Unit::Alu | Unit::Move => self.try_compute(o, c),
            Unit::Mem => self.try_store(o, c),
            Unit::Call => self.try_guard(o, c),
            u => self.try_alone(o, c, u),
        }
    }

    // TRLC-LINKS: REQ-TC-788, REQ-TC-819, REQ-TC-842
    /// Ops that take whole instructions of their own: selects' copies, gathers, broadcasts
    /// through the scratch register.
    fn try_alone(&mut self, o: usize, c: i32, u: Unit) -> bool {
        match u {
            Unit::Sel => self.try_sel(o, c),
            Unit::Gather => self.try_gather(o, c),
            Unit::Via => self.try_via(o, c),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-788
    /// Whether the instruction at `c` may take another op (no call or conditional copy).
    fn slot_open(&self, c: i32) -> bool {
        let s = self.mrt.at(c);
        s.call.is_none() && s.cond.is_none()
    }

    // TRLC-LINKS: REQ-TC-781
    /// Why op `o` cannot go at `c` (diagnostics).
    pub(crate) fn why(&self, o: usize, c: i32) -> String {
        let srcs: Vec<String> = self.cx.g.ops[o]
            .srcs
            .iter()
            .map(|&v| match self.live[v] {
                Some(vi) => format!(
                    "{}:r{}@{}{}",
                    self.cx.d.vals[v],
                    self.vis[vi].reg,
                    self.vis[vi].w,
                    if self.ready_vi(o, c, vi) { "" } else { "!" }
                ),
                None => match self.cx.g.prod[v] {
                    Some(l) if self.is_load(l) => {
                        let lo = self.earliest(l, false).unwrap_or(-1).max(c - self.k.reach);
                        let hi = (c - self.cx.m.load_lat()).min(self.latest(l));
                        let free: Vec<i32> = (lo.max(0)..=hi)
                            .filter(|&t| {
                                self.load_buses(l).iter().any(|b| self.mrt.bus_free(t, *b))
                            })
                            .collect();
                        let regs = free
                            .iter()
                            .filter(|&&t| self.pick_load_reg((t, c), None, (false, &[])).is_some())
                            .count();
                        format!(
                            "{}:L{:?}[{lo},{hi}]free{free:?}regs{regs}",
                            self.cx.d.vals[v],
                            self.load_buses(l)
                        )
                    }
                    _ => format!("{}:-", self.cx.d.vals[v]),
                },
            })
            .collect();
        format!(
            "op {o} at {c}: earliest {:?} latest {} slot {} plan {} srcs {srcs:?}",
            self.earliest(o, true),
            self.latest(o),
            self.cx.unit(o) == Unit::Mem || self.compute_slot_ok(o, c),
            self.plan_srcs(o, c, false).is_some()
        )
    }

    // TRLC-LINKS: REQ-TC-781
    fn try_compute(&mut self, o: usize, c: i32) -> bool {
        let ready = self.earliest(o, true).is_some_and(|t| t <= c);
        if !ready || !self.compute_slot_ok(o, c) {
            return false;
        }
        let swaps: &[bool] = if commutes(&self.cx.g.ops[o].kind) {
            &[false, true]
        } else {
            &[false]
        };
        let Some(plan) = swaps.iter().find_map(|&sw| self.fit_compute(o, c, sw)) else {
            return false;
        };
        self.commit(o, c, plan);
        true
    }

    // TRLC-LINKS: REQ-TC-781
    /// Operands (exchanged if `swap`) and result registers of compute op `o` at `c` that
    /// meet the register groups and hazard rules.
    fn fit_compute(&self, o: usize, c: i32, swap: bool) -> Option<(Vec<Src>, Vec<u8>)> {
        let srcs = self.plan_srcs(o, c, swap)?;
        let fits = self.groups_ok(o, c, &srcs) && self.hazards_ok(o, c, &srcs);
        let dsts = fits.then(|| self.pick_dsts(o, c, &srcs)).flatten()?;
        Some((srcs, dsts))
    }

    // TRLC-LINKS: REQ-TC-781
    /// The unit is free at `c` (a register move excludes memory accesses; the instruction
    /// before a guard call computes nothing; no ALU op between the guard's flag and call).
    pub(crate) fn compute_slot_ok(&self, o: usize, c: i32) -> bool {
        let s = self.mrt.at(c);
        match self.cx.unit(o) {
            Unit::Mul => s.mul.is_none() && !s.no_comp,
            Unit::Alu => s.alu_open(),
            _ => s.mv.is_none() && s.mem_free(),
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// The other unit's part at `c` when `o` would share the compute field with it.
    fn partner(&self, o: usize, c: i32) -> Option<usize> {
        let s = self.mrt.at(c);
        match self.cx.unit(o) {
            Unit::Mul => s.alu,
            Unit::Alu => s.mul,
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Multifunction register groups when `o` shares the compute field with another op.
    pub(crate) fn groups_ok(&self, o: usize, c: i32, srcs: &[Src]) -> bool {
        let Some(q) = self.partner(o, c) else {
            return true;
        };
        let q = &self.parts[q];
        let regs: Vec<u8> = srcs.iter().map(|s| src_reg(self, s)).collect();
        self.in_groups(o, &regs) && self.in_groups(q.op, &q.srcs)
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether operand registers `regs` (emitted order) fit op `o`'s multifunction roles.
    pub(crate) fn in_groups(&self, o: usize, regs: &[u8]) -> bool {
        let Some(roles) = &self.cx.roles[o] else {
            return false;
        };
        roles
            .iter()
            .zip(regs)
            .all(|(r, g)| self.cx.m.group(*r) >> g & 1 != 0)
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-783
    /// Stall-free placement: a fixed-point operand right after a float multiply (2146x), and
    /// both multiplier operands from one earlier instruction.
    pub(crate) fn hazards_ok(&self, o: usize, c: i32, srcs: &[Src]) -> bool {
        let k = &self.cx.g.ops[o].kind;
        let fmul = |x: &Kind| *x == Kind::Compute(Opc::FMul);
        if fixed_operand(k) && self.near(c, -1, &fmul) {
            return false;
        }
        if fmul(k) && self.near(c, 1, &|x: &Kind| fixed_operand(x)) {
            return false;
        }
        !fmul(k) || self.mul_operands_ok(c, srcs)
    }

    // TRLC-LINKS: REQ-TC-783
    /// Whether a compute matching `f` sits within the fixed-after-float-multiply stall
    /// distance of `t`, before it (`dir` -1) or after it (1).
    fn near(&self, t: i32, dir: i32, f: &dyn Fn(&Kind) -> bool) -> bool {
        let fd = self.cx.m.clear_dist(Hazard::FmulToFixed);
        (1..fd).any(|d| {
            let s = self.mrt.at(t + dir * d);
            [s.mul, s.alu]
                .into_iter()
                .flatten()
                .any(|p| f(&self.cx.g.ops[self.parts[p].op].kind))
        })
    }

    // TRLC-LINKS: REQ-TC-783
    /// Both multiplier operands written by one instruction stall until the model's clear
    /// distance.
    fn mul_operands_ok(&self, c: i32, srcs: &[Src]) -> bool {
        let w: Vec<Option<i32>> = srcs
            .iter()
            .map(|s| match s {
                Src::Vi(v) if self.vis[*v].computed => Some(self.vis[*v].w),
                _ => None,
            })
            .collect();
        match (w.first().copied().flatten(), w.get(1).copied().flatten()) {
            (Some(a), Some(b)) if a == b => c - a >= self.cx.m.clear_dist(Hazard::MulOperandsFresh),
            _ => true,
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// The operands of `o` at `c` in emitted order (`swap`: exchanged), planning loads.
    pub(crate) fn plan_srcs(&self, o: usize, c: i32, swap: bool) -> Option<Vec<Src>> {
        let mut vals = self.cx.g.ops[o].srcs.clone();
        if swap {
            vals.reverse();
        }
        let roles = self.cx.roles[o].clone();
        let mut out: Vec<Src> = Vec::new();
        for (pos, &v) in vals.iter().enumerate() {
            if let Some(k) = vals[..pos].iter().position(|&x| x == v) {
                out.push(out[k]);
                continue;
            }
            let want = roles.as_ref().and_then(|r| r.get(pos)).copied();
            out.push(self.plan_src((o, c), (v, want), &out)?);
        }
        Some(out)
    }

    // TRLC-LINKS: REQ-TC-781
    /// One operand: a live instance ready at `c`, or a load to plan.
    pub(crate) fn plan_src(
        &self,
        (o, c): (usize, i32),
        (v, want): (usize, Option<Role>),
        so_far: &[Src],
    ) -> Option<Src> {
        let p = self.cx.g.prod[v].filter(|&p| self.is_load(p));
        if let Some(vi) = self.live[v] {
            if self.ready_vi(o, c, vi) {
                return Some(Src::Vi(vi));
            }
            if !self.reload_now(p?, c, vi) {
                return None;
            }
        }
        let p = p?;
        let avoid: Vec<(i32, Bus, u8)> = so_far
            .iter()
            .filter_map(|s| match s {
                Src::Load(l) => Some((l.t, l.bus, l.reg)),
                Src::Vi(_) => None,
            })
            .collect();
        self.plan_load(p, c, (want, &avoid)).map(Src::Load)
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether load `l` may load its value again for a use at `c` beside the live instance
    /// `vi`: reloads allowed, `vi` expired, and PM room when `l` needs the PM bus.
    fn reload_now(&self, l: usize, c: i32, vi: usize) -> bool {
        self.may_reload(l) && self.expired(c, vi)
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// Whether load `l` may run again: reloads allowed, PM room when `l` needs the PM bus,
    /// and a bus slot to spare.
    fn may_reload(&self, l: usize) -> bool {
        let scarce = self.pm_only(l) && !self.pm_room();
        !scarce && !self.k.single && self.spare_access(l)
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether instance `vi` can no longer be read at `c` (its hold may not grow that far):
    /// a loaded value is then loaded again (rematerialised).
    fn expired(&self, c: i32, vi: usize) -> bool {
        let v = &self.vis[vi];
        self.regs
            .hold(v.reg, vi)
            .is_none_or(|h| c > if h.open { h.cap } else { h.e })
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether instance `vi` can be read by `o` at `c` (latency, and its hold may grow to c).
    pub(crate) fn ready_vi(&self, o: usize, c: i32, vi: usize) -> bool {
        let v = &self.vis[vi];
        if v.left == usize::MAX {
            return true;
        }
        let lat = match self.cx.g.prod[v.val] {
            Some(p) if v.computed => {
                data_lat(&self.cx.m, &self.cx.g.ops[p].kind, &self.cx.g.ops[o].kind)
            }
            // a gather reads its index `lead` instructions before its own time
            _ => self.cx.m.load_lat() + gather_lead(&self.cx.m, &self.cx.g.ops[o].kind),
        };
        let cap = self
            .regs
            .hold(v.reg, vi)
            .map_or(c, |h| if h.open { h.cap } else { h.e });
        c >= v.w + lat && c <= cap
    }

    // TRLC-LINKS: REQ-TC-781
    /// Plan load op `l` for a use at `c`: the latest time within reach with a free bus slot
    /// and a register free from then to `c` (in the wanted role group when possible).
    fn plan_load(
        &self,
        l: usize,
        c: i32,
        (want, avoid): (Option<Role>, &[(i32, Bus, u8)]),
    ) -> Option<LoadPlan> {
        let lo = self.earliest(l, false)?.max(c - self.k.reach);
        let hi = (c - self.cx.m.load_lat()).min(self.latest(l));
        let v = self.cx.g.ops[l].dsts[0];
        let share = self.shared_load(l, v);
        let used: Vec<u8> = avoid.iter().map(|a| a.2).collect();
        let buses = self.load_buses(l);
        let lone = |t: i32| self.mrt.at(t).mem_free() && !avoid.iter().any(|a| a.0 == t);
        let passes: &[bool] = if self.k.lone {
            &[true, false]
        } else {
            &[false]
        };
        let alone = self.must_be_alone(l);
        passes
            .iter()
            .flat_map(|&only| {
                (lo..=hi)
                    .rev()
                    .filter(move |&t| !(only || alone) || lone(t))
            })
            .flat_map(|t| buses.iter().map(move |&bus| (t, bus)))
            .filter(|&(t, bus)| self.bus_open(t, bus, avoid))
            .find_map(|(t, bus)| {
                let reg = self.pick_load_reg((t, c), want, (share, &used))?;
                Some(LoadPlan {
                    op: l,
                    t,
                    bus,
                    reg,
                    share,
                })
            })
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// Whether load `l` of value `v` serves all of `v`'s uses (by the knob, PM scarcity, no
    /// reloads, or no bus slot to spare) and has more than one left.
    fn shared_load(&self, l: usize, v: usize) -> bool {
        let one = self.k.share[v] || self.pm_only(l) || !self.may_reload(l);
        one && self.left[v] > 1
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether `bus` at `t` is free and not planned for another operand's load (`avoid`).
    fn bus_open(&self, t: i32, bus: Bus, avoid: &[(i32, Bus, u8)]) -> bool {
        self.mrt.bus_free(t, bus) && !avoid.iter().any(|a| a.0 == t && a.1 == bus)
    }

    // TRLC-LINKS: REQ-TC-781
    /// The buses a load or store of op `o` may use.
    pub(crate) fn load_buses(&self, o: usize) -> Vec<Bus> {
        let (Kind::Load { obj, .. } | Kind::Store { obj, .. }) = self.cx.g.ops[o].kind else {
            return vec![];
        };
        let region = self.cx.d.objs[obj].region;
        if let Some(b) = self.region_bus[region] {
            return vec![b];
        }
        let table = self.cx.d.regions[region].kind == RegionKind::Table;
        let bcast = matches!(self.cx.g.ops[o].kind, Kind::Load { bcast: true, .. });
        match (self.pm_room(), self.k.pm_first && (table || !bcast)) {
            (false, _) => vec![Bus::Dm],
            (true, true) => vec![Bus::Pm, Bus::Dm],
            (true, false) => vec![Bus::Dm, Bus::Pm],
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether memory op `o` must use the PM bus (its accesses are scarce: the PM conflict
    /// cache holds few).
    pub(crate) fn pm_only(&self, o: usize) -> bool {
        self.cx.pm_ops.contains(&o)
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether a free-bus access may take the PM bus without leaving too few PM slots for
    /// the accesses whose region is on PM.
    pub(crate) fn pm_room(&self) -> bool {
        let pm = self.cx.m.pm();
        let cap = self.ii.min((pm.sets * pm.ways) as i32);
        let owed = self
            .cx
            .pm_ops
            .iter()
            .filter(|&&o| self.time[o].is_empty())
            .count() as i32;
        self.mrt.pm_count() + owed < cap
    }

    // TRLC-LINKS: REQ-TC-781
    /// A register for a load at `t` read at `c` (`share`: an open hold).
    fn pick_load_reg(
        &self,
        (t, c): (i32, i32),
        want: Option<Role>,
        (share, used): (bool, &[u8]),
    ) -> Option<u8> {
        let group = want.map_or(0, |r| self.cx.m.group(r));
        let mut order = self.reg_order(group);
        if self.k.strict && group != 0 {
            order.retain(|r| group >> r & 1 != 0);
        }
        order.into_iter().find(|&r| {
            !used.contains(&r)
                && if share {
                    self.regs.cap(r, t, true).is_some_and(|cap| cap >= c)
                } else {
                    self.regs.fits(r, t, c)
                }
        })
    }

    // TRLC-LINKS: REQ-TC-781
    /// Registers in the order a value preferring `group` tries them: the group first.
    pub(crate) fn reg_order(&self, group: u16) -> Vec<u8> {
        let (mut a, b): (Vec<u8>, Vec<u8>) = (0..16u8).partition(|r| group >> r & 1 != 0);
        a.extend(b);
        a
    }

    // TRLC-LINKS: REQ-TC-781
    /// Result registers of `o` at `c`.
    fn pick_dsts(&self, o: usize, c: i32, srcs: &[Src]) -> Option<Vec<u8>> {
        let mut taken: Vec<u8> = self
            .partner(o, c)
            .map(|q| self.parts[q].dsts.clone())
            .unwrap_or_default();
        taken.extend(srcs.iter().filter_map(|s| match s {
            Src::Load(l) if l.share => Some(l.reg),
            _ => None,
        }));
        let mut out = Vec::new();
        for &v in &self.cx.g.ops[o].dsts {
            let r = self.pick_dst(v, c, &taken)?;
            taken.push(r);
            out.push(r);
        }
        Some(out)
    }

    // TRLC-LINKS: REQ-TC-781
    /// A register for value `v` written at `c`: its preferred group first; best fit or
    /// longest free run by the knob.
    pub(crate) fn pick_dst(&self, v: usize, c: i32, taken: &[u8]) -> Option<u8> {
        let mut best: Option<(i32, u8)> = None;
        let free = self
            .reg_order(self.cx.pref[v])
            .into_iter()
            .filter(|r| !taken.contains(r));
        for r in free {
            let score = self.dst_score(v, c, r);
            if score.is_some_and(|s| best.is_none_or(|b| s > b.0)) {
                best = score.map(|s| (s, r));
            }
        }
        best.map(|b| b.1)
    }

    // TRLC-LINKS: REQ-TC-781
    /// The score of register `r` for value `v` written at `c` (`None`: not allowed): its
    /// fit, less a penalty outside the preferred group.
    fn dst_score(&self, v: usize, c: i32, r: u8) -> Option<i32> {
        let open = !self.cx.g.uses[v].is_empty();
        let cap = self.regs.cap(r, c, open)?;
        if open && cap < self.min_cap(c) {
            return None;
        }
        let pref = self.cx.pref[v];
        let in_pref = pref >> r & 1 != 0 || pref == 0;
        if self.k.strict && !in_pref {
            return None;
        }
        let need = c + 2 * self.cx.m.result_lat() + 2;
        Some(self.fit_score(cap, need) - if in_pref { 0 } else { 1 << 20 })
    }

    // TRLC-LINKS: REQ-TC-781
    /// The least room a computed value written at `c` needs (it cannot be loaded again): in a
    /// flat kernel to its end, else `min_room` cycles.
    pub(crate) fn min_cap(&self, c: i32) -> i32 {
        let flat = self.ii;
        if self.k.stages == 1 && !self.k.short {
            flat
        } else {
            (c + self.k.min_room).min(flat)
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Score of a free run ending at `cap` for a value needed until about `need`.
    fn fit_score(&self, cap: i32, need: i32) -> i32 {
        match (cap >= need, self.k.best_fit) {
            (true, true) => (1 << 16) - (cap - need).min(1 << 15),
            (true, false) => (1 << 16) + cap,
            (false, _) => cap - need,
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Commit compute op `o` at `c` with its operands and result registers.
    fn commit(&mut self, o: usize, c: i32, (srcs, dsts): (Vec<Src>, Vec<u8>)) {
        let vsrc = self.commit_srcs(c, &srcs);
        let kind = match self.cx.unit(o) {
            Unit::Mul => PartKind::Mul,
            Unit::Alu => PartKind::Alu,
            _ => PartKind::Move,
        };
        let vdst = self.new_results(o, c, &dsts);
        let p = self.push_part(Part {
            op: o,
            t: c,
            kind,
            srcs: vsrc.iter().map(|v| self.vis[*v].reg).collect(),
            vsrc,
            dsts,
            vdst,
        });
        let s = self.mrt.at_mut(c);
        match kind {
            PartKind::Mul => s.mul = Some(p),
            PartKind::Alu => s.alu = Some(p),
            _ => s.mv = Some(p),
        }
        self.time[o].push(c);
    }

    // TRLC-LINKS: REQ-TC-781
    pub(crate) fn push_part(&mut self, p: Part) -> usize {
        self.parts.push(p);
        self.parts.len() - 1
    }

    // TRLC-LINKS: REQ-TC-781
    /// Place the planned loads and read every operand at `c`; the instances read, in order.
    pub(crate) fn commit_srcs(&mut self, c: i32, srcs: &[Src]) -> Vec<usize> {
        let mut out: Vec<usize> = Vec::new();
        for (k, s) in srcs.iter().enumerate() {
            let vi = self.commit_src(&srcs[..k], &out, s);
            out.push(vi);
        }
        let mut seen: Vec<usize> = Vec::new();
        for &vi in &out {
            // Robust: every operand position is a use (`x * x` reads `x` twice), so a
            // computed square's register closes at its last use.
            let again = self.k.pressure && self.vis[vi].left > 0;
            if !seen.contains(&vi) || again {
                seen.push(vi);
                self.read(vi, c);
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-781
    /// The instance of operand `s`: live, the one of the same load planned for an earlier
    /// operand (`before`, committed as `done`), or a newly placed load.
    fn commit_src(&mut self, before: &[Src], done: &[usize], s: &Src) -> usize {
        let Src::Load(l) = s else {
            return src_vi(s);
        };
        let same = |x: &Src| matches!(x, Src::Load(y) if y.op == l.op && y.t == l.t);
        match before.iter().position(same) {
            Some(j) => done[j],
            None => self.commit_load(l),
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Place a planned load: its part, its instance and its register hold.
    fn commit_load(&mut self, l: &LoadPlan) -> usize {
        let v = self.cx.g.ops[l.op].dsts[0];
        self.retire(v);
        let left = if l.share { self.left[v] } else { 1 };
        self.vis.push(VInst {
            val: v,
            reg: l.reg,
            w: l.t,
            left,
            computed: false,
        });
        let vi = self.vis.len() - 1;
        let cap = self.regs.cap(l.reg, l.t, l.share).unwrap_or(l.t + self.ii);
        let hold = Hold {
            vi,
            w: l.t,
            e: l.t,
            open: true,
            cap,
        };
        self.regs.take(l.reg, hold);
        let p = self.push_part(Part {
            op: l.op,
            t: l.t,
            kind: PartKind::Mem(l.bus),
            srcs: vec![],
            vsrc: vec![],
            dsts: vec![l.reg],
            vdst: vec![vi],
        });
        self.mrt.put_bus(l.t, l.bus, p);
        self.book_access(l.op, l.t);
        self.fix_region_bus(l.op, l.bus);
        self.time[l.op].push(l.t);
        if l.share {
            self.live[v] = Some(vi);
        }
        vi
    }

    // TRLC-LINKS: REQ-TC-781
    /// A non-table region keeps the bus of its first access.
    pub(crate) fn fix_region_bus(&mut self, o: usize, bus: Bus) {
        let (Kind::Load { obj, .. } | Kind::Store { obj, .. }) = self.cx.g.ops[o].kind else {
            return;
        };
        let r = self.cx.d.objs[obj].region;
        if self.cx.d.regions[r].kind != RegionKind::Table {
            self.region_bus[r] = Some(bus);
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// End the live instance of `v` (it is loaded again): its hold closes at its last read.
    pub(crate) fn retire(&mut self, v: usize) {
        let Some(vi) = self.live[v].take() else {
            return;
        };
        let (reg, e) = (
            self.vis[vi].reg,
            self.regs.hold(self.vis[vi].reg, vi).map_or(0, |h| h.e),
        );
        self.vis[vi].left = 0;
        self.regs.read(
            reg,
            Read {
                vi,
                t: e,
                close: true,
            },
        );
    }

    // TRLC-LINKS: REQ-TC-781
    /// One use of instance `vi` at `c`.
    fn read(&mut self, vi: usize, c: i32) {
        let v = &mut self.vis[vi];
        if v.left == usize::MAX {
            return;
        }
        v.left -= 1;
        let (val, reg, done) = (v.val, v.reg, v.left == 0);
        self.left[val] -= 1;
        self.regs.read(
            reg,
            Read {
                vi,
                t: c,
                close: done,
            },
        );
        if done && self.live[val] == Some(vi) {
            self.live[val] = None;
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Instances for the results of `o` written at `c`.
    pub(crate) fn new_results(&mut self, o: usize, c: i32, dsts: &[u8]) -> Vec<usize> {
        let vals = self.cx.g.ops[o].dsts.clone();
        let mut out = Vec::new();
        for (&v, &r) in vals.iter().zip(dsts) {
            let n = self.left[v];
            self.vis.push(VInst {
                val: v,
                reg: r,
                w: c,
                left: n,
                computed: true,
            });
            let vi = self.vis.len() - 1;
            let cap = self.regs.cap(r, c, n > 0).unwrap_or(c + 1);
            let hold = Hold {
                vi,
                w: c,
                e: if n > 0 { c } else { c + 1 },
                open: n > 0,
                cap,
            };
            self.regs.take(r, hold);
            if n > 0 {
                self.live[v] = Some(vi);
            }
            out.push(vi);
        }
        out
    }
}
