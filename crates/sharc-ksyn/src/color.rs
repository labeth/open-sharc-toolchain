// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The registers of the constructive core (docs/design/ksyn.md 5.5 layer 3): the times give
//! each value instance a modulo lifetime; the lifetimes are coloured as circular arcs under
//! the pins, the role groups of packed instructions and a select's result register, and the
//! result is the [`Schedule`] the emitter takes.

use std::collections::BTreeMap;

use crate::desc::Opc;
use crate::ims::Ims;
use crate::ir::{Kind, Unit};
use crate::mrt::Bus;
use crate::prep::commutes;
use crate::sched::{Part, PartKind, Schedule, VInst};
use crate::spill::Spill;
use sharc_isa::machine::Hazard;

/// The share of the II (one in this many rows) whose bus slots second loads leave free,
/// so the times stay findable after them (REQ-TC-892).
const SPARE_SHARE: usize = 8;

/// The write time of a pinned value's instance (before every row).
const PIN_W: i32 = -1_000_000;

/// Why the registers could not be assigned (the repair, REQ-TC-877).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Why {
    /// More values live than registers.
    Full(Full),
    /// These values cannot be in the role groups their packed readers need: no packed
    /// instruction may read them.
    Apart(Vec<usize>),
    /// These loaded values live too long: each is loaded again for its later readers (the
    /// statements listed keep the first load, REQ-TC-892).
    Again(Vec<(usize, Vec<usize>)>),
    /// The exact colouring hit the wall-clock safety cap: no result may stand on it.
    Capped(String),
}

/// A row with more values live than registers: the computed values waiting there, longest
/// first, how many too many are live, and the loaded values waiting there too.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Full {
    pub vals: Vec<usize>,
    pub over: usize,
    pub loads: Vec<usize>,
}

/// One value instance while colouring.
#[derive(Clone, Debug)]
struct Inst {
    val: usize,
    w: i32,
    e: i32,
    computed: bool,
    /// The instance whose register this one shares (itself, or a select's else operand).
    unit: usize,
}

/// The colouring state of one schedule.
struct Color<'s, 'c, 'a> {
    s: &'s Ims<'c, 'a>,
    inst: Vec<Inst>,
    /// Instance of each computed or pinned value, and of each loaded operand (op, position).
    of_val: Vec<Option<usize>>,
    of_use: BTreeMap<(usize, usize), usize>,
    /// Registers each unit may take.
    mask: Vec<u16>,
    reg: Vec<Option<u8>>,
    /// Commutative ops whose operands are exchanged.
    swapped: Vec<bool>,
}

// TRLC-LINKS: REQ-TC-876
/// The registers of the times `s`, as a schedule, or why there are none.
pub fn color(s: &Ims) -> Result<Schedule, Why> {
    crate::phase::time(crate::phase::Phase::Color, || colored(s))
}

// TRLC-LINKS: REQ-TC-876
/// [`color`] uncounted.
fn colored(s: &Ims) -> Result<Schedule, Why> {
    let n = s.rows.cx.g.ops.len();
    crate::effort::tick(n as u64);
    let mut c = Color {
        s,
        inst: Vec::new(),
        of_val: vec![None; s.rows.cx.d.vals.len()],
        of_use: BTreeMap::new(),
        mask: Vec::new(),
        reg: Vec::new(),
        swapped: vec![false; n],
    };
    c.instances();
    c.groups()?;
    c.unread();
    c.assign()?;
    Ok(c.schedule())
}

impl Color<'_, '_, '_> {
    // TRLC-LINKS: REQ-TC-876
    /// The time of op `o`.
    fn at(&self, o: usize) -> i32 {
        self.s.rows.t[o].unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-876
    /// The instances: pins, each result of each node, each load; their last reads; a
    /// select's result shares its else operand's register.
    fn instances(&mut self) {
        let cx = self.s.rows.cx;
        for p in &cx.d.pins {
            self.of_val[p.val] = Some(self.inst.len());
            self.push(p.val, PIN_W, false);
            self.reg[self.inst.len() - 1] = Some(p.reg);
        }
        for o in (0..cx.g.ops.len()).filter(|&o| !self.s.rows.is_load(o)) {
            for &v in &cx.g.ops[o].dsts {
                self.of_val[v] = Some(self.inst.len());
                self.push(v, self.at(o), true);
            }
        }
        for l in &self.s.loads {
            let k = self.inst.len();
            self.push(cx.g.ops[l.op].dsts[0], l.t, false);
            self.of_use.extend(l.uses.iter().map(|&u| (u, k)));
        }
        self.ends();
    }

    // TRLC-LINKS: REQ-TC-876
    /// A new instance of `val` written at `w`, unread so far.
    fn push(&mut self, val: usize, w: i32, computed: bool) {
        let unit = self.inst.len();
        self.inst.push(Inst {
            val,
            w,
            e: w + 1,
            computed,
            unit,
        });
        self.mask.push(!self.s.rows.cx.pinned);
        self.reg.push(None);
    }

    // TRLC-LINKS: REQ-TC-876
    /// The instance operand `pos` of op `u` reads.
    fn src(&self, u: usize, pos: usize) -> usize {
        let v = self.s.rows.cx.g.ops[u].srcs[pos];
        let k = self.of_use.get(&(u, pos)).copied().or(self.of_val[v]);
        k.unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-876
    /// Last reads, and the units of selects.
    fn ends(&mut self) {
        let cx = self.s.rows.cx;
        for u in (0..cx.g.ops.len()).filter(|&u| !self.s.rows.is_load(u)) {
            for pos in 0..cx.g.ops[u].srcs.len() {
                let k = self.src(u, pos);
                self.inst[k].e = self.inst[k].e.max(self.s.read_time((u, pos)));
            }
            if cx.unit(u) == Unit::Sel {
                let (d, e) = (
                    self.of_val[cx.g.ops[u].dsts[0]].unwrap_or(0),
                    self.src(u, 3),
                );
                self.inst[d].unit = self.inst[e].unit;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-876
    /// The role groups of every packed instruction narrow their operands' registers; a
    /// commutative op is exchanged when only that fits.
    fn groups(&mut self) -> Result<(), Why> {
        let r = &self.s.rows;
        let pairs: Vec<(usize, usize)> = (0..r.ii)
            .filter_map(|t| Some((r.mrt.at(t).mul?, r.mrt.at(t).alu?)))
            .collect();
        pairs.into_iter().try_for_each(|pair| self.group_pair(pair))
    }

    // TRLC-LINKS: REQ-TC-876
    /// The role groups of the packed multiply `m` and ALU op `a`; the values both read
    /// when one cannot meet its groups.
    fn group_pair(&mut self, (m, a): (usize, usize)) -> Result<(), Why> {
        let r = &self.s.rows;
        let vals = |o: usize| r.cx.g.ops[o].srcs.clone();
        let apart = || Why::Apart([vals(m), vals(a)].concat());
        for o in [m, a] {
            let first = self.s.rows.orient(o).unwrap_or(false);
            let swaps = commutes(&self.s.rows.cx.g.ops[o].kind);
            let fits = self.narrow(o, first) || swaps && self.narrow(o, !first);
            if !fits {
                return Err(apart());
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-876
    /// Narrow the operands of packed op `o` to its roles' groups (`swap`: exchanged);
    /// `false` and no change when an operand would have no register left.
    fn narrow(&mut self, o: usize, swap: bool) -> bool {
        let cx = self.s.rows.cx;
        let Some(roles) = cx.roles[o].clone() else {
            return false;
        };
        let n = roles.len();
        let pos = |k: usize| if swap && n == 2 { 1 - k } else { k };
        let want: Vec<(usize, u16)> = (0..n)
            .map(|k| (self.inst[self.src(o, pos(k))].unit, cx.m.group(roles[k])))
            .collect();
        let fits = |&(u, g): &(usize, u16)| match self.reg[u] {
            Some(reg) => g >> reg & 1 != 0,
            None => self.mask[u] & g != 0,
        };
        if !want.iter().all(fits) {
            return false;
        }
        want.iter().for_each(|&(u, g)| self.mask[u] &= g);
        self.swapped[o] = swap;
        true
    }

    // TRLC-LINKS: REQ-TC-783, REQ-TC-876
    /// Registers the stall rules count as read by a compute that does not name them (a
    /// unary ALU operation's unused operand field, [`crate::timing_plus::compute_profile`])
    /// are kept from the results of two-cycle units written within the stall's distance
    /// before it (SHARC+), so such a read never waits for a result nobody reads.
    fn unread(&mut self) {
        let cx = self.s.rows.cx;
        let (ii, far) = (self.s.rows.ii, cx.m.clear_dist(Hazard::TwoCycleResult));
        if far <= 1 {
            return;
        }
        let (reads, slow) = self.profiles();
        for o in slow {
            let w = self.at(o);
            let near = |t: i32| (1..far).contains(&(t - w).rem_euclid(ii));
            let keep = reads
                .iter()
                .filter(|r| near(r.0))
                .fold(0u16, |m, r| m | r.1);
            self.keep_out(o, keep);
        }
    }

    // TRLC-LINKS: REQ-TC-783
    /// The computes that read registers they do not name (their time and those registers,
    /// as encoded alone or packed with the multiply of their row) and the computes that
    /// write through two-cycle units.
    fn profiles(&self) -> (Vec<(i32, u16)>, Vec<usize>) {
        let cx = self.s.rows.cx;
        let r = &self.s.rows;
        let packed = |o: usize| {
            let slot = r.mrt.at(self.at(o));
            slot.alu == Some(o) && slot.mul.is_some()
        };
        let mut known: BTreeMap<(Opc, bool), (u16, bool)> = BTreeMap::new();
        let mut profile = |o: usize| match cx.g.ops[o].kind {
            Kind::Compute(opc) => *known.entry((opc, packed(o))).or_insert_with(|| {
                crate::timing_plus::compute_profile(opc, packed(o), cx.m.cpu).unwrap_or_default()
            }),
            _ => (0, false),
        };
        let (mut reads, mut slow) = (Vec::new(), Vec::new());
        for o in (0..cx.g.ops.len()).filter(|&o| !self.s.rows.is_load(o)) {
            let (unnamed, two) = profile(o);
            if unnamed != 0 {
                reads.push((self.at(o), unnamed));
            }
            if two {
                slow.push(o);
            }
        }
        (reads, slow)
    }

    // TRLC-LINKS: REQ-TC-783, REQ-TC-876
    /// The results of op `o` take none of the registers `keep` (while another is left).
    fn keep_out(&mut self, o: usize, keep: u16) {
        let cx = self.s.rows.cx;
        for k in cx.g.ops[o].dsts.iter().filter_map(|&v| self.of_val[v]) {
            let u = self.inst[k].unit;
            if self.mask[u] & !keep != 0 {
                self.mask[u] &= !keep;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-876
    /// The rows (bit per row of the II) each unit holds its register in.
    fn cells(&self) -> Vec<Vec<u64>> {
        let ii = self.s.rows.ii;
        let mut c = vec![vec![0u64; (ii as usize).div_ceil(64)]; self.inst.len()];
        for x in self.inst.iter().filter(|x| x.w > PIN_W) {
            for t in x.w + 1..=x.e.min(x.w + ii) {
                let q = t.rem_euclid(ii) as usize;
                c[x.unit][q / 64] |= 1 << (q % 64);
            }
        }
        c
    }

    // TRLC-LINKS: REQ-TC-876
    /// Colour the units, in three register orders; the first that fits stays.
    fn assign(&mut self) -> Result<(), Why> {
        let cells = self.cells();
        let over = self.crowded(&cells);
        if !over.is_empty() {
            return Err(self.unbind(&cells, &over));
        }
        let pins = self.reg.clone();
        let mut miss = 0;
        for order in 0..3 {
            self.reg = pins.clone();
            match self.assign_in(&cells, order) {
                None => return Ok(()),
                Some(u) => miss = u,
            }
        }
        self.reg = pins;
        if self.exact(&cells)? {
            return Ok(());
        }
        Err(self.why(&cells, miss))
    }

    // TRLC-LINKS: REQ-TC-897, REQ-TC-1013
    /// The exact colouring of the units without a register ([`crate::colorsat`]); `false`
    /// and no change when there is none; [`Why::Capped`] when the safety cap stopped it.
    /// Under `Params::swing`, uses sound pigeonhole pre-checks and clique symmetry breaking.
    fn exact(&mut self, cells: &[Vec<u64>]) -> Result<bool, Why> {
        let units: Vec<usize> = (0..self.inst.len())
            .filter(|&u| self.inst[u].unit == u && self.reg[u].is_none())
            .collect();
        let cap = self.s.rows.p.cap();
        let lives = crate::colorsat::Lives {
            cells,
            mask: &self.mask,
        };
        let got = if self.s.rows.p.swing {
            crate::colorsat::assign_swing(&units, lives, (self.s.rows.ii, cap))
        } else {
            crate::colorsat::assign(&units, lives, cap)
        }
        .map_err(Why::Capped)?;
        let Some(regs) = got else {
            return Ok(false);
        };
        regs.into_iter().for_each(|(u, r)| self.reg[u] = Some(r));
        Ok(true)
    }

    // TRLC-LINKS: REQ-TC-876
    /// One colouring: units from the emptiest row on in time order, those across it first,
    /// each in the first free register of its order; the unit without one.
    fn assign_in(&mut self, cells: &[Vec<u64>], order: u8) -> Option<usize> {
        let ii = self.s.rows.ii;
        let live = |q: usize| {
            cells
                .iter()
                .filter(|c| c[q / 64] >> (q % 64) & 1 != 0)
                .count()
        };
        let cut = (0..ii as usize).min_by_key(|&q| (live(q), q)).unwrap_or(0);
        let crosses = |u: usize| cells[u][cut / 64] >> (cut % 64) & 1 != 0;
        let mut units: Vec<usize> = (0..self.inst.len())
            .filter(|&u| self.inst[u].unit == u && self.reg[u].is_none())
            .collect();
        units.sort_by_key(|&u| {
            (
                !crosses(u),
                (self.inst[u].w + 1 - cut as i32).rem_euclid(ii),
                u,
            )
        });
        let mut used = vec![vec![0u64; cells[0].len()]; 16];
        for u in units {
            let meets = |r: &u8| {
                used[*r as usize]
                    .iter()
                    .zip(&cells[u])
                    .any(|(a, b)| a & b != 0)
            };
            let prev = (self.inst[u].w.rem_euclid(ii)) as usize;
            let abuts = |r: u8| used[r as usize][prev / 64] >> (prev % 64) & 1 != 0;
            let mut regs: Vec<u8> = (0..16u8)
                .filter(|r| self.mask[u] >> r & 1 != 0 && !meets(r))
                .collect();
            match order {
                0 => regs.sort_by_key(|&r| {
                    (!abuts(r), (self.mask[u] != !self.s.rows.cx.pinned) as u8, r)
                }),
                1 => regs.sort_by_key(|&r| (!abuts(r), std::cmp::Reverse(r))),
                _ => {}
            }
            let Some(&r) = regs.first() else {
                return Some(u);
            };
            self.reg[u] = Some(r);
            used[r as usize]
                .iter_mut()
                .zip(&cells[u])
                .for_each(|(a, b)| *a |= b);
        }
        None
    }

    // TRLC-LINKS: REQ-TC-877, REQ-TC-913
    /// Whether unit `u` failed from MF role-group restrictions rather than register-file capacity.
    fn is_apart(&self, cells: &[Vec<u64>], (u, row, room): (usize, usize, usize)) -> bool {
        let ii = self.s.rows.ii as usize;
        let has = |c: &[u64], q: usize| c[q / 64] >> (q % 64) & 1 != 0;
        let live = |q: usize| cells.iter().filter(|c| has(c, q)).count();
        if self.s.rows.p.swing && (0..ii).map(live).max().unwrap_or(0) > room {
            return false;
        }
        live(row) < room && self.mask[u] != !self.s.rows.cx.pinned
    }

    // TRLC-LINKS: REQ-TC-877, REQ-TC-918
    /// Why unit `u` found no register: its role groups when registers are left in every row
    /// it holds, else the values waiting in its fullest row.
    fn why(&self, cells: &[Vec<u64>], u: usize) -> Why {
        let ii = self.s.rows.ii as usize;
        let has = |c: &[u64], q: usize| c[q / 64] >> (q % 64) & 1 != 0;
        let live = |q: usize| cells.iter().filter(|c| has(c, q)).count();
        let room = (16 - self.s.rows.cx.pinned.count_ones()) as usize;
        if let Some(w) = self.why_swing(cells, room) {
            return w;
        }
        let row = (0..ii)
            .filter(|&q| has(&cells[u], q))
            .max_by_key(|&q| live(q))
            .unwrap_or(0);
        if self.is_apart(cells, (u, row, room)) {
            return Why::Apart(vec![self.inst[u].val]);
        }
        let row = (0..ii).max_by_key(|&q| live(q)).unwrap_or(row);
        let mut at: Vec<&Inst> = self
            .inst
            .iter()
            .filter(|x| has(&cells[x.unit], row))
            .collect();
        at.sort_by_key(|x| (std::cmp::Reverse(x.e - x.w), x.val));
        let over = (live(row) + 1).saturating_sub(room);
        let loaded: Vec<usize> = (0..self.inst.len())
            .filter(|&k| self.inst[k].unit == k && has(&cells[k], row))
            .collect();
        let again = self.agains(&loaded, over.max(1));
        if !again.is_empty() {
            return Why::Again(again);
        }
        let vals = at.iter().filter(|x| x.computed).map(|x| x.val).collect();
        let mut loads: Vec<usize> = at
            .iter()
            .filter(|x| !x.computed && x.w > PIN_W && x.e - x.w > 2)
            .map(|x| x.val)
            .collect();
        loads.sort_unstable();
        loads.dedup();
        Why::Full(Full { vals, over, loads })
    }

    // TRLC-LINKS: REQ-TC-918
    /// Under `Params::swing`, when register file pressure fits (`max_live <= room`) yet exact
    /// colouring failed, diagnose the UNSAT core to distinguish circular-arc wraps from
    /// role-group/Hall obstructions instead of guessing from a greedy miss.
    fn why_swing(&self, cells: &[Vec<u64>], room: usize) -> Option<Why> {
        if !self.s.rows.p.swing {
            return None;
        }
        let ii = self.s.rows.ii as usize;
        let has = |c: &[u64], q: usize| c[q / 64] >> (q % 64) & 1 != 0;
        let max_live = (0..ii)
            .map(|q| cells.iter().filter(|c| has(c, q)).count())
            .max()
            .unwrap_or(0);
        if max_live > room {
            return None;
        }
        let units: Vec<usize> = (0..self.inst.len())
            .filter(|&k| self.inst[k].unit == k && self.reg[k].is_none())
            .collect();
        let lives = crate::colorsat::Lives {
            cells,
            mask: &self.mask,
        };
        let cfg = (
            !self.s.rows.cx.pinned,
            crate::colorsat::CORE_EFFORT,
            self.s.rows.p.cap(),
        );
        match crate::colorsat::diagnose(&units, lives, cfg) {
            Err(note) => Some(Why::Capped(note)),
            Ok(crate::colorsat::Diag::Unsat(core)) => self.why_from_core(&core),
            Ok(crate::colorsat::Diag::Sat(_) | crate::colorsat::Diag::Unknown) => None,
        }
    }

    // TRLC-LINKS: REQ-TC-918
    /// Translate an exact UNSAT core into the minimal `Again` / `Apart` / `Full` miss.
    fn why_from_core(&self, core: &crate::colorsat::Core) -> Option<Why> {
        if !core.pure_wrap && !core.narrowed.is_empty() {
            let again = self.agains(&core.narrowed, 1);
            if !again.is_empty() {
                return Some(Why::Again(again));
            }
            if let Some(val) = self.pick_apart_from_core(&core.narrowed) {
                return Some(Why::Apart(vec![val]));
            }
        }
        let again = self.agains(&core.units, 1);
        if !again.is_empty() {
            return Some(Why::Again(again));
        }
        Some(Why::Full(self.full_from_units(&core.units)))
    }

    // TRLC-LINKS: REQ-TC-918
    /// Longest-lived unit in `narrowed` not already listed in `Params::apart`.
    fn pick_apart_from_core(&self, narrowed: &[usize]) -> Option<usize> {
        narrowed
            .iter()
            .copied()
            .filter(|&k| !self.s.rows.p.apart.contains(&self.inst[k].val))
            .max_by_key(|&k| {
                (
                    self.inst[k].e - self.inst[k].w,
                    std::cmp::Reverse(self.inst[k].val),
                )
            })
            .map(|k| self.inst[k].val)
    }

    // TRLC-LINKS: REQ-TC-918
    /// Build a `Why::Full` payload restricted to the exact UNSAT core units.
    fn full_from_units(&self, units: &[usize]) -> Full {
        let mut at: Vec<&Inst> = units.iter().map(|&k| &self.inst[k]).collect();
        at.sort_by_key(|x| (std::cmp::Reverse(x.e - x.w), x.val));
        let vals = at.iter().filter(|x| x.computed).map(|x| x.val).collect();
        let mut loads: Vec<usize> = at
            .iter()
            .filter(|x| !x.computed && x.w > PIN_W && x.e - x.w > 2)
            .map(|x| x.val)
            .collect();
        loads.sort_unstable();
        loads.dedup();
        Full {
            vals,
            over: 1,
            loads,
        }
    }

    // TRLC-LINKS: REQ-TC-877
    /// The units to free from their role groups so that no row has more units bound to
    /// one role group than the group has registers: while a row has, the longest-lived unit
    /// there is freed and named.
    fn crowded(&mut self, cells: &[Vec<u64>]) -> Vec<usize> {
        let cx = self.s.rows.cx;
        let has = |u: usize, q: usize| cells[u][q / 64] >> (q % 64) & 1 != 0;
        let mut out = Vec::new();
        for g in crate::model::ROLES.map(|r| cx.m.group(r)) {
            let cap = (g & !cx.pinned).count_ones() as usize;
            loop {
                let bound = |u: &usize| {
                    self.inst[*u].unit == *u && self.reg[*u].is_none() && self.mask[*u] & !g == 0
                };
                let at = |q: usize| {
                    (0..self.inst.len())
                        .filter(bound)
                        .filter(|&u| has(u, q))
                        .collect::<Vec<_>>()
                };
                let worst = (0..self.s.rows.ii as usize)
                    .map(at)
                    .max_by_key(Vec::len)
                    .unwrap_or_default();
                let life = |u: &usize| cells[*u].iter().map(|w| w.count_ones()).sum::<u32>();
                let Some(&u) = worst
                    .iter()
                    .filter(|_| worst.len() > cap)
                    .max_by_key(|u| (life(u), **u))
                else {
                    break;
                };
                out.push(u);
                self.mask[u] = !cx.pinned;
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    // TRLC-LINKS: REQ-TC-877, REQ-TC-892, REQ-TC-917
    /// Why the units `over` crowd their groups: the loaded ones that may be loaded again
    /// for their later readers, else (under `Params::swing` when the file itself overflows)
    /// loaded values on over-full file rows, else the values to keep out of packed instructions.
    fn unbind(&self, cells: &[Vec<u64>], over: &[usize]) -> Why {
        let again = self.agains(over, over.len());
        if !again.is_empty() {
            return Why::Again(again);
        }
        if let Some(again) = self.swing_file_agains(cells) {
            return Why::Again(again);
        }
        let mut vals: Vec<usize> = over.iter().map(|&u| self.inst[u].val).collect();
        vals.sort_unstable();
        vals.dedup();
        Why::Apart(vals)
    }

    // TRLC-LINKS: REQ-TC-917
    /// Under `Params::swing`, when the register file itself overflows (`max_live > room`), return
    /// splittable loaded values from the fullest row before emitting `Why::Apart` on computed values.
    fn swing_file_agains(&self, cells: &[Vec<u64>]) -> Option<Vec<(usize, Vec<usize>)>> {
        if !self.s.rows.p.swing {
            return None;
        }
        let ii = self.s.rows.ii as usize;
        let has = |c: &[u64], q: usize| c[q / 64] >> (q % 64) & 1 != 0;
        let live = |q: usize| cells.iter().filter(|c| has(c, q)).count();
        let room = (16 - self.s.rows.cx.pinned.count_ones()) as usize;
        let row = (0..ii).max_by_key(|&q| live(q))?;
        if live(row) <= room {
            return None;
        }
        let loaded: Vec<usize> = (0..self.inst.len())
            .filter(|&k| self.inst[k].unit == k && has(&cells[k], row))
            .collect();
        let again = self.agains(&loaded, loaded.len());
        (!again.is_empty()).then_some(again)
    }

    // TRLC-LINKS: REQ-TC-892
    /// Up to `most` of the loaded units `units` (longest-lived first) that a second load
    /// may cut: each value with the statements that keep the first load.
    fn agains(&self, units: &[usize], most: usize) -> Vec<(usize, Vec<usize>)> {
        let mut loaded: Vec<usize> = units
            .iter()
            .copied()
            .filter(|&u| !self.inst[u].computed && self.inst[u].w > PIN_W)
            .collect();
        loaded.sort_by_key(|&u| (std::cmp::Reverse(self.inst[u].e - self.inst[u].w), u));
        let d = self.s.rows.cx.d;
        let mut out: Vec<(usize, Vec<usize>)> = Vec::new();
        if most == 0 {
            return out;
        }
        let most = self.most_again(loaded.len(), most);
        for u in loaded {
            let val = self.inst[u].val;
            let Some(direct) = self.split_of(u) else {
                continue;
            };
            let s = Spill {
                val,
                direct: direct.clone(),
                remat: false,
                again: true,
                skip: false,
            };
            let fresh = !out.iter().any(|x| x.0 == val);
            if fresh && crate::reload::moved(d, &s).is_some() {
                out.push((val, direct));
            }
            if out.len() >= most {
                break;
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-892, REQ-TC-909, REQ-TC-917
    /// How many of `loaded` values a miss names for a second load, `most` asked for: under
    /// `choose` or `swing`, return every cuttable load so downstream budgeting can pick
    /// zero-index-register reloads; else no more than the table's spare slots.
    fn most_again(&self, loaded: usize, most: usize) -> usize {
        if self.s.rows.p.choose || self.s.rows.p.swing {
            loaded
        } else {
            most.min(self.spare_slots())
        }
    }

    // TRLC-LINKS: REQ-TC-892
    /// The bus slots of the table no access holds, less a margin: a second load needs one,
    /// so no more are asked for than the table can give.
    fn spare_slots(&self) -> usize {
        let r = &self.s.rows;
        let free = |b: Bus| (0..r.ii).filter(|&t| r.mrt.bus_free(t, b)).count();
        (free(Bus::Dm) + free(Bus::Pm)).saturating_sub(r.ii as usize / SPARE_SHARE)
    }

    // TRLC-LINKS: REQ-TC-892
    /// Where loaded unit `u` is cut: at the widest gap between its reads; the reads of its
    /// value up to the gap keep the first load (their statements). `None`: no gap.
    fn split_of(&self, u: usize) -> Option<Vec<usize>> {
        let mut reads: Vec<i32> = self
            .of_use
            .iter()
            .filter(|(_, &k)| k == u)
            .map(|(&x, _)| self.s.read_time(x))
            .collect();
        reads.sort_unstable();
        let cut = reads
            .windows(2)
            .filter(|w| w[1] - w[0] > 1)
            .max_by_key(|w| (w[1] - w[0], std::cmp::Reverse(w[0])))?[0];
        let g = &self.s.rows.cx.g;
        let mut direct: Vec<usize> = g.uses[self.inst[u].val]
            .iter()
            .filter(|&&x| self.s.read_time(x) <= cut)
            .map(|x| x.0)
            .collect();
        direct.sort_unstable();
        direct.dedup();
        Some(direct)
    }

    // TRLC-LINKS: REQ-TC-876
    /// The register of instance `k`.
    fn r(&self, k: usize) -> u8 {
        self.reg[self.inst[k].unit].unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-876
    /// A part of op `o` at `t` reading the operand positions `srcs`, writing nothing.
    fn part(&self, (o, t): (usize, i32), kind: PartKind, srcs: &[usize]) -> Part {
        let vsrc: Vec<usize> = srcs.iter().map(|&p| self.src(o, p)).collect();
        Part {
            op: o,
            t,
            kind,
            srcs: vsrc.iter().map(|&k| self.r(k)).collect(),
            vsrc,
            dsts: Vec::new(),
            vdst: Vec::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-876
    /// Part `p` writing its op's results.
    fn writing(&self, mut p: Part) -> Part {
        let cx = self.s.rows.cx;
        let vdst: Vec<usize> = cx.g.ops[p.op]
            .dsts
            .iter()
            .filter_map(|&v| self.of_val[v])
            .collect();
        p.dsts = vdst.iter().map(|&k| self.r(k)).collect();
        p.vdst = vdst;
        p
    }

    // TRLC-LINKS: REQ-TC-876
    /// The parts of node op `o` at its time, by its template.
    fn parts_of(&self, o: usize) -> Vec<Part> {
        let r = &self.s.rows;
        let t = self.at(o);
        let all: Vec<usize> = (0..r.cx.g.ops[o].srcs.len()).collect();
        let compute = |kind: PartKind| {
            let srcs: Vec<usize> = if self.swapped[o] {
                vec![1, 0]
            } else {
                all.clone()
            };
            vec![self.writing(self.part((o, t), kind, &srcs))]
        };
        match r.cx.unit(o) {
            Unit::Mul => compute(PartKind::Mul),
            Unit::Alu => compute(PartKind::Alu),
            Unit::Move => compute(PartKind::Move),
            Unit::Call => vec![self.part((o, t), PartKind::Call, &all)],
            Unit::Sel => self.sel_parts(o, t),
            _ => self.mem_parts(o, t),
        }
    }

    // TRLC-LINKS: REQ-TC-876
    /// The parts of access node `o` at `t`: a broadcast through a register, a gather, a
    /// lane store, a plain access.
    fn mem_parts(&self, o: usize, t: i32) -> Vec<Part> {
        let r = &self.s.rows;
        let k = &r.cx.g.ops[o].kind;
        let all: Vec<usize> = (0..r.cx.g.ops[o].srcs.len()).collect();
        let bus = |u: i32| PartKind::Mem(r.bus_at(o, u).unwrap_or(Bus::Dm));
        match r.cx.unit(o) {
            Unit::Via => vec![
                self.part((o, t - 1), bus(t - 1), &[]),
                self.writing(self.part((o, t), PartKind::Move, &[])),
            ],
            Unit::Gather => self.gather_parts(o, t),
            _ if r.cx.tf_lane(o) => vec![self.part((o, t), bus(t), &all)],
            _ if matches!(k, Kind::Store { lane: Some(_), .. }) => vec![
                self.part((o, t - 1), PartKind::Move, &all),
                self.part((o, t), bus(t), &[]),
            ],
            _ => vec![self.part((o, t), bus(t), &all)],
        }
    }

    // TRLC-LINKS: REQ-TC-876
    /// A gather's index move and its transfer (a load writes its result, a scatter reads
    /// its value).
    fn gather_parts(&self, o: usize, t: i32) -> Vec<Part> {
        let r = &self.s.rows;
        let lead = crate::ir::gather_lead(&r.cx.m, &r.cx.g.ops[o].kind);
        let store = r.cx.g.ops[o].dsts.is_empty();
        let index = self.part((o, t - lead), PartKind::Move, &[0]);
        let xfer = if store {
            self.part((o, t), PartKind::Mem(Bus::Dm), &[1])
        } else {
            self.writing(self.part((o, t), PartKind::Mem(Bus::Dm), &[]))
        };
        vec![index, xfer]
    }

    // TRLC-LINKS: REQ-TC-876, REQ-TC-788
    /// A select's compare (operands in the order its condition tests) and conditional copy.
    fn sel_parts(&self, o: usize, t: i32) -> Vec<Part> {
        let Kind::Compute(Opc::Sel { float, cmp }) = self.s.rows.cx.g.ops[o].kind else {
            return Vec::new();
        };
        let (swap, _) = cmp.order(float);
        let first: &[usize] = if swap { &[1, 0] } else { &[0, 1] };
        vec![
            self.part((o, t - 1), PartKind::Alu, first),
            self.writing(self.part((o, t), PartKind::Cond, &[2, 3])),
        ]
    }

    // TRLC-LINKS: REQ-TC-876, REQ-TC-909
    /// The schedule: every node's parts and every load, in time order, and the instances.
    fn schedule(&self) -> Schedule {
        let r = &self.s.rows;
        let mut parts: Vec<Part> = Vec::new();
        for (k, l) in self.s.loads.iter().enumerate() {
            let vi = self.of_use[&l.uses[0]];
            debug_assert!(k < self.s.loads.len());
            parts.push(Part {
                op: l.op,
                t: l.t,
                kind: PartKind::Mem(l.bus),
                srcs: vec![],
                vsrc: vec![],
                dsts: vec![self.r(vi)],
                vdst: vec![vi],
            });
        }
        let nodes = (0..r.cx.g.ops.len()).filter(|&o| !r.is_load(o) && r.t[o].is_some());
        parts.extend(nodes.flat_map(|o| self.parts_of(o)));
        parts.sort_by_key(|p| p.t);
        let vis = (0..self.inst.len())
            .map(|k| {
                let x = &self.inst[k];
                let left = if x.w > PIN_W { 0 } else { usize::MAX };
                VInst {
                    val: x.val,
                    reg: self.r(k),
                    w: x.w,
                    left,
                    computed: x.computed,
                }
            })
            .collect();
        Schedule {
            ii: r.ii,
            rotation: 0,
            parts,
            vis,
            region_bus: self.region_bus(),
            robust: true,
            wide: true,
            chains: r.p.chains,
            hot: r.p.hot.iter().copied().collect(),
            levels: r.p.chains && r.p.levels,
            swing: r.p.swing,
        }
    }

    // TRLC-LINKS: REQ-TC-876
    /// The bus of each region with one bus that is accessed (tables: per access).
    fn region_bus(&self) -> Vec<Option<Bus>> {
        let r = &self.s.rows;
        let mut out = vec![None; r.region_bus.len()];
        for o in 0..r.cx.g.ops.len() {
            if let Some(reg) = crate::rows::region_of(r.cx, o) {
                out[reg] = r.region_bus[reg];
            }
        }
        out
    }
}
