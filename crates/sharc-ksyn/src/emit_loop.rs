// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The loop of an emitted kernel (docs/design/ksyn.md section 2, `emit`): instructions of the
//! rotated body, the prologue and epilogue slices, and the last iteration's patches.

use crate::desc::{Opc, Stmt};
use crate::emit::{Em, Site, CTX_LOOPS};
use crate::emit_frame::PEYEN;
use crate::ir::Kind;
use crate::mrt::Bus;
use crate::sched::{Part, PartKind};
use crate::text;
use std::ops::Range;

/// The iterations a pass of straight-line code runs (in its frame: the entry's first
/// iteration is 0, or after the loop the count is): `lo ..= hi`.
pub(crate) type Iters = (i64, i64);

/// A pass and the iterations it runs.
pub(crate) type Run = (i64, Iters);

/// Every iteration (the loop body).
pub(crate) const ALL: Iters = (i64::MIN, i64::MAX);

// TRLC-LINKS: REQ-TC-788
/// The text of a select's part: its compare (the ALU part), or its conditional copy.
fn sel_text((float, cmp): (bool, crate::desc::Cmp), k: PartKind, part: &Part) -> String {
    if k == PartKind::Alu {
        text::compare(float, part.srcs[0], part.srcs[1])
    } else {
        text::cond_copy(cmp.order(float).1, part.dsts[0], part.srcs[0])
    }
}

impl Em<'_> {
    // TRLC-LINKS: REQ-TC-781, REQ-TC-841, REQ-TC-940
    /// The loop: prologue passes, rotated body, the peeled last body when patches need one,
    /// epilogue passes, with the saves of `keepx` words before the last iteration's stores.
    pub(crate) fn emit_loop(&mut self) {
        let ii = self.s.ii;
        let (lo, hi) = self.stages;
        let d = self.spread_d();
        let peel = self.peel();
        self.track_entry();
        for j in 0..d {
            self.site = Site::Pro(j);
            let qs = self.pass_qs((j == 0, false), (lo + j, (0, i64::MAX)));
            self.pass((lo + j, (0, i64::MAX)), qs, None);
        }
        self.settle(hi);
        self.push(format!("LCNTR = {}", self.ctx_word(CTX_LOOPS)));
        self.push("NOP");
        let end = format!(".L_{}_end", self.cx.d.name);
        self.push(format!("DO {end} UNTIL LCE"));
        let first = self.lines.len();
        self.site = Site::Body;
        self.pass((0, ALL), 0..ii, None);
        let last = self.lines.len() - 1;
        self.lines[last] = format!("{end}: {}", self.lines[last].trim_start());
        debug_assert!(last >= first);
        // after the loop the frame's iteration 0 is the count: the last iteration is -1
        let epi = (i64::MIN, -1);
        self.track_at(lo - i64::from(peel));
        if peel {
            self.site = Site::Epi(-1);
            self.save_keepx(lo - 1);
            self.pass((lo - 1, epi), 0..ii, Some(-1));
        }
        for j in 0..d {
            self.site = Site::Epi(j);
            self.save_keepx(lo + j);
            let qs = self.pass_qs((false, j == d - 1), (lo + j, epi));
            self.pass((lo + j, epi), qs, peel.then_some(-1));
        }
        if self.cx.d.budget().is_some() {
            self.park_all(0);
        } else {
            self.park(0);
        }
    }

    // TRLC-LINKS: REQ-TC-841
    /// The body positions straight-line pass `b` of iterations `it` emits: from the
    /// iteration's start (time 0) in the first pass of a sequence, up to its last part in
    /// the last one (`ends`: first, last), else all.
    pub(crate) fn pass_qs(&self, (first, last): (bool, bool), (b, it): Run) -> Range<i32> {
        let ii = self.s.ii;
        let from = if first {
            crate::layout::body_pos(0, ii, self.s.rotation)
        } else {
            0
        };
        let to = if last { self.last_busy(b, it) } else { ii };
        from..to
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-841
    /// One past the last body position of pass `b` with a part of iterations `it`.
    pub(crate) fn last_busy(&self, b: i64, it: Iters) -> i32 {
        (0..self.s.ii)
            .rev()
            .find(|&q| self.at_q[q as usize].iter().any(|&p| self.runs(p, b, it)))
            .map_or(0, |q| q + 1)
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-841
    /// The instructions of body positions `qs` of pass `b`, the parts of iterations `it`;
    /// `last`: the iteration whose parts are patched. A straight pass of a robust schedule
    /// leaves empty instructions out (the machine interlocks every register and flag
    /// dependence, so only the order of the instructions matters).
    pub(crate) fn pass(&mut self, (b, it): Run, qs: Range<i32>, last: Option<i64>) {
        let squeeze = self.s.robust && self.ptr.is_some();
        for q in qs {
            let parts: Vec<usize> = self.at_q[q as usize]
                .iter()
                .copied()
                .filter(|&p| self.runs(p, b, it))
                .collect();
            if squeeze && parts.is_empty() {
                continue;
            }
            self.sync(b, q, &parts);
            let line = self.instruction(&parts, last.map(|n| b - n));
            self.push(line);
            self.advance(b, q, &parts);
        }
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-841
    /// Whether pass `b` runs part `p`: its iteration there is one of `it`.
    fn runs(&self, p: usize, b: i64, it: Iters) -> bool {
        let n = b - self.sigma(p);
        it.0 <= n && n <= it.1
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-940
    /// One instruction of `parts`; a `junky` store of the last iteration (the parts of stage
    /// `last`) becomes a one-word store from the scratch DAG register, loaded by an
    /// instruction before.
    pub(crate) fn instruction(&mut self, parts: &[usize], last: Option<i64>) -> String {
        let mut order: Vec<usize> = parts.to_vec();
        order.sort_by_key(|&p| self.part_rank(p));
        let mut texts = Vec::new();
        for p in order {
            let patch = last.is_some_and(|l| self.sigma(p) == l) && self.is_junky(p);
            texts.push(self.part_text(p, patch));
        }
        texts.retain(|t| !t.is_empty());
        if texts.is_empty() {
            "NOP".to_string()
        } else {
            texts.join(", ")
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Field order of a part in an instruction: computes, DM, PM, register move, call.
    fn part_rank(&self, p: usize) -> u8 {
        match self.s.parts[p].kind {
            PartKind::Mul => 0,
            PartKind::Alu => 1,
            PartKind::Mem(Bus::Dm) => 2,
            PartKind::Mem(Bus::Pm) => 3,
            PartKind::Move => 4,
            PartKind::Call | PartKind::Cond => 5,
        }
    }

    // TRLC-LINKS: REQ-TC-781
    fn is_junky(&self, p: usize) -> bool {
        matches!(
            self.cx.g.ops[self.s.parts[p].op].kind,
            Kind::Store { junk_y: true, .. }
        )
    }

    // TRLC-LINKS: REQ-TC-781
    /// The text of part `p` (`patch`: the one-word store of a `junky` last iteration).
    fn part_text(&mut self, p: usize, patch: bool) -> String {
        let part = &self.s.parts[p];
        let op = &self.cx.g.ops[part.op];
        match (&op.kind, part.kind) {
            (Kind::Compute(Opc::Sel { float, cmp }), k) => sel_text((*float, *cmp), k, part),
            (Kind::Compute(opc), _) => text::compute(*opc, &part.dsts, &part.srcs),
            (Kind::Guard, _) => self.guard_text(),
            (Kind::Load { .. } | Kind::Store { .. } | Kind::Gather { .. }, k) => {
                self.access_part_text(p, k, patch)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-819, REQ-TC-821, REQ-TC-842
    /// The text of memory op part `p` of kind `k`: a gather's, a broadcast's through the
    /// scratch register, a lane store's, or a plain access (`patch` as [`Self::part_text`]).
    fn access_part_text(&mut self, p: usize, k: PartKind, patch: bool) -> String {
        match (&self.cx.g.ops[self.s.parts[p].op].kind, k) {
            (Kind::Gather { .. }, k) => self.gather_text(p, k),
            (Kind::Load { via: true, .. }, k) => self.via_text(p, k),
            (&Kind::Store { lane: Some(l), .. }, PartKind::Mem(bus))
                if self.s.tf_store(self.cx, p) =>
            {
                self.tf_text(p, l, bus)
            }
            (&Kind::Store { lane: Some(l), .. }, k) => self.lane_text(p, l, k),
            (_, PartKind::Mem(bus)) => self.access_text(p, bus, patch),
            _ => "NOP".to_string(),
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// The text of load or store part `p` on `bus` (`patch`: the one-word store of a
    /// `junky` last iteration).
    fn access_text(&mut self, p: usize, bus: Bus, patch: bool) -> String {
        let part = &self.s.parts[p];
        let mem = self.mem(p, bus);
        match self.cx.g.ops[part.op].kind {
            Kind::Store { swap, .. } => {
                let r = part.srcs[0];
                if patch {
                    self.one_word(&mem, r)
                } else {
                    text::store(&mem, r, swap)
                }
            }
            _ => text::load(part.dsts[0], &mem),
        }
    }

    // TRLC-LINKS: REQ-TC-821
    /// The text of a lane store's part: lane `lane` of the value to the scratch DAG
    /// register, or the one-word store of the scratch register. Without a scratch register
    /// the store runs alone in SISD (R or S register) and the transfer is empty.
    fn lane_text(&mut self, p: usize, lane: u8, k: PartKind) -> String {
        let file = if lane == 0 { "R" } else { "S" };
        let st = self.lane_store_part(p);
        let dag = self.index_reg(st).map_or(0, |i| usize::from(i >= 8));
        let scratch = self.lane_scratch[dag].clone();
        let PartKind::Mem(bus) = k else {
            let r = self.s.parts[p].srcs[0];
            return scratch.map_or(String::new(), |u| format!("{u} = {file}{r}"));
        };
        let mem = self.mem(p, bus);
        let store = scratch.map_or_else(
            || text::store(&mem, self.store_src(p), lane == 1),
            |u| format!("{mem} = {u}"),
        );
        self.scalar_store(store)
    }

    // TRLC-LINKS: REQ-TC-902
    /// The text of a conditional lane store's part: `IF TF` (lane x) or `IF NOT TF` (lane y)
    /// before the pair store of its value at the pair's first word (BTF is set in PEx only,
    /// so only that lane's PE stores; PEy's word is the next: PGR table 4-45, and the PRM's for
    /// complementary pairs, both for a data register as here), by an offset without update.
    fn tf_text(&mut self, p: usize, lane: u8, bus: Bus) -> String {
        let cc = if lane == 0 { "TF" } else { "NOT TF" };
        let mem = self.mem(p, bus);
        format!(
            "IF {cc} {}",
            text::store(&mem, self.s.parts[p].srcs[0], false)
        )
    }

    // TRLC-LINKS: REQ-TC-821
    /// The store part of the lane store that part `p` belongs to.
    fn lane_store_part(&self, p: usize) -> usize {
        let op = self.s.parts[p].op;
        (0..self.s.parts.len())
            .find(|&q| self.s.parts[q].op == op && matches!(self.s.parts[q].kind, PartKind::Mem(_)))
            .unwrap_or(p)
    }

    // TRLC-LINKS: REQ-TC-821
    /// The value register of lane store part `p` (read by its transfer part).
    fn store_src(&self, p: usize) -> u8 {
        let op = self.s.parts[p].op;
        self.s
            .parts
            .iter()
            .find(|q| q.op == op && q.kind == PartKind::Move)
            .map_or(0, |q| q.srcs[0])
    }

    // TRLC-LINKS: REQ-TC-842
    /// The text of a broadcast's part through the scratch DAG register: the load of its
    /// word to the scratch register, or the transfer to the data register (both PEs in
    /// SIMD).
    fn via_text(&self, p: usize, k: PartKind) -> String {
        let ld = self.via_load_part(p);
        let dag = self.index_reg(ld).map_or(0, |i| usize::from(i >= 8));
        let u = self.via_scratch[dag].clone().unwrap_or_default();
        match k {
            PartKind::Mem(bus) => format!("{u} = {}", self.mem(p, bus)),
            _ => format!("R{} = {u}", self.s.parts[p].dsts[0]),
        }
    }

    // TRLC-LINKS: REQ-TC-842
    /// The load part of the broadcast that part `p` belongs to.
    fn via_load_part(&self, p: usize) -> usize {
        let op = self.s.parts[p].op;
        (0..self.s.parts.len())
            .find(|&q| self.s.parts[q].op == op && matches!(self.s.parts[q].kind, PartKind::Mem(_)))
            .unwrap_or(p)
    }

    // TRLC-LINKS: REQ-TC-819
    /// The text of a gather's (scatter's) part: its index transfer, or its load (store).
    fn gather_text(&self, p: usize, k: PartKind) -> String {
        let part = &self.s.parts[p];
        let (i, m) = self.a.ptr[p].unwrap_or((0, crate::addr::GATHER_M));
        match k {
            PartKind::Mem(bus) if part.dsts.is_empty() => {
                text::store(&text::pre(bus, i, m), part.srcs[0], false)
            }
            PartKind::Mem(bus) => text::load(part.dsts[0], &text::pre(bus, i, m)),
            _ => format!("M{} = R{}", crate::addr::GATHER_M, part.srcs[0]),
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// A one-word store of register `r`'s x lane to `mem`: the scratch DAG register takes
    /// it in an instruction before; without one, the store runs alone in SISD before the
    /// instruction (empty text).
    fn one_word(&mut self, mem: &str, r: u8) -> String {
        let store = match self.scratch.clone() {
            Some(u) => {
                self.push(format!("{u} = R{r}"));
                format!("{mem} = {u}")
            }
            None => text::store(mem, r, false),
        };
        self.scalar_store(store)
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-821
    /// SIMD duplicates a DAG source into both words, on every core: the two PEs share the
    /// DAG registers (PGR 2-13, 6-4; PRM 7-4). Keep the scheduled capture (the data register
    /// may already be reused), but run the store in SISD before the instruction (empty text).
    fn scalar_store(&mut self, store: String) -> String {
        if self.site == Site::Body {
            let stall = self
                .cx
                .m
                .machine()
                .extra(sharc_isa::machine::Extra::SimdModeToggle);
            self.body_cycles += 5 + 2 * stall as i32;
        }
        let peyen = format!("MODE1 0x{PEYEN:X}");
        self.push(format!("BIT CLR {peyen}"));
        self.push("NOP");
        self.push(store);
        self.push(format!("BIT SET {peyen}"));
        self.push("NOP");
        String::new()
    }

    // TRLC-LINKS: REQ-TC-781
    /// The memory operand of memory part `p`.
    fn mem(&self, p: usize, bus: Bus) -> String {
        if let Some((i, imm)) = self.a.off[p] {
            return text::pre_imm(bus, i, imm);
        }
        if let Some((i, imm)) = self.a.post[p] {
            return text::post_imm(bus, i, imm);
        }
        let (i, m) = self.a.ptr[p].unwrap_or((0, 5));
        text::post(bus, i, m)
    }

    // TRLC-LINKS: REQ-TC-781
    /// The guard statement's (condition, symbol).
    fn guard_stmt(&self) -> Option<(crate::desc::Cond, String)> {
        self.cx.d.stmts.iter().find_map(|s| match s {
            Stmt::Guard { cond, sym, .. } => Some((*cond, sym.clone())),
            _ => None,
        })
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-820, REQ-TC-940
    /// The guard's instruction: a conditional call of the routine, an unconditional call
    /// inside a budgeted `guard call`'s forced-fire body, or a branch to the fire code of
    /// the site (`emit_exit`).
    fn guard_text(&mut self) -> String {
        let cond = self.guard_cond();
        if !self.cx.d.exits_on_fire() {
            return text::call(cond, &self.guard_sym());
        }
        if self.site == Site::Forced {
            return format!("CALL {}", self.guard_sym());
        }
        let (op, stub) = self.fire_target();
        text::branch(cond, op, &self.label(&stub))
    }

    // TRLC-LINKS: REQ-TC-781
    fn guard_cond(&self) -> crate::desc::Cond {
        self.guard_stmt().map_or(crate::desc::Cond::Le, |g| g.0)
    }

    // TRLC-LINKS: REQ-TC-781
    pub(crate) fn guard_sym(&self) -> String {
        self.guard_stmt().map_or_else(String::new, |g| g.1)
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-841
    /// Before pass `b` after the loop: save the x words (a pair, in SIMD) of the `keepx`
    /// stores it runs for the last iteration (iteration -1 of the frame) to the context
    /// block through a register free at the body boundary.
    fn save_keepx(&mut self, b: i64) {
        let parts: Vec<(usize, u32)> = self
            .ctx
            .backup
            .iter()
            .copied()
            .filter(|(p, _)| b - self.sigma(*p) == -1)
            .collect();
        if parts.is_empty() {
            return;
        }
        let live = self.live_at(self.s.rotation, true);
        let r = (0..16u8)
            .find(|&r| live >> r & 1 == 0 && self.writable(r))
            .unwrap_or(0);
        // in the straight-line passes every chain's word is tracked
        let at = |e: &Em, c: usize| e.ptr.as_ref().map(|v| v[c]);
        for (p, w) in parts {
            let Some(mem) = self
                .word_of(p)
                .and_then(|x| self.block_operand(x, &at, Some(r)))
            else {
                continue;
            };
            self.push(text::load(r, &mem));
            self.push(format!("{} = R{r}", self.ctx_word(w)));
        }
        self.inst_regs = [None, None];
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-882
    /// The bus, block and word of memory part `p`'s object (blocks only).
    pub(crate) fn word_of(&self, p: usize) -> Option<(Bus, usize, u32)> {
        let bus = self.bus_of(p)?;
        let (b, w) = self.l.at(self.obj_of(p)?, bus)?;
        Some((bus, b, w))
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-882
    /// After the loop, in SISD: put the saved x words of `keepx` stores back (through the
    /// instance registers [`Em::exit_inst`] set).
    pub(crate) fn restore_keepx(&mut self) {
        let parts = self.ctx.backup.clone();
        for (p, w) in parts {
            let Some(mem) = self
                .word_of(p)
                .and_then(|(bus, b, x)| self.inst_operand(bus, b, x))
            else {
                continue;
            };
            self.push(format!("R0 = {}", self.ctx_word(w)));
            self.push(text::store(&mem, 0, false));
        }
    }
}
