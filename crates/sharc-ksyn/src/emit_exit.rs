// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The code of an exit guard (docs/design/ksyn.md 3.6). The guard branches out of the
//! iteration it tests before any store of that iteration: from the prologue and the
//! epilogue a conditional jump, from the hardware loop a conditional call (the loop is still
//! running in the fire code, so `CURLCNTR` gives the passes left). The fire code, after the
//! function's return:
//!
//! - calls the routine with the registers as at the guard (it runs the exact iteration);
//! - puts the iterations left after the fired one in R0: the entry's loop passes (prologue),
//!   `CURLCNTR` (one less when the guard belongs to the body's next iteration) with the loop
//!   and the call left (`POP LOOP, POP PCSTK; POP PCSTK`), or 0 (epilogue, one-iteration
//!   entry);
//! - `next`: SISD, every chain moved to where the entry of the following iteration expects it
//!   (one MODIFY per chain), then done (0 left), the one-iteration entry `one` (1 left:
//!   prologue and epilogue without the loop), or the loop passes word and the entry `enter`
//!   (before the mode bits, the pins and the prologue).

use crate::addr::Chain;
use crate::emit::{BudgetSlot, Em, Site, TrackState, CTX_COUNT, CTX_INST, CTX_LOOPS};
use crate::emit_frame::dag_operand;
use crate::ir::Kind;
use crate::mrt::Bus;

/// How a fire code counts the iterations left after the fired one (REQ-TC-841): a
/// constant, the entry's loop passes word plus a constant (a prologue pass), or the loop
/// counter plus a constant (the loop).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Left {
    Zero(i64),
    Loops(i64),
    Cntr(i64),
}

impl Em<'_> {
    // TRLC-LINKS: REQ-TC-820
    /// The kernel's label `.L_NAME_s`.
    pub(crate) fn label(&self, s: &str) -> String {
        format!(".L_{}_{s}", self.cx.d.name)
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-940
    /// Label `s` here, for an exit or tracked guard only.
    pub(crate) fn exit_label(&mut self, s: &str) {
        if self.cx.d.exits_on_fire() {
            let l = self.label(s);
            self.lines.push(format!("{l}:"));
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// The guard's stage.
    fn guard_stage(&self) -> i64 {
        self.guard_part().map_or(0, |g| self.sigma(g))
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841, REQ-TC-940
    /// How the fire code of the guard at `site` counts the iterations left. An entry of
    /// `m = L + D` iterations (`L` loop passes, `D` prologue passes) runs iteration
    /// `b - stage` in pass `b` (prologue pass `j` is pass `lo + j`, loop pass `L - c` (loop
    /// counter `c`) pass `hi + L - c`, epilogue pass `j` pass `m + lo + j`), so `m - 1 - n`
    /// are left after the fired iteration `n`.
    fn left_at(&self, site: Site) -> Left {
        let (lo, hi) = self.stages;
        let (d, g) = (hi - lo, self.guard_stage());
        match site {
            Site::Pro(j) => Left::Loops(d - 1 - (lo + j - g)),
            Site::Body => Left::Cntr(d - 1 - hi + g),
            Site::Epi(j) => Left::Zero(g - lo - 1 - j),
            Site::Few(b, m) => Left::Zero(m - 1 - (b - g)),
            Site::Forced => Left::Zero(0),
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// The fire code label of `left`.
    fn stub_name(left: Left) -> String {
        match left {
            Left::Zero(0) => "fire_z".into(),
            Left::Zero(c) => format!("fire_z{c}"),
            Left::Loops(0) => "fire_p".into(),
            Left::Loops(c) => format!("fire_p{c}"),
            Left::Cntr(_) => "fire_b".into(),
        }
    }

    // TRLC-LINKS: REQ-TC-820
    /// The guard's branch at the current site: (`JUMP` or `CALL`, fire code label).
    pub(crate) fn fire_target(&mut self) -> (&'static str, String) {
        let left = self.left_at(self.site);
        if !self.stubs.contains(&left) {
            self.stubs.push(left);
        }
        let op = if matches!(left, Left::Cntr(_)) {
            "CALL"
        } else {
            "JUMP"
        };
        (op, Self::stub_name(left))
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// The fire code an always firing guard takes (it falls through into `next`): the
    /// first pass of a looped entry that runs the guard.
    fn hot_stub(&self) -> Left {
        let (lo, hi) = self.stages;
        let g = self.guard_stage();
        if g < hi {
            self.left_at(Site::Pro(g - lo))
        } else {
            self.left_at(Site::Body)
        }
    }

    // TRLC-LINKS: REQ-TC-940
    /// The instance DM operand holding the elapsed hot-iteration count (`k[elapsed]`),
    /// addressed through `tr.reg`.
    fn elapsed_operand(tr: TrackState) -> String {
        dag_operand(tr.elapsed_dm, tr.reg)
    }

    // TRLC-LINKS: REQ-TC-940
    /// Whether fire stub `left` always fires with `elapsed == 0` (first prologue guard
    /// pass), allowing it to rely on the zero-invariant on `k[elapsed]`.
    fn is_zero_elapsed(&self, left: Left) -> bool {
        matches!(left, Left::Loops(c) if self.spread_d() - 1 - c == 0)
    }

    // TRLC-LINKS: REQ-TC-940
    /// Segment entry and re-entry for tracked guards (SISD, chains at `c.start` of the next
    /// iteration): at initial entry loads `tr.reg` with the DM instance pointer, loads
    /// `CTX_COUNT` into R0, and establishes `k[elapsed] = 0`; at `dispatch` clamps `seg =
    /// min(total_left, max(budget, 0))` and `rem = total_left - seg` when budgeted, stores
    /// `CTX_SEG`, then dispatches `seg == 0` to `forced`, `1..=D` to `one`/`fewM`, and falls
    /// through into `enter` with `CTX_LOOPS = seg - D` when `seg > D`.
    pub(crate) fn dispatch_entry(&mut self, tr: TrackState) {
        let ti = tr.reg;
        let inst_w = self.ctx_word(CTX_INST);
        if ti >= 8 {
            self.push(format!("I{ti} = {inst_w}"));
        } else {
            self.push(format!("R1 = {inst_w}"));
            self.push(format!("I{ti} = R1"));
        }
        self.push(format!("R0 = {}", self.ctx_word(CTX_COUNT)));
        self.push("R1 = 0");
        self.push(format!("{} = R1", Self::elapsed_operand(tr)));
        if let Some((_, left)) = tr.leave {
            self.push(format!("{} = R1", dag_operand(left, tr.reg)));
        }
        self.exit_label("dispatch");
        if let Some(b) = tr.budget {
            self.load_budget(tr, b);
            self.push("R1 = MAX(R1, R4)");
            self.push("R1 = MIN(R0, R1)");
            self.push("R2 = R0 - R1");
            self.push(format!("{} = R2", self.ctx_word(b.rem)));
            self.push(format!("{} = R1", self.ctx_word(tr.seg)));
            self.push("R0 = R1 - 1");
            self.push(format!("IF LT JUMP {}", self.label("forced")));
        } else {
            self.push(format!("{} = R0", self.ctx_word(tr.seg)));
            self.push("R0 = R0 - 1");
        }
        self.few_dispatch_dec();
        self.push(format!("{} = R0", self.ctx_word(CTX_LOOPS)));
    }

    // TRLC-LINKS: REQ-TC-1100
    /// At `next` (chains at the following iteration, the samples left in R0): when the
    /// `leave` word's bit 31 is set, jump to `leave`, which stores R0 into `left` and
    /// finishes the call through `done` with a zero segment.
    fn leave_test(&mut self, tr: TrackState) {
        let Some((word, _)) = tr.leave else {
            return;
        };
        self.load_inst_word(tr, word);
        self.push("R1 = PASS R1");
        self.push(format!("IF LT JUMP {}", self.label("leave")));
    }

    // TRLC-LINKS: REQ-TC-940
    /// Load the carried budget word described by `b` into `R1`, and zero into `R4`,
    /// preserving `R0` (`total_left`) and `I{tr.reg}` (holding the DM instance pointer)
    /// while respecting PGR 9-13.
    fn load_budget(&mut self, tr: TrackState, b: BudgetSlot) {
        self.load_inst_word(tr, (b.bus, b.off));
    }

    // TRLC-LINKS: REQ-TC-940, REQ-TC-1100
    /// Load the instance word `off` of part `bus` into `R1`, and zero into `R4`, preserving
    /// `R0` and `I{tr.reg}` (holding the DM instance pointer) while respecting PGR 9-13.
    fn load_inst_word(&mut self, tr: TrackState, (bus, off): (Bus, u32)) {
        let i = tr.reg;
        let b = BudgetSlot { rem: 0, bus, off };
        if b.bus == Bus::Dm {
            self.push("R4 = 0");
            self.push(format!("R1 = {}", dag_operand(b.off, i)));
            return;
        }
        self.push(format!("R1 = {}", dag_operand(0, i)));
        self.push(format!("I{i} = R1"));
        let inst_w = self.ctx_word(CTX_INST);
        if i >= 8 {
            self.push("R4 = 0");
            self.push(format!("R1 = {}", dag_operand(b.off, i)));
            self.push(format!("I{i} = {inst_w}"));
        } else {
            self.push("NOP");
            self.push(format!("R1 = {}", dag_operand(b.off, i)));
            self.push(format!("R4 = {inst_w}"));
            self.push(format!("I{i} = R4"));
            self.push("R4 = 0");
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-940
    /// After the function's return: the fire code of each site (the one an always firing
    /// guard takes falls through), the re-entry decision, the forced-fire handler (when
    /// budgeted), and the entries without the loop.
    pub(crate) fn exit_code(&mut self) {
        if !self.cx.d.exits_on_fire() {
            return;
        }
        let few: Vec<String> = (1..=self.spread_d()).map(|m| self.few_code(m)).collect();
        let forced = self
            .track
            .and_then(|tr| Some(self.forced_code(tr, tr.budget?)));
        let hot = self.hot_stub();
        let mut order: Vec<Left> = self.stubs.clone();
        order.sort_by_key(|l| match l {
            Left::Zero(c) => (0, *c),
            Left::Cntr(_) => (1, 0),
            Left::Loops(c) => (2, *c),
        });
        order.retain(|l| *l != hot);
        order.push(hot);
        let n = order.len();
        for (k, left) in order.into_iter().enumerate() {
            self.fire_code(left, k + 1 < n);
        }
        self.next_entry();
        if let Some(code) = forced {
            self.lines.push(code);
        }
        for code in few {
            self.lines.push(code);
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// Instructions loading the unadjusted iterations-left base into `R0`, and its constant
    /// offset `c`.
    fn left_base(&self, left: Left) -> (Vec<String>, i64) {
        match left {
            Left::Zero(c) => (vec![format!("R0 = {c}")], 0),
            Left::Loops(c) => (vec!["R0 = ".to_string() + &self.ctx_word(CTX_LOOPS)], c),
            Left::Cntr(c) => (
                ["R0 = CURLCNTR", "POP LOOP, POP PCSTK", "POP PCSTK"]
                    .map(String::from)
                    .to_vec(),
                c,
            ),
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841, REQ-TC-940
    /// Applies constant offset `c` (`R0 += c`, where `c <= 0`) to the iterations-left count
    /// in `R0`.
    fn adjust_left_offset(&mut self, c: i64) {
        if c == 0 {
            return;
        }
        if self.track.is_some() && c == -1 {
            self.push("R0 = R0 - 1");
        } else {
            self.push(format!("R1 = {}", -c));
            self.push("R0 = R0 - R1");
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841, REQ-TC-940
    /// Emits `R0 = remaining_iterations` for fire stub `left` (adding `CTX_REM` when budgeted).
    fn emit_fire_left(&mut self, left: Left) {
        let rem_w = self.track.and_then(|tr| tr.budget.map(|b| b.rem));
        if let (Left::Zero(0), Some(rem_w)) = (left, rem_w) {
            self.push(format!("R0 = {}", self.ctx_word(rem_w)));
            return;
        }
        let (lines, c) = self.left_base(left);
        for l in lines {
            self.push(l);
        }
        self.adjust_left_offset(c);
        if let Some(rem_w) = rem_w {
            self.push(format!("R1 = {}", self.ctx_word(rem_w)));
            self.push("R0 = R0 + R1");
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841, REQ-TC-940
    /// Fire code `left`: for tracked guards whose `elapsed` is not statically zero, store
    /// `elapsed` into `k[elapsed]` using registers outside `keep` and reset it to zero after
    /// the call (stubs with `elapsed == 0` rely on the zero-invariant); then the iterations
    /// left to R0 (adding `CTX_REM` when budgeted), then the jump to `next` (`jump`) or a
    /// fall through into it.
    fn fire_code(&mut self, left: Left, jump: bool) {
        self.exit_label(&Self::stub_name(left));
        let write_el = self.track.filter(|_| !self.is_zero_elapsed(left));
        if let Some(tr) = write_el {
            self.store_elapsed(tr, left);
        }
        self.push(format!("CALL {}", self.guard_sym()));
        if let Some(tr) = write_el {
            self.push("R0 = 0");
            self.push(format!("{} = R0", Self::elapsed_operand(tr)));
        }
        self.emit_fire_left(left);
        if jump {
            self.push(format!("JUMP {}", self.label("next")));
        }
    }

    // TRLC-LINKS: REQ-TC-940
    /// Before calling the routine in fire code `left` (in SIMD): compute the elapsed hot
    /// iterations of this segment into `tr.fire_regs[0]` (leaving every `keep` register
    /// intact) and store it to `k[elapsed]` (whose 2-word slot absorbs PEy's paired store).
    fn store_elapsed(&mut self, tr: TrackState, left: Left) {
        let [t0, t1] = tr.fire_regs;
        match left {
            Left::Loops(c) => {
                let k = self.spread_d() - 1 - c;
                self.push(format!("R{t0} = {k}"));
            }
            Left::Zero(c) => {
                self.push(format!("R{t0} = {}", self.ctx_word(tr.seg)));
                if c == 0 {
                    self.push(format!("R{t0} = R{t0} - 1"));
                } else {
                    self.push(format!("R{t1} = {}", c + 1));
                    self.push(format!("R{t0} = R{t0} - R{t1}"));
                }
            }
            Left::Cntr(c) => {
                self.push(format!("R{t0} = {}", self.ctx_word(tr.seg)));
                self.push(format!("R{t1} = CURLCNTR"));
                self.push(format!("R{t0} = R{t0} - R{t1}"));
                if c + 1 == 1 {
                    self.push(format!("R{t0} = R{t0} - 1"));
                } else if c + 1 != 0 {
                    self.push(format!("R{t1} = {}", c + 1));
                    self.push(format!("R{t0} = R{t0} - R{t1}"));
                }
            }
        }
        self.push(format!("{} = R{t0}", Self::elapsed_operand(tr)));
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841, REQ-TC-940
    /// `next`: SISD, the chains at the following iteration, then by the iterations left in R0
    /// done (tracked: with `CTX_SEG = 0` so `done` returns 0), or re-entry (`dispatch` when
    /// tracked; else an entry without the loop or `enter`).
    fn next_entry(&mut self) {
        self.exit_label("next");
        self.set_mode(false);
        let steps: Vec<(u8, i64)> = (self.a.chains.iter())
            .map(|c| (c.ireg, self.reentry_step(c)))
            .filter(|s| s.1 != 0)
            .collect();
        for (i, d) in steps {
            self.push(format!("MODIFY(I{i}, {d})"));
        }
        if let Some(tr) = self.track {
            self.leave_test(tr);
            self.push("R0 = PASS R0");
            self.push(format!("IF GT JUMP {}", self.label("dispatch")));
            self.push("R0 = 0");
            if let Some((_, left)) = tr.leave {
                self.exit_label("leave");
                self.push(format!("{} = R0", dag_operand(left, tr.reg)));
                self.push("R0 = 0");
            }
            self.push(format!("{} = R0", self.ctx_word(tr.seg)));
            self.push(format!("JUMP {}", self.label("done")));
            return;
        }
        self.push("R1 = 1");
        self.push("R0 = R0 - R1");
        self.push(format!("IF LT JUMP {}", self.label("done")));
        self.few_dispatch();
        self.push(format!("{} = R0", self.ctx_word(CTX_LOOPS)));
        self.push(format!("JUMP {}", self.label("enter")));
    }

    // TRLC-LINKS: REQ-TC-940
    /// Words chain `c` moves from its start of iteration `n` to where the guard routine
    /// expects it at iteration `n` (within a circular block's length).
    fn forced_step(&self, c: &Chain) -> i64 {
        let lead = self.chain_lead(c).unwrap_or(c.start);
        let d = lead - c.start;
        c.len.map_or(d, |n| d.rem_euclid(n.max(1)))
    }

    // TRLC-LINKS: REQ-TC-940
    /// Forced-fire body for `guard exit`: moves chains to `chain_lead`, enables SIMD/mode
    /// bits, and calls the guard routine directly.
    fn forced_exit_body(&mut self) {
        let steps: Vec<(u8, i64)> = (self.a.chains.iter())
            .map(|c| (c.ireg, self.forced_step(c)))
            .filter(|s| s.1 != 0)
            .collect();
        for (i, d) in steps {
            self.push(format!("MODIFY(I{i}, {d})"));
        }
        self.set_mode(true);
        self.push(format!("CALL {}", self.guard_sym()));
    }

    // TRLC-LINKS: REQ-TC-940
    /// Emits one pass `b` of a forced-fire `guard call` body; returns `true` once the guard
    /// instruction (emitted as an unconditional `CALL`) has been reached.
    fn forced_call_pass(&mut self, b: i64, (first, last): (i64, i64)) -> bool {
        self.site = Site::Forced;
        let qs = self.pass_qs((b == first, b == last), (b, (0, 0)));
        let squeeze = self.s.robust && self.ptr.is_some();
        for q in qs {
            let parts: Vec<usize> = self.at_q[q as usize]
                .iter()
                .copied()
                .filter(|&p| b - self.sigma(p) == 0)
                .collect();
            if squeeze && parts.is_empty() {
                continue;
            }
            self.sync(b, q, &parts);
            let guard = parts
                .iter()
                .any(|&p| self.cx.g.ops[self.s.parts[p].op].kind == Kind::Guard);
            let line = self.instruction(&parts, None);
            self.push(line);
            if guard {
                return true;
            }
            self.advance(b, q, &parts);
        }
        false
    }

    // TRLC-LINKS: REQ-TC-940
    /// Forced-fire body for `guard call`: runs one straight-line iteration up to the guard,
    /// issuing an unconditional `CALL` of the routine.
    fn forced_call_body(&mut self) {
        let (lo, hi) = self.stages;
        self.set_btf();
        self.set_mode(true);
        self.pins();
        self.track_entry();
        for b in lo..=hi {
            if self.forced_call_pass(b, (lo, hi)) {
                break;
            }
        }
        self.ptr = None;
    }

    // TRLC-LINKS: REQ-TC-940
    /// Forced-fire handler (SISD on entry, chains at `c.start` of iteration `n`, `CTX_REM >=
    /// 1`): `forced_seg` (from `seg_end` after `seg > 0` hot iterations) stores `CTX_SEG` to
    /// `k[elapsed]` and falls into `forced` (entered directly from `dispatch` when `seg == 0`
    /// with `k[elapsed] == 0`); for `guard exit` moves chains to `chain_lead`, enables mode
    /// bits and calls the routine; for `guard call` runs one straight-line iteration up to
    /// the guard (issuing an unconditional `CALL`); resets `k[elapsed] = 0`, sets `R0 =
    /// CTX_REM - 1`, and jumps to `next`.
    fn forced_code(&mut self, tr: TrackState, b: BudgetSlot) -> String {
        let keep = std::mem::take(&mut self.lines);
        let el_op = Self::elapsed_operand(tr);
        self.exit_label("forced_seg");
        self.push(format!("R0 = {}", self.ctx_word(tr.seg)));
        self.push(format!("{el_op} = R0"));
        self.exit_label("forced");
        if self.cx.d.exit_guard() {
            self.forced_exit_body();
        } else {
            self.forced_call_body();
        }
        self.push("R0 = 0");
        self.push(format!("{el_op} = R0"));
        self.push(format!("R0 = {}", self.ctx_word(b.rem)));
        self.push("R0 = R0 - 1");
        self.push(format!("JUMP {}", self.label("next")));
        std::mem::replace(&mut self.lines, keep).join("\n")
    }

    // TRLC-LINKS: REQ-TC-841
    /// With R0 the iterations left less one (R1 = 1): to the entry without the loop of `m`
    /// iterations when R0 is `m - 1`, for `m` up to `D`.
    fn few_dispatch(&mut self) {
        for m in 1..=self.spread_d() {
            if m > 1 {
                self.push("R0 = R0 - R1");
            }
            self.push(format!("IF EQ JUMP {}", self.label(&few_label(m))));
        }
    }

    // TRLC-LINKS: REQ-TC-940
    /// Like [`Em::few_dispatch`] using single-cycle `R0 = R0 - 1` (no `R1 = 1` needed).
    fn few_dispatch_dec(&mut self) {
        for m in 1..=self.spread_d() {
            if m > 1 {
                self.push("R0 = R0 - 1");
            }
            self.push(format!("IF EQ JUMP {}", self.label(&few_label(m))));
        }
    }

    // TRLC-LINKS: REQ-TC-820
    /// Words chain `c` moves from where it points at the guard of iteration n to where the
    /// entry of iteration n + 1 expects it (its start in the place of n + 1); within a
    /// block's length for a circular block.
    fn reentry_step(&self, c: &Chain) -> i64 {
        let lead = self.chain_lead(c).unwrap_or(c.start);
        let d = c.adv + c.start - lead;
        c.len.map_or(d, |n| d.rem_euclid(n.max(1)))
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841, REQ-TC-940
    /// The text of the entry of `m` iterations without the loop (every pass straight, the
    /// chains tracked), then `seg_end` (when budgeted) or `done`.
    fn few_code(&mut self, m: i64) -> String {
        let keep = std::mem::take(&mut self.lines);
        let (lo, hi) = self.stages;
        self.exit_label(&few_label(m));
        // the routine of the fire before may have changed the flag
        self.set_btf();
        self.set_mode(true);
        self.pins();
        self.track_entry();
        let (first, last) = (lo, m - 1 + hi);
        for b in first..=last {
            self.site = Site::Few(b, m);
            let qs = self.pass_qs((b == first, b == last), (b, (0, m - 1)));
            self.pass((b, (0, m - 1)), qs, None);
        }
        if self.track.is_some_and(|t| t.budget.is_some()) {
            self.park_all(m);
            self.push(format!("JUMP {}", self.label("seg_end")));
        } else {
            self.park(m);
            self.push(format!("JUMP {}", self.label("done")));
        }
        std::mem::replace(&mut self.lines, keep).join("\n")
    }
}

// TRLC-LINKS: REQ-TC-820, REQ-TC-841
/// The label of the entry of `m` iterations without the loop.
fn few_label(m: i64) -> String {
    if m == 1 {
        "one".into()
    } else {
        format!("few{m}")
    }
}
