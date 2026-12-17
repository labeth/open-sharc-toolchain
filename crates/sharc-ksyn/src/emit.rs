// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Emission of a scheduled kernel (docs/design/ksyn.md section 2, `emit`): a C-callable
//! function `NAME(instance, stream pointers..., count)` that saves the callee-saved registers it uses,
//! sets up its index registers, runs the once statements, then the loop. An iteration's
//! instructions run in stages, one per pass of the loop (the pass of its rotation point,
//! the one before, and after it as many as the schedule spans, REQ-TC-841): `D` prologue
//! passes (the first iterations' early stages), `count - D` rotated bodies (`count - D - 1`
//! and one more emitted after the loop when the last iteration needs patches), and `D`
//! epilogue passes (the last iterations' late stages). Chains skip the accesses of the
//! stages a prologue or epilogue pass leaves out; `emit_ptr` moves them where the next
//! access expects them.
//!
//! Last-iteration patches: a `junky` store stores the x word only (through an index
//! register as a one-word transfer); a `keepx` store's x word is saved before the last
//! iteration's store and put back after the loop.
//!
//! The kernel's context words: the iteration count of earlier calls, this call's count and
//! loop count, the instance pointer, per stream the bias that turns the stream's pointer at
//! the guard call into the global iteration number, ring phases, and the saved words of
//! `keepx` stores. What is kept from call to call (the iteration base, ring phases, and the
//! data blocks: tables, records, fixed words, rings) is in the instance the caller passes
//! ([`Inst`], REQ-TC-882); the rest is in the call's frame (REQ-TC-880). The emission limits: schedule times from 0 (no load before its
//! iteration), `count >= D + 1` (`D + 2` with patches, [`Kernel::min_count`]). Any number
//! of streams: the instance pointer, their pointers, then the count, are the function's
//! arguments (ABI docs/abi.md: R4, R8, R12, then the stack).

use crate::addr::{addressing, Addressing, Chain, Place};
use crate::desc::{RegionKind, Stmt, Track};
use crate::ir::Kind;
use crate::layout::{body_pos, layout, stage_of, Layout};
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::sched::{PartKind, Schedule};

/// One word of a table and the producer's reference to the value it holds
/// (docs/design/ksyn.md section 3.1: the `x=` / `y=` text of the object, uninterpreted).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableWord {
    /// The instance part (DM or PM) and the word's offset in it.
    pub bus: Bus,
    pub word: u32,
    /// The object's reference for this lane; `None`: the word is zero.
    pub value: Option<String>,
    /// The word holds integer bits.
    pub int: bool,
}

/// An emitted kernel.
#[derive(Clone, Debug)]
pub struct Kernel {
    /// Assembly: data blocks and the function `_NAME`.
    pub asm: String,
    /// C text: `NAME_setup(inst, pm, PARAM)` fills an instance's tables, `NAME_clear(inst, pm)`
    /// zeroes its state and links its PM part.
    pub setup_c: String,
    /// The table words a producer fills itself (a compiler that holds the entries as its own
    /// values instead of C text), in placement order.
    pub setup: Vec<TableWord>,
    /// The interface of the guard's routine (docs/design/ksyn.md 3.4): one fact per line.
    pub contract: String,
    pub layout: Layout,
    pub addressing: Addressing,
    /// The last iteration is emitted after the loop (patches).
    pub peel: bool,
    /// Stream arguments, after the instance pointer and before the count (R4, R8, R12, then
    /// the stack).
    pub streams: usize,
    /// The context words and the instance's layout.
    pub ctx: CtxMap,
    pub inst: Inst,
    /// Data registers live across the guard's call (pins aside).
    pub live: u16,
    /// The callee-saved registers the frame saves (docs/abi.md): data registers and
    /// index registers, one bit per number.
    pub saves: [u16; 2],
    /// The guard's kept values and their registers.
    pub keep: Vec<(usize, u8)>,
    /// The guard routine's pointers.
    pub pointers: Vec<Pointer>,
    /// The guard is an exit (docs/design/ksyn.md 3.6): nothing is live across its call.
    pub exit: bool,
    /// Elapsed / budget tracking on the guard (REQ-TC-939).
    pub track: Track,
    /// Index register held live across the kernel for tracked `elapsed` / `budget`
    /// accesses (`None` when not tracked, REQ-TC-940).
    pub track_i: Option<u8>,
    /// The instance DM word holding the samples left when the kernel left on its `leave`
    /// word (0 otherwise; `None` without `leave`, REQ-TC-1100).
    pub left: Option<u32>,
    /// The kernel stores lanes conditionally on BTF (REQ-TC-902): its routine sets BTF again
    /// (PEx set, PEy clear) at its return.
    pub tf: bool,
    /// Prologue (and epilogue) passes: the stages an iteration spans, less one.
    pub spread: u32,
    /// The call's frame (REQ-TC-880): its words below the frame pointer, word `j` at
    /// `I6 - 2 - j`, and the frame word of the first per-call context word.
    pub frame: u32,
    pub frame_ctx: u32,
    /// Blocks in the frame (scratch regions, REQ-TC-881): block and the frame word of its
    /// word 0 (word `w` at `I6 - 2 - lo + w`).
    pub frame_blocks: Vec<(usize, u32)>,
}

impl Kernel {
    // TRLC-LINKS: REQ-TC-781, REQ-TC-783
    /// Passes of the hardware loop for `count` iterations.
    pub fn loops(&self, count: u32) -> u32 {
        count - self.spread - u32::from(self.peel)
    }

    // TRLC-LINKS: REQ-TC-841
    /// The least count a call may have (the loop runs at least one pass).
    pub fn min_count(&self) -> u32 {
        self.spread + 1 + u32::from(self.peel)
    }

    // TRLC-LINKS: REQ-TC-881
    /// The frame word of block `b`'s word 0, when the block is in the frame.
    pub fn frame_block(&self, b: usize) -> Option<u32> {
        self.frame_blocks.iter().find(|x| x.0 == b).map(|x| x.1)
    }

    // TRLC-LINKS: REQ-TC-880
    /// The frame word of context word `w` (`None`: kept in the instance).
    pub fn ctx_frame(&self, w: u32) -> Option<u32> {
        match self.ctx.home(w) {
            Home::Kept(_) => None,
            Home::Call(f) => Some(self.frame_ctx + self.ctx.call_slot(f)),
        }
    }

    // TRLC-LINKS: REQ-TC-882
    /// The instance DM word of context word `w` (`None`: a per-call word of the frame).
    pub fn ctx_inst(&self, w: u32) -> Option<u32> {
        match self.ctx.home(w) {
            Home::Kept(k) => Some(self.inst.kept + k),
            Home::Call(_) => None,
        }
    }

    // TRLC-LINKS: REQ-TC-880, REQ-TC-882
    /// Per-call context word `w` as a DM operand through the frame pointer (`None`: a word
    /// kept in the instance, which needs the instance pointer).
    pub fn ctx_operand(&self, w: u32) -> Option<String> {
        self.ctx_frame(w).map(frame_operand)
    }

    // TRLC-LINKS: REQ-TC-882
    /// The frame word holding the instance pointer.
    pub fn inst_frame(&self) -> u32 {
        self.ctx_frame(CTX_INST).unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-940
    /// The instance DM word holding the elapsed hot-iteration count (`None` when not tracked).
    pub fn elapsed_inst(&self) -> Option<u32> {
        self.ctx.elapsed.and_then(|w| self.ctx_inst(w))
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-939
    /// Whether firing the guard leaves the loop and re-enters at the next iteration.
    pub fn exits_on_fire(&self) -> bool {
        self.exit || self.track != Track::None
    }
}

/// The instance (REQ-TC-882): memory the caller passes per instance for what the kernel
/// keeps from call to call. Its DM part: word 0 the PM part's address (when it has one),
/// the kept context words from word `kept`, the DM blocks; its PM part: the PM blocks.
/// Tables are filled by the caller once per instance (`NAME_setup`), state zeroed once
/// (`NAME_clear`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Inst {
    /// Words of the DM and PM parts.
    pub dm: u32,
    pub pm: u32,
    /// The DM word of the first kept context word.
    pub kept: u32,
    /// Per block: its word 0's offset in its bus's part (`None`: a frame block).
    pub blocks: Vec<Option<u32>>,
}

// TRLC-LINKS: REQ-TC-880
/// Frame word `j` as a DM operand: `I6 - 2 - j` (below the saved frame pointer and the
/// return address, docs/abi.md).
pub(crate) fn frame_operand(j: u32) -> String {
    format!("DM({}, I6)", -2 - i64::from(j))
}

/// Where an argument word arrives (docs/abi.md): words 0..3 in R4, R8, R12, word `j` after
/// them on the caller's stack at `I6 + 1 + (j - 3)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arg {
    Reg(u8),
    Stack(i32),
}

impl Arg {
    // TRLC-LINKS: REQ-TC-799
    /// Argument word `j`.
    pub fn of(j: usize) -> Arg {
        match [4u8, 8, 12].get(j) {
            Some(r) => Arg::Reg(*r),
            None => Arg::Stack(j as i32 - 2),
        }
    }
}

/// A pointer the guard's routine may use: index register `ireg` points `lead` words after
/// the start of region `region`'s place of the iteration at the call; for a stream, the
/// context word `bias` plus the register is the global iteration number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pointer {
    pub region: usize,
    pub ireg: u8,
    pub lead: i64,
    pub bias: Option<u32>,
}

/// The context words.
#[derive(Clone, Debug, Default)]
pub struct CtxMap {
    /// Per stream region: its bias word.
    pub bias: Vec<(usize, u32)>,
    /// Per ring region: its phase word.
    pub phase: Vec<(usize, u32)>,
    /// Per `keepx` store part: its two saved words.
    pub backup: Vec<(usize, u32)>,
    /// Per-call segment length (`seg`, REQ-TC-940).
    pub seg: Option<u32>,
    /// Per-call remaining iterations beyond the current segment (`rem`, REQ-TC-940).
    pub rem: Option<u32>,
    /// Kept instance-DM elapsed hot iterations (`elapsed`, 2 words so SIMD fire stores stay
    /// inside it, REQ-TC-940).
    pub elapsed: Option<u32>,
    /// Kept instance-DM samples left when the kernel leaves on its `leave` word (0 when it
    /// does not leave, REQ-TC-1100).
    pub left: Option<u32>,
    pub words: u32,
}

/// Where a context word lives (REQ-TC-880, REQ-TC-882): state kept from call to call (the
/// iteration base, ring phases) in kept word `k` of the instance, the others (count, loop
/// count, instance pointer, biases, saved `keepx` words) in per-call word `f` of the
/// call's frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Home {
    Kept(u32),
    Call(u32),
}

impl CtxMap {
    // TRLC-LINKS: REQ-TC-880, REQ-TC-940
    /// Whether context word `w` is kept in the instance (iteration base, ring phases, and
    /// the 2-word `elapsed` slot of tracked guards).
    pub fn kept(&self, w: u32) -> bool {
        let tracked = self.elapsed.is_some_and(|e| w == e || w == e + 1) || self.left == Some(w);
        w == CTX_BASE || self.phase.iter().any(|p| p.1 == w) || tracked
    }

    // TRLC-LINKS: REQ-TC-880
    /// Where context word `w` lives.
    pub fn home(&self, w: u32) -> Home {
        let below = (0..w).filter(|x| self.kept(*x)).count() as u32;
        if self.kept(w) {
            Home::Kept(below)
        } else {
            Home::Call(w - below)
        }
    }

    // TRLC-LINKS: REQ-TC-880
    /// The frame word (from the first per-call word) of per-call word `f`: the frame
    /// grows down, so the last word comes first and word `f + 1` is at the next higher
    /// address (a SIMD store of a `keepx` pair writes both of its words).
    pub fn call_slot(&self, f: u32) -> u32 {
        self.call_words() - 1 - f
    }

    // TRLC-LINKS: REQ-TC-880
    /// Kept context words (in the instance).
    pub fn kept_words(&self) -> u32 {
        (0..self.words).filter(|x| self.kept(*x)).count() as u32
    }

    // TRLC-LINKS: REQ-TC-880
    /// Per-call context words (in the frame).
    pub fn call_words(&self) -> u32 {
        self.words - self.kept_words()
    }
}

/// Iteration-count words of the context, and the instance pointer (a per-call word).
pub(crate) const CTX_BASE: u32 = 0;
pub(crate) const CTX_COUNT: u32 = 1;
pub(crate) const CTX_LOOPS: u32 = 2;
pub const CTX_INST: u32 = 3;

/// Resolved placement of a budgeted guard's carried budget word in the instance
/// (REQ-TC-940).
#[derive(Clone, Copy, Debug)]
pub(crate) struct BudgetSlot {
    /// Per-call context word holding iterations left beyond the current segment (`CTX_REM`).
    pub rem: u32,
    /// Bus of the instance block holding the carried budget word.
    pub bus: Bus,
    /// Word offset of the carried budget word in the instance's `bus` part.
    pub off: u32,
}

/// Resolved per-kernel tracking state for a tracked guard (`Track::Elapsed` or
/// `Track::Budget`, REQ-TC-940): exists iff `cx.d.track() != Track::None`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TrackState {
    /// Per-call context word holding the current segment length (`CTX_SEG`).
    pub seg: u32,
    /// Instance DM word offset holding the 2-word `elapsed` slot (`k[elapsed]`).
    pub elapsed_dm: u32,
    /// Dedicated index register holding the DM instance pointer across the kernel.
    pub reg: u8,
    /// Two data registers outside the guard's `keep` set used in fire stubs before `CALL`.
    pub fire_regs: [u8; 2],
    /// Budget-specific word and instance placement (`Some` iff `cx.d.budget().is_some()`).
    pub budget: Option<BudgetSlot>,
    /// The `leave` word (bus, instance offset) and the instance DM word of `left`
    /// (`Some` iff `cx.d.leave().is_some()`, REQ-TC-1100).
    pub leave: Option<LeaveSlot>,
}

/// A `leave` guard's word (bus, instance offset) and the instance DM word of `left`
/// (REQ-TC-1100).
pub(crate) type LeaveSlot = ((Bus, u32), u32);

/// The emitter's state.
pub(crate) struct Em<'a> {
    pub cx: &'a Ctx<'a>,
    pub s: &'a Schedule,
    pub l: Layout,
    pub a: Addressing,
    pub ctx: CtxMap,
    /// Parts at each body position.
    pub at_q: Vec<Vec<usize>>,
    /// DAG register of the one-word stores of `junky` patches (`None`: SISD stores).
    pub scratch: Option<String>,
    /// DAG registers of the lane stores through an index register of DAG1 (`[0]`) and DAG2
    /// (`[1]`), each of the other DAG (`None`: SISD stores).
    pub lane_scratch: [Option<String>; 2],
    /// DAG registers the broadcasts through a scratch register load, for accesses through
    /// an index register of DAG1 (`[0]`) and DAG2 (`[1]`), each of the other DAG.
    pub via_scratch: [Option<String>; 2],
    /// Where the instructions being emitted run (an exit guard branches by it).
    pub site: Site,
    /// The first and last stage of the passes ([`Em::spread`]).
    pub stages: (i64, i64),
    /// In straight-line passes: where each chain points, as a word address of the frame
    /// (`emit_ptr`); `None` in the loop.
    pub ptr: Option<Vec<i64>>,
    /// The fire codes the guards emitted so far branch to (exit guards), in order of use.
    pub stubs: Vec<crate::emit_exit::Left>,
    /// Frame words of the register save areas (the per-call context words follow).
    pub frame_save: u32,
    /// Scratch blocks in the frame, after the context words: (block, frame word of word 0).
    pub frame_blocks: Vec<(usize, u32)>,
    /// The instance's layout.
    pub inst: Inst,
    /// Per block the chain set up first over it, whose B register the others copy.
    pub based: Vec<(usize, u8)>,
    /// Index registers holding the instance's DM and PM part at the code being emitted.
    pub inst_regs: [Option<u8>; 2],
    /// Resolved tracking state when the guard tracks elapsed / budget (`None` otherwise,
    /// REQ-TC-940).
    pub track: Option<TrackState>,
    pub lines: Vec<String>,
}

/// The part of the code an instruction is emitted in (docs/design/ksyn.md 3.6), with
/// what an exit guard there needs to count the iterations left after the fired one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Site {
    /// Prologue pass `j` of a looped entry.
    Pro(i64),
    /// The hardware loop.
    Body,
    /// Epilogue pass `j` (the peeled last body: -1).
    Epi(i64),
    /// Pass `b` of an entry of `m` iterations without the loop (exit guards).
    Few(i64, i64),
    /// One-iteration forced-fire body of a budgeted `guard call` (REQ-TC-940).
    Forced,
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-784, REQ-TC-940
/// Emit the kernel `cx` scheduled as `s`.
pub fn emit(cx: &Ctx, s: &Schedule) -> Result<Kernel, String> {
    if let Some(p) = s.parts.iter().find(|p| p.t < 0) {
        return Err(format!("time {} before the iteration's start", p.t));
    }
    let l = layout(cx, s);
    let a = addressing(cx, s, &l)?;
    let mut e = Em::new((cx, s), l, a)?;
    e.function()?;
    let asm = format!("{}{}", e.data(), e.lines.join("\n") + "\n");
    let (live, keep) = e.call_regs().unwrap_or_default();
    let (rs, us) = e.saved();
    let i_saved = us
        .iter()
        .filter_map(|u| u.strip_prefix('I')?.parse::<u8>().ok())
        .fold(0u16, |m, i| m | 1 << i);
    Ok(Kernel {
        live,
        saves: [rs.iter().fold(0u16, |m, r| m | 1 << r), i_saved],
        keep,
        asm,
        setup_c: e.setup_c(),
        setup: e.setup_words(),
        contract: e.contract(),
        peel: e.peel(),
        streams: e.streams().len(),
        ctx: e.ctx.clone(),
        inst: e.inst.clone(),
        pointers: e.pointers(),
        exit: cx.d.exit_guard(),
        track: cx.d.track(),
        track_i: e.track.map(|t| t.reg),
        left: e.track.and_then(|t| t.leave).map(|l| l.1),
        tf: e.tf_used(),
        spread: (e.stages.1 - e.stages.0) as u32,
        frame: e.frame_words(),
        frame_ctx: e.frame_save,
        frame_blocks: e.frame_blocks.clone(),
        layout: e.l,
        addressing: e.a,
    })
}

impl<'a> Em<'a> {
    // TRLC-LINKS: REQ-TC-781, REQ-TC-940
    fn new((cx, s): (&'a Ctx<'a>, &'a Schedule), l: Layout, a: Addressing) -> Result<Self, String> {
        let mut at_q = vec![Vec::new(); s.ii as usize];
        for (k, p) in s.parts.iter().enumerate() {
            at_q[body_pos(p.t, s.ii, s.rotation) as usize].push(k);
        }
        let mut e = Em {
            cx,
            s,
            l,
            a,
            ctx: CtxMap::default(),
            at_q,
            scratch: None,
            lane_scratch: [None, None],
            via_scratch: [None, None],
            site: Site::Pro(0),
            stages: spread(s),
            ptr: None,
            stubs: Vec::new(),
            frame_save: 0,
            frame_blocks: Vec::new(),
            inst: Inst::default(),
            based: Vec::new(),
            inst_regs: [None, None],
            track: None,
            lines: Vec::new(),
        };
        e.ctx = e.ctx_map();
        e.inst = e.inst_layout();
        e.scratch = e.pick_scratch();
        e.lane_scratch = e.pick_lane_scratch();
        e.via_scratch = e.pick_via_scratch()?;
        e.track = e.build_track_state()?;
        Ok(e)
    }

    // TRLC-LINKS: REQ-TC-940
    /// Allocates the tracked-guard context words (`seg`, optional `rem`, and 2-word kept
    /// `elapsed` slot) in `m`.
    fn add_track_ctx(&self, m: &mut CtxMap) {
        let d = self.cx.d;
        if d.track() == Track::None {
            return;
        }
        m.seg = Some(m.words);
        m.words += 1;
        if d.budget().is_some() {
            m.rem = Some(m.words);
            m.words += 1;
        }
        m.elapsed = Some(m.words);
        m.words += 2;
        if d.leave().is_some() {
            m.left = Some(m.words);
            m.words += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-940
    /// The context block's words.
    fn ctx_map(&self) -> CtxMap {
        let d = self.cx.d;
        let mut m = CtxMap {
            words: CTX_INST + 1,
            ..CtxMap::default()
        };
        for (r, reg) in d.regions.iter().enumerate() {
            let list = match reg.kind {
                // a circular stream's pointer wraps: no iteration number from it
                RegionKind::Stream { circ: false, .. } => &mut m.bias,
                RegionKind::Ring { .. } => &mut m.phase,
                _ => continue,
            };
            list.push((r, m.words));
            m.words += 1;
        }
        for k in self.keepx_parts() {
            m.backup.push((k, m.words));
            m.words += 2;
        }
        self.add_track_ctx(&mut m);
        m
    }

    // TRLC-LINKS: REQ-TC-781
    /// Store parts whose op has flag `keepx`.
    pub(crate) fn keepx_parts(&self) -> Vec<usize> {
        self.store_parts(|k| matches!(k, Kind::Store { keep_x: true, .. }))
    }

    // TRLC-LINKS: REQ-TC-781
    /// Store parts whose op has flag `junky`.
    pub(crate) fn junky_parts(&self) -> Vec<usize> {
        self.store_parts(|k| matches!(k, Kind::Store { junk_y: true, .. }))
    }

    // TRLC-LINKS: REQ-TC-821
    /// The store parts (not the transfers) of lane stores through a scratch register (not
    /// the conditional ones, [`crate::sched::Schedule::tf_store`]).
    pub(crate) fn lane_parts(&self) -> Vec<usize> {
        self.store_parts(|k| matches!(k, Kind::Store { lane: Some(_), .. }))
            .into_iter()
            .filter(|&p| self.s.parts[p].kind != PartKind::Move)
            .filter(|&p| !self.s.tf_store(self.cx, p))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-902
    /// Whether the kernel stores lanes conditionally on BTF (set in PEx only at the entry
    /// and by its routine's return).
    pub(crate) fn tf_used(&self) -> bool {
        (0..self.s.parts.len()).any(|p| self.s.tf_store(self.cx, p))
    }

    // TRLC-LINKS: REQ-TC-781
    fn store_parts(&self, f: impl Fn(&Kind) -> bool) -> Vec<usize> {
        (0..self.s.parts.len())
            .filter(|&k| f(&self.cx.g.ops[self.s.parts[k].op].kind))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether the last iteration needs patches (and so its own emitted body).
    pub(crate) fn peel(&self) -> bool {
        !self.keepx_parts().is_empty() || !self.junky_parts().is_empty()
    }

    // TRLC-LINKS: REQ-TC-781
    /// A DAG register for the one-word stores of `junky` patches and lane stores: an index
    /// register no chain uses, else a modify register no access (nor a gather) uses (a
    /// single-word transfer in SIMD, unlike the paired system registers), of the other DAG
    /// than the stores' index registers. `None`: the stores run in SISD.
    fn pick_scratch(&self) -> Option<String> {
        if self.junky_parts().is_empty() {
            return None;
        }
        let dags: Vec<bool> = self.store_dags(&self.junky_parts());
        self.free_dag(&dags, &[])
    }

    // TRLC-LINKS: REQ-TC-821
    /// The lane stores' scratch DAG registers (see `lane_scratch`), apart from the `junky`
    /// patches' one.
    fn pick_lane_scratch(&self) -> [Option<String>; 2] {
        let dags = self.store_dags(&self.lane_parts());
        let mut taken: Vec<String> = self.scratch.iter().cloned().collect();
        [false, true].map(|d| {
            let r = dags.contains(&d).then(|| self.free_dag(&[d], &taken))??;
            taken.push(r.clone());
            Some(r)
        })
    }

    // TRLC-LINKS: REQ-TC-842
    /// The scratch DAG registers of broadcasts through one (see `via_scratch`), apart
    /// from the patches' and lane stores' ones; `Err` when a DAG has none left.
    fn pick_via_scratch(&self) -> Result<[Option<String>; 2], String> {
        let parts: Vec<usize> = (0..self.s.parts.len())
            .filter(|&p| self.s.parts[p].kind != PartKind::Move)
            .filter(|&p| {
                matches!(
                    self.cx.g.ops[self.s.parts[p].op].kind,
                    Kind::Load { via: true, .. }
                )
            })
            .collect();
        let dags = self.store_dags(&parts);
        let mut taken: Vec<String> = self.scratch.iter().cloned().collect();
        taken.extend(self.lane_scratch.iter().flatten().cloned());
        let mut out = [None, None];
        for d in [false, true] {
            if dags.contains(&d) {
                let r = self
                    .free_dag(&[d], &taken)
                    .ok_or("out of index registers (broadcast scratch)")?;
                taken.push(r.clone());
                out[usize::from(d)] = Some(r);
            }
        }
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-940
    /// Resolves all context words, instance offsets, and scratch registers for a tracked
    /// guard (`Ok(None)` when `cx.d.track() == Track::None`).
    fn build_track_state(&self) -> Result<Option<TrackState>, String> {
        if self.cx.d.track() == Track::None {
            return Ok(None);
        }
        let seg = self.ctx.seg.ok_or("tracked guard missing seg word")?;
        let elapsed = self
            .ctx
            .elapsed
            .ok_or("tracked guard missing elapsed word")?;
        let elapsed_dm = match self.ctx.home(elapsed) {
            Home::Kept(k) => self.inst.kept + k,
            Home::Call(_) => return Err("tracked elapsed word is not kept in the instance".into()),
        };
        let reg = self.pick_track_i()?;
        let fire_regs = self.pick_fire_regs()?;
        let budget = match self.cx.d.budget() {
            Some(obj) => {
                let rem = self.ctx.rem.ok_or("budgeted guard missing rem word")?;
                let (bus, blk, word) = self.l.any(obj).ok_or("budget object not placed")?;
                let blk_off = self.inst.blocks[blk].ok_or("budget object not in instance")?;
                Some(BudgetSlot {
                    rem,
                    bus,
                    off: blk_off + word,
                })
            }
            None => None,
        };
        Ok(Some(TrackState {
            seg,
            elapsed_dm,
            reg,
            fire_regs,
            budget,
            leave: self.leave_slot()?,
        }))
    }

    // TRLC-LINKS: REQ-TC-1100
    /// The `leave` word's bus and instance offset, and the instance DM word of `left`.
    fn leave_slot(&self) -> Result<Option<LeaveSlot>, String> {
        let Some(obj) = self.cx.d.leave() else {
            return Ok(None);
        };
        let w = self.ctx.left.ok_or("leave guard missing left word")?;
        let Home::Kept(k) = self.ctx.home(w) else {
            return Err("left word is not kept in the instance".into());
        };
        let (bus, blk, word) = self.l.any(obj).ok_or("leave object not placed")?;
        let blk_off = self.inst.blocks[blk].ok_or("leave object not in instance")?;
        Ok(Some(((bus, blk_off + word), self.inst.kept + k)))
    }

    // TRLC-LINKS: REQ-TC-940
    /// An index register held live across tracked kernels for the DM instance pointer
    /// (`elapsed` stores and `budget` loads): not used by any chain or scratch register,
    /// preferring callee-saved DAG2 registers so the entry loads it from `I6` in one
    /// instruction and guard shims need not save it per fire.
    fn pick_track_i(&self) -> Result<u8, String> {
        let mut busy: Vec<u8> = self.a.chains.iter().map(|c| c.ireg).collect();
        let scratch = (self.scratch.iter())
            .chain(self.lane_scratch.iter().flatten())
            .chain(self.via_scratch.iter().flatten());
        busy.extend(scratch.filter_map(|u| u.strip_prefix('I')?.parse::<u8>().ok()));
        let pool = [14u8, 15, 8, 10, 11, 9, 0, 2, 3, 5, 1, 12, 13, 4];
        pool.into_iter()
            .find(|r| !busy.contains(r))
            .ok_or_else(|| "out of index registers (tracked instance pointer)".into())
    }

    // TRLC-LINKS: REQ-TC-940
    /// Two data registers outside the guard's `keep` set used in fire stubs before calling
    /// the routine to compute `elapsed`: caller-saved first, else callee-saved (saved in
    /// the frame by `data_regs`).
    fn pick_fire_regs(&self) -> Result<[u8; 2], String> {
        let keep = self.guard_part().map_or(0u16, |g| {
            self.s.parts[g]
                .srcs
                .iter()
                .skip(1)
                .fold(0u16, |m, r| m | 1 << r)
        });
        let pool = [0u8, 1, 2, 4, 8, 12, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15];
        let mut free = pool.into_iter().filter(|r| keep >> r & 1 == 0);
        let a = free.next().ok_or("out of data registers (elapsed)")?;
        let b = free.next().ok_or("out of data registers (elapsed)")?;
        Ok([a, b])
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether the index register of each store part of `parts` is of DAG2.
    fn store_dags(&self, parts: &[usize]) -> Vec<bool> {
        parts
            .iter()
            .filter_map(|&p| self.index_reg(p))
            .map(|i| i >= 8)
            .collect()
    }

    // TRLC-LINKS: REQ-TC-781
    /// The index register memory part `p` addresses through.
    pub(crate) fn index_reg(&self, p: usize) -> Option<u8> {
        let post = self.a.ptr[p].or(self.a.post[p].map(|(i, _)| (i, 0)));
        post.map(|(i, _)| i).or(self.a.off[p].map(|(i, _)| i))
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-821
    /// A DAG register outside `taken` and of no DAG of `dags` (a DAG register cannot be
    /// stored through an index register of its own DAG): an index register no chain uses,
    /// else a modify register no access (nor a gather) uses.
    fn free_dag(&self, dags: &[bool], taken: &[String]) -> Option<String> {
        let other = |r: &u8| !dags.contains(&(*r >= 8));
        let used_i: Vec<u8> = self.a.chains.iter().map(|c| c.ireg).collect();
        let mut used_m: Vec<u8> = self.a.mloads.iter().map(|m| m.0).collect();
        used_m.push(crate::addr::GATHER_M);
        let free_i = [4u8, 12, 13, 0, 2, 3, 5, 8, 10, 11, 14, 15]
            .into_iter()
            .filter(other)
            .filter(|r| !used_i.contains(r))
            .map(|r| format!("I{r}"));
        let free_m = [4u8, 12, 0, 1, 2, 3, 8, 9, 10, 11]
            .into_iter()
            .filter(other)
            .filter(|r| !used_m.contains(r))
            .map(|r| format!("M{r}"));
        free_i.chain(free_m).find(|r| !taken.contains(r))
    }

    // TRLC-LINKS: REQ-TC-781
    pub(crate) fn push(&mut self, l: impl Into<String>) {
        self.lines.push(format!("    {};", l.into()));
    }

    // TRLC-LINKS: REQ-TC-880, REQ-TC-881
    /// Words of the call's frame: saves, per-call context words, scratch blocks.
    pub(crate) fn frame_words(&self) -> u32 {
        let blocks: u32 = self
            .frame_blocks
            .iter()
            .map(|(b, _)| self.l.blocks[*b].words)
            .sum();
        self.frame_save + self.ctx.call_words() + blocks
    }

    // TRLC-LINKS: REQ-TC-881
    /// Place the scratch blocks in the frame after the per-call context words.
    pub(crate) fn place_frame_blocks(&mut self) {
        let mut j = self.frame_save + self.ctx.call_words();
        let d = self.cx.d;
        for (b, blk) in self.l.blocks.iter().enumerate() {
            if d.regions[blk.region].kind == RegionKind::Scratch {
                self.frame_blocks.push((b, j + blk.words - 1));
                j += blk.words;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-881
    /// The frame word of block `b`'s word 0, when the block is in the frame.
    pub(crate) fn frame_block(&self, b: usize) -> Option<u32> {
        self.frame_blocks.iter().find(|x| x.0 == b).map(|x| x.1)
    }

    // TRLC-LINKS: REQ-TC-882
    /// The instance's layout: in its DM part the PM part's address (when there are PM
    /// blocks), the kept context words, the DM blocks; in its PM part the PM blocks.
    fn inst_layout(&self) -> Inst {
        let blocks = &self.l.blocks;
        let scratch = |b: usize| self.cx.d.regions[blocks[b].region].kind == RegionKind::Scratch;
        let has_pm = (0..blocks.len()).any(|b| !scratch(b) && blocks[b].bus == Bus::Pm);
        let kept = u32::from(has_pm);
        let mut at = [kept + self.ctx.kept_words(), 0];
        let mut out = Vec::new();
        for (b, blk) in blocks.iter().enumerate() {
            if scratch(b) {
                out.push(None);
                continue;
            }
            let part = &mut at[usize::from(blk.bus == Bus::Pm)];
            out.push(Some(*part));
            *part += blk.words;
        }
        Inst {
            dm: at[0],
            pm: at[1],
            kept,
            blocks: out,
        }
    }

    // TRLC-LINKS: REQ-TC-880
    /// A per-call context word as a DM operand through the frame pointer (a kept word: its
    /// instance word, through the instance register of the code being emitted).
    pub(crate) fn ctx_word(&self, w: u32) -> String {
        match self.ctx.home(w) {
            Home::Kept(k) => {
                let i = self.inst_regs[0].expect("the instance pointer in an index register");
                crate::emit_frame::dag_operand(self.inst.kept + k, i)
            }
            Home::Call(f) => frame_operand(self.frame_save + self.ctx.call_slot(f)),
        }
    }

    // TRLC-LINKS: REQ-TC-799, REQ-TC-882
    /// Where the argument of stream region `r` arrives (after the instance pointer, streams
    /// in declaration order).
    pub(crate) fn stream_arg(&self, r: usize) -> Arg {
        Arg::of(1 + self.streams().iter().position(|x| *x == r).unwrap_or(0))
    }

    // TRLC-LINKS: REQ-TC-781
    /// The stream regions, in declaration order.
    pub(crate) fn streams(&self) -> Vec<usize> {
        let d = self.cx.d;
        (0..d.regions.len())
            .filter(|&r| matches!(d.regions[r].kind, RegionKind::Stream { .. }))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-799
    /// Where the count argument arrives (after the instance and stream pointers).
    pub(crate) fn count_arg(&self) -> Arg {
        Arg::of(1 + self.streams().len())
    }

    // TRLC-LINKS: REQ-TC-781
    /// The chains of a place.
    pub(crate) fn chains_of(&self, p: Place) -> Vec<&Chain> {
        self.a.chains.iter().filter(|c| c.place == p).collect()
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-841
    /// The stage of part `k` ([`stage_of`]): pass `b` runs it for iteration `b - stage`
    /// (-1: the body's next iteration, 0: its own, 1: the one before).
    pub(crate) fn sigma(&self, k: usize) -> i64 {
        stage_of(self.s.parts[k].t, self.s.ii, self.s.rotation)
    }

    // TRLC-LINKS: REQ-TC-841
    /// The body position of part `k`.
    pub(crate) fn q_of(&self, k: usize) -> i32 {
        body_pos(self.s.parts[k].t, self.s.ii, self.s.rotation)
    }

    // TRLC-LINKS: REQ-TC-841
    /// The prologue (and epilogue) passes: the stages an iteration spans, less one.
    pub(crate) fn spread_d(&self) -> i64 {
        self.stages.1 - self.stages.0
    }

    // TRLC-LINKS: REQ-TC-781
    /// Data registers holding a value across schedule time `b` in some iteration, and the
    /// pins: written before `b` and read after it (`at_or_after`: or at it).
    pub(crate) fn live_at(&self, b: i32, at_or_after: bool) -> u16 {
        let ii = self.s.ii;
        let mut live = self.cx.pinned;
        for (vi, v) in self
            .s
            .vis
            .iter()
            .enumerate()
            .filter(|(_, v)| v.w > -1_000_000)
        {
            let e = self.last_read(vi).unwrap_or(v.w);
            let end = if at_or_after { e + 1 } else { e };
            let n = 1 + i32::try_from(self.spread_d()).unwrap_or(1);
            let spans = (-n..=n).any(|m| (v.w + 1..end).contains(&(b + m * ii)));
            if spans {
                live |= 1 << v.reg;
            }
        }
        live
    }

    // TRLC-LINKS: REQ-TC-781
    /// The last schedule time instance `vi` is read.
    fn last_read(&self, vi: usize) -> Option<i32> {
        self.s
            .parts
            .iter()
            .filter(|p| p.vsrc.contains(&vi))
            .map(|p| p.t)
            .max()
    }

    // TRLC-LINKS: REQ-TC-781
    /// The memory part's object.
    pub(crate) fn obj_of(&self, k: usize) -> Option<usize> {
        match self.cx.g.ops[self.s.parts[k].op].kind {
            Kind::Load { obj, .. } | Kind::Store { obj, .. } => Some(obj),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// The once statements that access stream `r`.
    pub(crate) fn once_uses_stream(&self, r: usize) -> bool {
        let d = self.cx.d;
        d.once.iter().any(|s| match s {
            Stmt::Load { obj, .. } | Stmt::Store { obj, .. } => d.objs[*obj].region == r,
            _ => false,
        })
    }

    // TRLC-LINKS: REQ-TC-781
    /// The bus of part `k` (memory parts).
    pub(crate) fn bus_of(&self, k: usize) -> Option<Bus> {
        match self.s.parts[k].kind {
            PartKind::Mem(b) => Some(b),
            _ => None,
        }
    }
}

// TRLC-LINKS: REQ-TC-841
/// The first and last stage of schedule `s`'s passes: the stage of time 0 (the iteration's
/// start), and the last part's, at least one more (so the loop has a prologue and an
/// epilogue pass, as the one-stage emission always had).
pub(crate) fn spread(s: &Schedule) -> (i64, i64) {
    let lo = stage_of(0, s.ii, s.rotation);
    let hi = s
        .parts
        .iter()
        .map(|p| stage_of(p.t, s.ii, s.rotation))
        .max()
        .unwrap_or(lo);
    (lo, hi.max(lo + 1))
}
