// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The function around an emitted loop (docs/design/ksyn.md section 2, `emit`): the C ABI
//! frame (docs/abi.md: callee-saved registers, constant modify registers, L registers 0 at
//! the boundary, return through the frame), the instance (REQ-TC-882), index register setup,
//! mode bits and pins, and the exit.

use crate::addr::Place;
use crate::desc::RegionKind;
use crate::emit::{Arg, Em, CTX_BASE, CTX_COUNT, CTX_INST, CTX_LOOPS};
use crate::mrt::Bus;

/// The setup steps of the block chains, in waves (`Em::block_waves`).
type Waves = [Vec<String>; 6];

/// The data registers holding the instance's DM part (the argument) and its PM part while
/// the entry sets the chains up.
const INST_R: u8 = 4;
const INST_PM_R: u8 = 1;

/// Callee-saved data registers (docs/abi.md).
const SAVED_R: [u8; 10] = [3, 5, 6, 7, 9, 10, 11, 13, 14, 15];
/// Callee-saved index and modify registers (docs/abi.md).
const SAVED_U: [&str; 19] = [
    "I0", "I1", "I2", "I3", "I5", "I8", "I9", "I10", "I11", "I14", "I15", "M0", "M1", "M2", "M3",
    "M8", "M9", "M10", "M11",
];
/// MODE1 bits: PEYEN (SIMD), BDCST9, BDCST1 (PGR A-3).
pub(crate) const PEYEN: u32 = 0x20_0000;
/// ASTAT's bit test flag (PGR A-2), the condition TF.
pub const BTF: u32 = 0x4_0000;
const BDCST9: u32 = 0x40_0000;
const BDCST1: u32 = 0x80_0000;

impl Em<'_> {
    // TRLC-LINKS: REQ-TC-781, REQ-TC-940
    /// The function `_NAME`.
    pub(crate) fn function(&mut self) -> Result<(), String> {
        let name = self.cx.d.name.clone();
        self.lines.push(".section .text".into());
        self.lines.push(format!(".global _{name}"));
        self.lines.push(format!("_{name}:"));
        let (rs, us) = self.saved();
        let (dm, pm) = save_words(&rs, &us);
        self.frame_save = dm + pm;
        self.place_frame_blocks();
        self.save(&rs, &us);
        self.entry()?;
        self.pins();
        self.emit_once()?;
        self.start_pointers();
        if let Some(tr) = self.track {
            self.dispatch_entry(tr);
        } else {
            self.loop_count();
        }
        self.exit_label("enter");
        self.set_btf();
        self.set_mode(true);
        self.pins();
        self.emit_loop();
        if let Some(b) = self.track.and_then(|t| t.budget) {
            self.exit_label("seg_end");
            self.set_mode(false);
            self.push(format!("R0 = {}", self.ctx_word(b.rem)));
            self.push("R0 = PASS R0");
            self.push(format!("IF GT JUMP {}", self.label("forced_seg")));
            self.exit_label("done");
        } else {
            self.exit_label("done");
            self.set_mode(false);
        }
        self.exit_inst();
        self.restore_keepx();
        self.exit_state();
        self.restore(&rs, &us);
        if let Some(tr) = self.track {
            self.push(format!("R0 = {}", self.ctx_word(tr.seg)));
        }
        self.ret();
        self.exit_code();
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-940
    /// The callee-saved data registers and DAG registers the kernel writes.
    pub(crate) fn saved(&self) -> (Vec<u8>, Vec<String>) {
        let used = self.data_regs();
        let rs = SAVED_R.into_iter().filter(|r| used >> r & 1 != 0).collect();
        let mut dag: Vec<String> = self
            .a
            .chains
            .iter()
            .map(|c| format!("I{}", c.ireg))
            .collect();
        dag.extend(self.a.mloads.iter().map(|m| format!("M{}", m.0)));
        dag.extend(self.scratch.clone());
        dag.extend(self.lane_scratch.iter().flatten().cloned());
        dag.extend(self.via_scratch.iter().flatten().cloned());
        if let Some(tr) = self.track {
            dag.push(format!("I{}", tr.reg));
        }
        let us = SAVED_U
            .into_iter()
            .filter(|u| dag.iter().any(|x| x == u))
            .map(str::to_string)
            .collect();
        (rs, us)
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-940
    /// The data registers the kernel writes (pins, once statements, parts, and tracked
    /// fire-stub scratch registers).
    fn data_regs(&self) -> u16 {
        let mut used = self.cx.pinned | self.once_regs();
        for p in &self.s.parts {
            used |= p.dsts.iter().fold(0u16, |m, r| m | 1 << r);
        }
        if let Some(tr) = self.track {
            used |= (1 << tr.fire_regs[0]) | (1 << tr.fire_regs[1]);
        }
        used
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-841
    /// Whether the kernel may write data register `r` without saving it more: a
    /// caller-saved register, or one it writes (and so saves) anyway.
    pub(crate) fn writable(&self, r: u8) -> bool {
        !SAVED_R.contains(&r) || self.data_regs() >> r & 1 != 0
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-880
    /// Save registers into the call's frame, each at its own word through the frame
    /// pointer (no index register written just before its use): data and DAG2 registers
    /// through DM (`DM(-2-j, I6)`), then DAG1 registers through PM (`PM(-2-j, I12)`,
    /// `I12 = I6` first). The frame (save words, then the per-call context words) is
    /// reserved below the stack pointer first, so an interrupt pushes below it.
    fn save(&mut self, rs: &[u8], us: &[String]) {
        let words = self.frame_words();
        let pm = save_words(rs, us).1 > 0;
        if pm {
            self.push("I12 = I6");
        }
        self.push(format!("MODIFY(I7, {})", -i64::from(words)));
        self.frame_moves((rs, us), (true, !pm));
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-880
    /// Restore what [`Em::save`] saved (the return's RFRAME frees the frame).
    fn restore(&mut self, rs: &[u8], us: &[String]) {
        self.frame_moves((rs, us), (false, true));
    }

    // TRLC-LINKS: REQ-TC-880
    /// The save (`store`) or restore moves (`set`: set I12 for the PM moves first).
    fn frame_moves(&mut self, (rs, us): (&[u8], &[String]), (store, set): (bool, bool)) {
        if set && save_words(rs, us).1 > 0 {
            self.push("I12 = I6");
        }
        for line in save_lines(rs, us, store) {
            self.push(line);
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Return to the caller (docs/abi.md frames).
    fn ret(&mut self) {
        self.push("I12 = DM(M7, I6)");
        self.push("JUMP (M14, I12) (DB)");
        self.push("NOP");
        self.push("RFRAME");
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-799, REQ-TC-882
    /// Count, instance pointer, stream pointers and the guard's stream biases, ring and
    /// block chains from the instance.
    fn entry(&mut self) -> Result<(), String> {
        let cnt = self.arg_in(self.count_arg(), 2);
        self.push(format!("{} = R{cnt}", self.ctx_word(CTX_COUNT)));
        self.push(format!("{} = R{INST_R}", self.ctx_word(CTX_INST)));
        self.entry_inst()?;
        for r in self.streams() {
            self.stream_entry(r, cnt)?;
        }
        if self.inst.pm > 0 {
            let i = self.inst_regs[0].ok_or("no instance register")?;
            self.push(format!("R{INST_PM_R} = {}", dag_operand(0, i)));
        }
        self.ring_entry();
        for &(i, v) in &self.a.mloads.clone() {
            self.push(format!("M{i} = {v}"));
        }
        self.block_waves();
        self.inst_regs = [None, None];
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-882
    /// At the entry, when it reads instance words (the iteration base for a stream bias,
    /// ring phases, the PM part's address): the instance pointer in an index register of
    /// DAG1 that no stream or ring chain uses (they are set up while it is read).
    fn entry_inst(&mut self) -> Result<(), String> {
        let bias = self
            .streams()
            .iter()
            .any(|&r| self.bias_word(r).is_some() && self.guard_lead(Place::Stream(r)).is_some());
        if !bias && self.ctx.phase.is_empty() && self.inst.pm == 0 {
            return Ok(());
        }
        let busy: Vec<u8> = (self.a.chains.iter())
            .filter(|c| !matches!(c.place, Place::Block(b) if !self.ring_block(b)))
            .map(|c| c.ireg)
            .collect();
        let i = (self.spare_i(&busy).first().copied())
            .ok_or("out of index registers (the instance at the entry)")?;
        self.push(format!("I{i} = R{INST_R}"));
        self.inst_regs[0] = Some(i);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-882
    /// Whether block `b` holds a ring.
    pub(crate) fn ring_block(&self, b: usize) -> bool {
        matches!(
            self.cx.d.regions[self.l.blocks[b].region].kind,
            RegionKind::Ring { .. }
        )
    }

    // TRLC-LINKS: REQ-TC-882
    /// After the loop (only the ring chains still read): the instance pointer from its
    /// frame word into an index register, and the PM part's address into another (of the
    /// other DAG when there is one, PGR 9-13) when there are PM blocks, neither a ring
    /// chain's. R0 is free (the exit's state code writes it next).
    fn exit_inst(&mut self) {
        let rings: Vec<u8> = (self.a.chains.iter())
            .filter(|c| matches!(c.place, Place::Block(b) if self.ring_block(b)))
            .map(|c| c.ireg)
            .collect();
        let spare = self.spare_i(&rings);
        let dm = spare.first().copied();
        let pm = dm
            .and_then(|i| other_dag(&spare[1..], i).or(spare.get(1).copied()))
            .filter(|_| self.inst.pm > 0);
        if let Some(i) = dm {
            let word = self.ctx_word(CTX_INST);
            // R0 is free: these loads always succeed
            let _ = self.load_i(i, (&word, 6), (&spare[1..], Some(0)));
            if let Some(j) = pm {
                let _ = self.load_i(j, (&dag_operand(0, i), i), (&spare[1..], Some(0)));
            }
        }
        self.inst_regs = [dm, pm];
    }

    // TRLC-LINKS: REQ-TC-882
    /// Word `w` of block `b` on `bus` as an operand through the instance registers of the
    /// code being emitted (on the bus of the register's DAG: memory is one address space).
    pub(crate) fn inst_operand(&self, bus: Bus, b: usize, w: u32) -> Option<String> {
        let i = self.inst_regs[usize::from(bus == Bus::Pm)]?;
        let at = self.inst.blocks[b]? + w;
        Some(dag_operand(at, i))
    }

    // TRLC-LINKS: REQ-TC-882
    /// Index registers the code may write for the instance pointer, apart from `busy`:
    /// the caller-saved I4, I12, I13, then those the function saves anyway (its chains'
    /// and scratch registers).
    pub(crate) fn spare_i(&self, busy: &[u8]) -> Vec<u8> {
        let saved = self.saved().1;
        let saved = saved
            .iter()
            .filter_map(|u| u.strip_prefix('I')?.parse::<u8>().ok());
        let mut out: Vec<u8> = Vec::new();
        for i in [4u8, 12, 13].into_iter().chain(saved) {
            if !busy.contains(&i) && !out.contains(&i) {
                out.push(i);
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-882, REQ-TC-910
    /// Word `w` of block `b` on `bus` as an operand for straight-line code with every chain
    /// set: through a chain over the block on that bus whose word is known (`at`: chain to
    /// the word it points at), else through instance registers loaded from the frame into
    /// index registers no chain nor scratch use (through data register `free` if it must,
    /// PGR 9-13). `None`: no register is left.
    pub(crate) fn block_operand(
        &mut self,
        (bus, b, w): (Bus, usize, u32),
        at: &dyn Fn(&Em, usize) -> Option<i64>,
        free: Option<u8>,
    ) -> Option<String> {
        let known = (0..self.a.chains.len()).find_map(|c| {
            let ch = &self.a.chains[c];
            if ch.place != Place::Block(b) || ch.bus != bus || self.frame_block(b).is_some() {
                return None;
            }
            let p = at(self, c)?;
            let p = match ch.len {
                Some(n) if n > 0 => ch.base + (p - ch.base).rem_euclid(n),
                _ => p,
            };
            Some(format!(
                "{}({}, I{})",
                crate::text::bus_name(bus),
                i64::from(w) - p,
                ch.ireg
            ))
        });
        if known.is_some() {
            return known;
        }
        self.load_inst(bus, free)?;
        self.inst_operand(bus, b, w)
    }

    // TRLC-LINKS: REQ-TC-882, REQ-TC-888, REQ-TC-940
    /// Load the instance registers for `bus` (unless loaded) into index registers no chain
    /// nor scratch use (see [`Em::load_i`] for `free`).
    fn load_inst(&mut self, bus: Bus, free: Option<u8>) -> Option<()> {
        let pm = bus == Bus::Pm;
        if self.inst_regs[usize::from(pm)].is_some() {
            return Some(());
        }
        let mut busy: Vec<u8> = self.a.chains.iter().map(|c| c.ireg).collect();
        let scratch = (self.scratch.iter())
            .chain(self.lane_scratch.iter().flatten())
            .chain(self.via_scratch.iter().flatten());
        busy.extend(scratch.filter_map(|u| u.strip_prefix('I')?.parse::<u8>().ok()));
        busy.extend(self.inst_regs.iter().flatten());
        busy.extend(self.track.map(|t| t.reg));
        if self.inst_regs[0].is_none() {
            let spare = self.spare_i(&busy);
            let i = *spare.first()?;
            let word = self.ctx_word(CTX_INST);
            self.load_i(i, (&word, 6), (&spare[1..], free))?;
            self.inst_regs[0] = Some(i);
            busy.push(i);
        }
        if pm {
            let i = self.inst_regs[0]?;
            let spare = self.spare_i(&busy);
            let j = other_dag(&spare, i).or(spare.first().copied())?;
            let rest: Vec<u8> = spare.into_iter().filter(|&x| x != j).collect();
            self.load_i(j, (&dag_operand(0, i), i), (&rest, free))?;
            self.inst_regs[1] = Some(j);
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-882, REQ-TC-888
    /// `I{dst} = word`, the word through index register `via`. A DAG register is not loaded
    /// through an index register of its own DAG (PGR 9-13); then the word goes through one
    /// of `spare` (index registers the code may write) of the other DAG, else through data
    /// register `free` (either +1 instruction). `None`: neither is left (nothing emitted).
    fn load_i(
        &mut self,
        dst: u8,
        (word, via): (&str, u8),
        (spare, free): (&[u8], Option<u8>),
    ) -> Option<()> {
        let dag2 = |i: u8| i >= 8;
        if dag2(dst) != dag2(via) {
            self.push(format!("I{dst} = {word}"));
            return Some(());
        }
        let bounce = spare.iter().find(|&&b| dag2(b) != dag2(via) && b != dst);
        let via = match (bounce, free) {
            (Some(b), _) => format!("I{b}"),
            (None, Some(r)) => format!("R{r}"),
            (None, None) => return None,
        };
        self.push(format!("{via} = {word}"));
        self.push(format!("I{dst} = {via}"));
        Some(())
    }

    // TRLC-LINKS: REQ-TC-799
    /// The data register holding argument `a`: its register, or `R{scratch}` loaded from the
    /// caller's stack (R1 and R2 are free at entry: caller-saved, no argument).
    fn arg_in(&mut self, a: Arg, scratch: u8) -> u8 {
        match a {
            Arg::Reg(r) => r,
            Arg::Stack(off) => {
                self.push(format!("R{scratch} = DM({off}, I6)"));
                scratch
            }
        }
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-881, REQ-TC-882
    /// The chains over blocks (rings aside, set at their phase by [`Em::ring_entry`]): a
    /// block's first chain takes its base from the instance (`I = R; MODIFY(I, off); B = I`)
    /// or, in the frame, from the stack pointer (the frame's bottom, `I6 - 2 - N`); the
    /// others copy it (`B = B`); each is circular over its length (a still chain over a ring:
    /// not circular) and moves to its first access. The steps run in waves, every chain's
    /// first step before any second one, so no index register is read just after it is
    /// written (a DAG register's write latency on SHARC+).
    fn block_waves(&mut self) {
        let mut waves: Waves = Default::default();
        for c in self.a.chains.clone() {
            let Place::Block(b) = c.place else {
                continue;
            };
            let ring = self.ring_block(b);
            if !ring || c.parts.is_empty() {
                self.chain_waves(&c, (b, ring), &mut waves);
            }
        }
        for l in waves.into_iter().flatten() {
            self.push(l);
        }
    }

    // TRLC-LINKS: REQ-TC-882, REQ-TC-910
    /// The setup steps of chain `c` over block `b` (`ring`: a still chain over a ring).
    fn chain_waves(&mut self, c: &crate::addr::Chain, (b, ring): (usize, bool), w: &mut Waves) {
        let i = c.ireg;
        match self.based.iter().find(|x| x.0 == b) {
            _ if c.base != 0 && !ring => self.ranged_waves((i, b, c.base), w),
            Some(&(_, f)) if ring => w[3].push(format!("I{i} = B{f}")),
            Some(&(_, f)) => w[3].push(format!("B{i} = B{f}")),
            None => self.first_waves((i, b, ring), w),
        }
        if !ring {
            w[4].push(format!("L{i} = {}", c.len.unwrap_or(0)));
        }
        if c.start != c.base {
            w[5].push(format!("MODIFY(I{i}, {})", c.start - c.base));
        }
    }

    // TRLC-LINKS: REQ-TC-910
    /// The base steps of chain `i` circular over a part of block `b` from word `base` on: its
    /// own base, from the instance or the frame's bottom (the block's other chains copy the
    /// block's start, not this one).
    fn ranged_waves(&mut self, (i, b, base): (u8, usize, i64), w: &mut Waves) {
        let (src, off) = self.block_src(b);
        w[0].push(format!("I{i} = {src}"));
        w[1].push(format!("MODIFY(I{i}, {})", off + base));
        w[2].push(format!("B{i} = I{i}"));
    }

    // TRLC-LINKS: REQ-TC-881, REQ-TC-882
    /// Where block `b` starts at the entry: a register and the offset from it (the instance's
    /// part, or the frame's bottom for a frame block).
    fn block_src(&self, b: usize) -> (String, i64) {
        match self.frame_block(b) {
            Some(lo) => {
                let off = i64::from(self.frame_words()) - i64::from(lo);
                ("I7".to_string(), off)
            }
            None => {
                let (r, off) = self.inst_base(b);
                (format!("R{r}"), i64::from(off))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-881, REQ-TC-882
    /// The base steps of the first chain `i` over block `b`: from the instance, or the
    /// frame's bottom for a frame block.
    fn first_waves(&mut self, (i, b, ring): (u8, usize, bool), w: &mut Waves) {
        let (src, off) = self.block_src(b);
        w[0].push(format!("I{i} = {src}"));
        if off != 0 {
            w[1].push(format!("MODIFY(I{i}, {off})"));
        }
        if !ring {
            w[2].push(format!("B{i} = I{i}"));
            self.based.push((b, i));
        }
    }

    // TRLC-LINKS: REQ-TC-882
    /// The data register holding the instance part of block `b` at the entry, and the
    /// block's offset in it.
    fn inst_base(&self, b: usize) -> (u8, u32) {
        let r = if self.l.blocks[b].bus == Bus::Pm {
            INST_PM_R
        } else {
            INST_R
        };
        (r, self.inst.blocks[b].unwrap_or(0))
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-882
    /// `B = base of block b; L = len` (B also sets I): the base copied from the chain set
    /// up first over the block, else from the instance (`I = R; MODIFY(I, off); B = I`).
    fn circular(&mut self, i: u8, b: usize, len: i64) {
        match self.based.iter().find(|x| x.0 == b) {
            Some(&(_, f)) => self.push(format!("B{i} = B{f}")),
            None => {
                let (r, off) = self.inst_base(b);
                self.push(format!("I{i} = R{r}"));
                if off != 0 {
                    self.push(format!("MODIFY(I{i}, {off})"));
                }
                self.push(format!("B{i} = I{i}"));
                self.based.push((b, i));
            }
        }
        self.push(format!("L{i} = {len}"));
    }

    // TRLC-LINKS: REQ-TC-781
    /// A stream's chains point at its argument (circular over the count when `circ`); with
    /// a guard and not circular, its bias word (the iteration number minus the pointer at the
    /// call).
    fn stream_entry(&mut self, r: usize, cnt: u8) -> Result<(), String> {
        let arg = self.arg_in(self.stream_arg(r), 1);
        let circ = matches!(
            self.cx.d.regions[r].kind,
            RegionKind::Stream { circ: true, .. }
        );
        let chains: Vec<u8> = self
            .chains_of(Place::Stream(r))
            .iter()
            .map(|c| c.ireg)
            .collect();
        if chains.is_empty() && self.once_uses_stream(r) {
            return Err("a stream only the once statements access".into());
        }
        for i in chains {
            if circ {
                self.push(format!("B{i} = R{arg}"));
                self.push(format!("L{i} = R{cnt}"));
            } else {
                self.push(format!("I{i} = R{arg}"));
            }
        }
        let bias = self.bias_word(r);
        if let (Some(lead), Some(w)) = (self.guard_lead(Place::Stream(r)), bias) {
            self.push(format!("R0 = {}", self.ctx_word(CTX_BASE)));
            self.push(format!("R0 = R0 - R{arg}"));
            self.push(format!("R1 = {lead}"));
            self.push("R0 = R0 - R1");
            self.push(format!("{} = R0", self.ctx_word(w)));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-781
    /// Ring chains: circular over the ring, moved to the saved phase, then to the first access.
    fn ring_entry(&mut self) {
        for (r, w) in self.ctx.phase.clone() {
            let Some(b) = self.l.blocks.iter().position(|b| b.region == r) else {
                continue;
            };
            let chains: Vec<(u8, i64)> = self
                .a
                .chains
                .iter()
                .filter(|c| c.place == Place::Block(b) && !c.parts.is_empty())
                .map(|c| (c.ireg, c.start))
                .collect();
            for (i, start) in chains {
                self.ring_chain(b, w, (i, start));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-888
    /// Chain `i` over ring block `b`: circular, at the phase in context word `w`, then
    /// `start` words on. The phase word through an index register of the modify register's
    /// DAG goes through R0 (PGR 9-13; R0 is the entry's scratch).
    fn ring_chain(&mut self, b: usize, w: u32, (i, start): (u8, i64)) {
        let len = self.l.blocks[b].words;
        let m = if i < 8 { 4 } else { 12 };
        self.circular(i, b, i64::from(len));
        let word = self.ctx_word(w);
        let via = word
            .strip_suffix(')')
            .and_then(|x| x.rsplit_once(", I"))
            .and_then(|x| x.1.parse::<u8>().ok());
        if via.is_some_and(|v| (v >= 8) == (m >= 8)) {
            self.push(format!("R0 = {word}"));
            self.push(format!("M{m} = R0"));
        } else {
            self.push(format!("M{m} = {word}"));
        }
        self.push(format!("MODIFY(I{i}, M{m})"));
        self.push(format!("MODIFY(I{i}, {start})"));
    }

    // TRLC-LINKS: REQ-TC-781
    /// Stream chains move from the stream's start to their first access (after the once
    /// statements, which address the stream from its start).
    fn start_pointers(&mut self) {
        for c in self.a.chains.clone() {
            if matches!(c.place, Place::Stream(_)) && c.start != 0 {
                self.push(format!("MODIFY(I{}, {})", c.ireg, c.start));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// The loop counter: count - D bodies (`D` prologue passes), one less when the last
    /// one is emitted apart.
    fn loop_count(&mut self) {
        let less = self.spread_d() + i64::from(self.peel());
        self.push(format!("R0 = {}", self.ctx_word(CTX_COUNT)));
        self.push(format!("R1 = {less}"));
        self.push("R0 = R0 - R1");
        self.push(format!("{} = R0", self.ctx_word(CTX_LOOPS)));
    }

    // TRLC-LINKS: REQ-TC-902, REQ-TC-940
    /// Before SIMD: BTF set in PEx and clear in PEy, for the conditional lane stores (in
    /// SISD a bit operation on ASTATx or ASTATy changes that register alone).
    pub(crate) fn set_btf(&mut self) {
        if self.tf_used() {
            self.push(format!("BIT SET ASTATx 0x{BTF:X}"));
            self.push(format!("BIT CLR ASTATy 0x{BTF:X}"));
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Set (or clear) the loop's MODE1 bits: SIMD, broadcast through I1 / I9.
    pub(crate) fn set_mode(&mut self, on: bool) {
        let mut bits = 0u32;
        if self.cx.d.lanes == 2 {
            bits |= PEYEN;
        }
        for c in &self.a.chains {
            bits |= match c.ireg {
                1 => BDCST1,
                9 => BDCST9,
                _ => 0,
            };
        }
        if bits == 0 {
            return;
        }
        let op = if on { "SET" } else { "CLR" };
        self.push(format!("BIT {op} MODE1 0x{bits:X}"));
        self.push("NOP");
    }

    // TRLC-LINKS: REQ-TC-781
    /// Load the pins (both lanes in SIMD).
    pub(crate) fn pins(&mut self) {
        for p in self.cx.d.pins.clone() {
            self.push(format!("R{} = {}", p.reg, p.init));
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// After the loop (SISD): ring phases, the iteration base, L registers back to 0.
    fn exit_state(&mut self) {
        for (r, w) in self.ctx.phase.clone() {
            let Some(c) = self
                .a
                .chains
                .iter()
                .find(|c| matches!(c.place, Place::Block(b) if self.l.blocks[b].region == r))
                .cloned()
            else {
                continue;
            };
            self.push(format!("MODIFY(I{}, {})", c.ireg, -c.start));
            self.push(format!("R0 = I{}", c.ireg));
            self.push(format!("R1 = B{}", c.ireg));
            self.push("R0 = R0 - R1");
            self.push(format!("{} = R0", self.ctx_word(w)));
        }
        self.push(format!("R0 = {}", self.ctx_word(CTX_BASE)));
        self.push(format!("R1 = {}", self.ctx_word(CTX_COUNT)));
        self.push("R0 = R0 + R1");
        if let Some(left) = self.ctx.left {
            self.push(format!("R1 = {}", self.ctx_word(left)));
            self.push("R0 = R0 - R1");
        }
        self.push(format!("{} = R0", self.ctx_word(CTX_BASE)));
        let circ: Vec<u8> = self
            .a
            .chains
            .iter()
            .filter(|c| c.len.is_some() || self.stream_circ(c.place))
            .map(|c| c.ireg)
            .collect();
        for i in circ {
            self.push(format!("L{i} = 0"));
        }
    }

    // TRLC-LINKS: REQ-TC-781
    fn stream_circ(&self, p: Place) -> bool {
        matches!(p, Place::Stream(r) if matches!(self.cx.d.regions[r].kind, RegionKind::Stream { circ: true, .. }))
    }
}

// TRLC-LINKS: REQ-TC-882
/// Word `at` from index register `i` on the bus of its DAG.
pub(crate) fn dag_operand(at: u32, i: u8) -> String {
    let bus = if i >= 8 { "PM" } else { "DM" };
    format!("{bus}({at}, I{i})")
}

// TRLC-LINKS: REQ-TC-882
/// The first of `spare` of the other DAG than index register `via` (loaded through it
/// directly: a DAG register is not loaded through one of its own DAG, PGR 9-13).
fn other_dag(spare: &[u8], via: u8) -> Option<u8> {
    spare.iter().copied().find(|i| (*i >= 8) != (via >= 8))
}

// TRLC-LINKS: REQ-TC-781
/// Whether a DAG register name is of DAG1 (I0-I7, M0-M7).
fn dag1(u: &str) -> bool {
    u[1..].parse::<u8>().is_ok_and(|n| n < 8)
}

// TRLC-LINKS: REQ-TC-880
/// Frame words the saves take through DM and through PM.
fn save_words(rs: &[u8], us: &[String]) -> (u32, u32) {
    let pm = us.iter().filter(|u| dag1(u)).count() as u32;
    (rs.len() as u32 + us.len() as u32 - pm, pm)
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-880
/// Save (`store`) or restore lines, one word per instruction (the frame is one memory
/// block, where a DM and PM pair would conflict): data registers and DAG2 registers
/// through DM at frame words `0..`, then DAG1 registers through PM.
fn save_lines(rs: &[u8], us: &[String], store: bool) -> Vec<String> {
    let mv = |mem: String, reg: &str| {
        if store {
            format!("{mem} = {reg}")
        } else {
            format!("{reg} = {mem}")
        }
    };
    let regs: Vec<String> = rs.iter().map(|r| format!("R{r}")).collect();
    let dm = regs.iter().chain(us.iter().filter(|u| !dag1(u)));
    let pm = us.iter().filter(|u| dag1(u));
    let mut out = Vec::new();
    for (j, r) in dm.enumerate() {
        out.push(mv(crate::emit::frame_operand(j as u32), r));
    }
    let base = out.len() as i64;
    for (j, r) in pm.enumerate() {
        out.push(mv(format!("PM({}, I12)", -2 - base - j as i64), r));
    }
    out
}
