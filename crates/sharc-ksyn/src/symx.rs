// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The emitted kernel run on symbolic values (docs/design/ksyn.md section 6): the decoded
//! instructions of a kernel function executed per processing element (SIMD: PEx and PEy,
//! pair accesses of a word and the next, broadcast loads, lane exchange by `S` registers),
//! with the DAGs' post-modify and circular buffers on concrete addresses, the hardware loop,
//! and every guard branch recorded as an observation. Control flow ([`crate::symx_flow`]):
//! branches on concrete flags go where they say, guard branches as the run's course says, a
//! call out of the code runs the routine's given effect. Only the instruction forms the
//! emitter produces are executed; any other is refused.

use std::collections::BTreeMap;

use sharc_isa::compute::{AluOp, Compute, MfAlu, MfMul, MulDst, MulMod, MulOp};
use sharc_isa::{Addr, Insn, Kind, MoveReg, Op, Ureg};

use crate::desc::Opc;
use crate::sym::{Terms, V};

/// MODE1 bits: PEYEN (SIMD), BDCST9, BDCST1, CBUFEN (PGR A-3).
const PEYEN: u32 = 0x20_0000;
const BDCST9: u32 = 0x40_0000;
const BDCST1: u32 = 0x80_0000;
const CBUFEN: u32 = 0x100_0000;

/// Initial memory: named words (table entries), the rest `m@ADDR`.
#[derive(Clone, Debug, Default)]
pub struct World {
    pub terms: Terms,
    pub labels: BTreeMap<u32, String>,
    /// The words a gather from each base address may read.
    pub spans: BTreeMap<u32, u32>,
}

impl World {
    // TRLC-LINKS: REQ-TC-784
    /// The initial value of word `a`.
    pub fn init(&mut self, a: u32) -> V {
        let l = self
            .labels
            .get(&a)
            .cloned()
            .unwrap_or_else(|| format!("m@{a:#x}"));
        self.terms.leaf(l)
    }

    // TRLC-LINKS: REQ-TC-819
    /// The word `base + idx` of a gather span in memory `mem`: the word itself for a known
    /// index, else the term `gather(base, idx, a, m[a], ...)` over the span's written words
    /// in address order (`None` outside a span).
    pub fn gather(&mut self, mem: &Mem, base: u32, idx: V) -> Option<V> {
        let span = *self.spans.get(&base)?;
        if let V::C(k) = idx {
            return Some(mem.read(self, base.wrapping_add(k)));
        }
        let mut args = vec![V::C(base), idx];
        for (a, v) in mem.words.range(base..base + span) {
            args.extend([V::C(*a), *v]);
        }
        Some(self.terms.term("gather", args))
    }

    // TRLC-LINKS: REQ-TC-850
    /// The words a scatter of `v` to `base + idx` writes in memory `mem`: the word itself
    /// for a known index, else every word `a` of the span gets the term
    /// `scatter(idx, a - base, v, m[a])` (`None` outside a span).
    pub fn scatter(&mut self, mem: &Mem, base: u32, (idx, v): (V, V)) -> Option<Vec<(u32, V)>> {
        let span = *self.spans.get(&base)?;
        if let V::C(k) = idx {
            return Some(vec![(base.wrapping_add(k), v)]);
        }
        let out = (0..span)
            .map(|k| {
                let old = mem.read(self, base + k);
                (
                    base + k,
                    self.terms.term("scatter", vec![idx, V::C(k), v, old]),
                )
            })
            .collect();
        Some(out)
    }
}

/// Memory: the words written, over the initial values.
#[derive(Clone, Debug, Default)]
pub struct Mem {
    pub words: BTreeMap<u32, V>,
}

impl Mem {
    // TRLC-LINKS: REQ-TC-784
    pub fn read(&self, w: &mut World, a: u32) -> V {
        self.words.get(&a).copied().unwrap_or_else(|| w.init(a))
    }
}

/// The registers at a conditional call.
#[derive(Clone, Debug)]
pub struct Obs {
    pub r: [[V; 16]; 2],
    pub dag: [[V; 16]; 4],
    /// The last ALU result of each PE (the call's condition).
    pub flags: [Option<V>; 2],
}

/// The machine state.
#[derive(Clone, Debug)]
pub struct Mx {
    /// Data registers of PEx and PEy.
    pub r: [[V; 16]; 2],
    /// I, M, L, B registers.
    pub dag: [[V; 16]; 4],
    pub mode1: u32,
    pub lcntr: u32,
    pub flags: [Option<V>; 2],
    /// Each PE's ASTAT bit test flag (BTF, the condition TF) when known (REQ-TC-902).
    pub btf: [Option<bool>; 2],
    pub mem: Mem,
    /// The guard branches run (conditional branches on a computed value).
    pub calls: Vec<Obs>,
    pub ctl: Ctl,
}

/// How a run goes and what it records besides the machine state (docs/design/ksyn.md 3.6).
#[derive(Clone, Debug, Default)]
pub struct Ctl {
    /// Per guard branch, in run order: taken (missing: not taken).
    pub fire: Vec<bool>,
    /// Address of the code's first instruction (branch targets are absolute).
    pub base: u32,
    /// Per call out of the code (the guard's routine), in run order: the words it writes.
    pub effects: Vec<Vec<(u32, V)>>,
    /// At each call out of the code: the registers and the memory.
    pub entered: Vec<(Obs, Mem)>,
    /// The data and index registers the routine preserves (`None`: all); it leaves the
    /// others unknown (docs/design/ksyn.md 3.4, 3.7).
    pub keeps: Option<[u16; 2]>,
    /// The last instructions of a loop a call out of the code may not be (0: any).
    pub call_tail: usize,
    /// The routine sets BTF again (PEx set, PEy clear) at its return (the description's own
    /// routine, `rvalidate`); otherwise a call leaves it unknown (REQ-TC-902).
    pub btf_back: bool,
    /// The executed instructions.
    pub trace: Vec<crate::timing::Step>,
    pub(crate) flow: crate::symx_flow::Flow,
}

/// A register write of one instruction.
#[derive(Clone, Copy, Debug)]
enum W {
    /// Universal register in a lane (data registers: that PE's view).
    U(Ureg, usize, V),
    Store(u32, V),
}

type R<T> = Result<T, String>;

/// Steps beyond which a run is refused.
const MAX_STEPS: usize = 2_000_000;

impl Mx {
    // TRLC-LINKS: REQ-TC-784
    /// Run `code` from its first instruction to the return (the unconditional branch and its
    /// delay slots).
    pub fn run(&mut self, w: &mut World, code: &[Insn]) -> R<()> {
        for _ in 0..MAX_STEPS {
            let pc = self.ctl.flow.pc;
            let insn = code.get(pc).ok_or("the run leaves the function")?;
            self.exec(w, insn, code.len())
                .map_err(|e| format!("at +{pc}: {e}"))?;
            if self.ctl.flow.tail == Some(0) {
                return self.ctl.flow.balanced();
            }
        }
        Err("no return".into())
    }

    // TRLC-LINKS: REQ-TC-784
    /// Execute one instruction: every source read before any result is written; a branch
    /// goes where its condition (or the course) says.
    pub(crate) fn step(&mut self, w: &mut World, insn: &Insn) -> R<crate::symx_flow::Go> {
        if let Kind::Branch { .. } = insn.kind {
            return self.branch(insn);
        }
        if !insn.cond.is_true() {
            if matches!(insn.cond.if_name(), "TF" | "NOT TF") {
                self.tf_store(insn)?;
            } else {
                self.cond_copy(w, insn)?;
            }
            return Ok(crate::symx_flow::Go::Seq);
        }
        let mut out = self.compute(w, &insn.op)?;
        for mv in insn.mv.iter().flatten() {
            self.data_move(w, mv, &mut out)?;
        }
        self.kind(insn, &mut out)?;
        for x in out {
            self.write(x)?;
        }
        Ok(crate::symx_flow::Go::Seq)
    }

    // TRLC-LINKS: REQ-TC-788
    /// `IF cc Rn = Rx` alone (a select's conditional copy): in each PE, `Rn` becomes the
    /// conditional term of that PE's flags, `Rx` and the old `Rn` (PGR: SIMD conditions per
    /// PE); any other conditional instruction is refused.
    fn cond_copy(&mut self, w: &mut World, insn: &Insn) -> R<()> {
        let (Kind::UregMove { dst, src }, Op::None) = (insn.kind, insn.op) else {
            return Err("a conditional instruction".into());
        };
        let plain = dst.is_dreg() && src.is_dreg() && insn.mv.iter().flatten().next().is_none();
        if !plain {
            return Err("a conditional instruction".into());
        }
        let cc = insn.cond.if_name();
        let (d, s) = (dst.index() as usize, src.index() as usize);
        for lane in 0..self.lanes() {
            let f = self.flags[lane].ok_or("a conditional copy without flags")?;
            let r = self.r[lane];
            self.r[lane][d] = w.terms.cond(cc, f, (r[s], r[d]));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-902
    /// `IF TF DM(..) = R` (or `IF NOT TF`) alone: in each PE whose BTF says so, its word of
    /// the pair (PEx at the address, PEy at the next); an address without update (a
    /// conditional post-modify is refused: it stalls the next use of its register). Any
    /// other instruction on TF is refused, and so is one where a PE's BTF is unknown.
    fn tf_store(&mut self, insn: &Insn) -> R<()> {
        let mut mvs = insn.mv.iter().flatten();
        let (Some(mv), None, Op::None, Kind::Plain) = (mvs.next(), mvs.next(), insn.op, insn.kind)
        else {
            return Err("a conditional instruction on TF other than a store".into());
        };
        let MoveReg::Reg(u) = mv.reg else {
            return Err("a conditional store of an immediate".into());
        };
        if !mv.write || !u.is_dreg() {
            return Err("a conditional move on TF other than a data register store".into());
        }
        let (a, upd) = self.address(mv.addr)?;
        if upd.is_some() {
            return Err("a conditional store that post-modifies".into());
        }
        let want = insn.cond.if_name() == "TF";
        for lane in 0..self.lanes() {
            let tf = self.btf[lane].ok_or("a store on TF where BTF is unknown")?;
            if tf == want {
                let v = self.read(u, lane)?;
                self.mem.words.insert(a + lane as u32, v);
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-902
    /// `BIT SET` / `BIT CLR` of BTF in ASTATx or ASTATy: that PE's flag, and in SIMD the
    /// other's (the complement register).
    fn astat_bits(&mut self, op: sharc_isa::insn::BitOp, sreg: Ureg, data: u32) -> R<()> {
        if data != crate::emit_frame::BTF {
            return Err(format!("an ASTAT bit operation on 0x{data:X}"));
        }
        let v = match op {
            sharc_isa::insn::BitOp::Set => true,
            sharc_isa::insn::BitOp::Clr => false,
            _ => return Err("an ASTAT bit operation other than SET or CLR".into()),
        };
        let pe = usize::from(sreg == Ureg::ASTATY);
        self.btf[pe] = Some(v);
        if self.simd() {
            self.btf[1 - pe] = Some(v);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784
    /// The registers as an observation.
    pub(crate) fn obs(&self) -> Obs {
        Obs {
            r: self.r,
            dag: self.dag,
            flags: self.flags,
        }
    }

    // TRLC-LINKS: REQ-TC-784
    fn simd(&self) -> bool {
        self.mode1 & PEYEN != 0
    }

    // TRLC-LINKS: REQ-TC-784
    fn lanes(&self) -> usize {
        1 + usize::from(self.simd())
    }

    // TRLC-LINKS: REQ-TC-784
    /// Register `u` as PE `lane` sees it.
    fn read(&self, u: Ureg, lane: usize) -> R<V> {
        let n = u.index() as usize;
        match u.group() {
            0 => Ok(self.r[lane][n]),
            5 => Ok(self.r[1 - lane][n]),
            g @ 1..=4 => Ok(self.dag[g as usize - 1][n]),
            _ if u == Ureg::LCNTR => Ok(V::C(self.lcntr)),
            _ if u == Ureg::CURLCNTR => Ok(V::C(self.ctl.flow.curlcntr())),
            _ if u == Ureg::MODE1 => Ok(V::C(self.mode1)),
            _ => Err(format!("reads {u:?}")),
        }
    }

    // TRLC-LINKS: REQ-TC-784
    fn write(&mut self, x: W) -> R<()> {
        match x {
            W::Store(a, v) => {
                self.mem.words.insert(a, v);
            }
            W::U(u, lane, v) => self.write_ureg(u, lane, v)?,
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784
    /// Register `u` of PE `lane` gets `v` (a B register write also loads its I register,
    /// PGR 6-24).
    fn write_ureg(&mut self, u: Ureg, lane: usize, v: V) -> R<()> {
        let n = u.index() as usize;
        match u.group() {
            0 => self.r[lane][n] = v,
            5 => self.r[1 - lane][n] = v,
            4 => (self.dag[3][n], self.dag[0][n]) = (v, v),
            g @ 1..=3 => self.dag[g as usize - 1][n] = v,
            _ if u == Ureg::LCNTR => self.lcntr = word(v)?,
            _ => return Err(format!("writes {u:?}")),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784
    /// Updates ALU flags from a `COMP` / `FCOMP` instruction across active lanes.
    fn compute_comp(&mut self, w: &mut World, float: bool, (rx, ry): (u8, u8)) -> Vec<W> {
        for lane in 0..self.lanes() {
            let r = self.r[lane];
            let f = w.terms.compare(float, r[rx as usize], r[ry as usize]);
            self.flags[lane] = Some(f);
        }
        Vec::new()
    }

    // TRLC-LINKS: REQ-TC-940
    /// Computes `Rn = PASS Rx` across active lanes, updating ALU flags.
    fn compute_pass(&mut self, rn: u8, rx: u8) -> Vec<W> {
        let mut out = Vec::new();
        for lane in 0..self.lanes() {
            let v = self.r[lane][rx as usize];
            self.flags[lane] = Some(v);
            out.push(W::U(Ureg::r(rn), lane, v));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-940
    /// Computes `Rn = Rx - 1` across active lanes, updating ALU flags.
    fn compute_dec(&mut self, w: &mut World, (rn, rx): (u8, u8)) -> Vec<W> {
        let mut out = Vec::new();
        for lane in 0..self.lanes() {
            let v = w
                .terms
                .apply(Opc::ISub, vec![self.r[lane][rx as usize], V::C(1)]);
            self.flags[lane] = Some(v);
            out.push(W::U(Ureg::r(rn), lane, v));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-940
    /// The writes of the compute part in each PE, and the ALU flags.
    fn compute(&mut self, w: &mut World, op: &Op) -> R<Vec<W>> {
        let Some(c) = decode_compute(op)? else {
            return Ok(Vec::new());
        };
        match c {
            Compute::Alu {
                op: op @ (AluOp::Comp | AluOp::FComp),
                rx,
                ry,
                ..
            } => Ok(self.compute_comp(w, op == AluOp::FComp, (rx, ry))),
            Compute::Alu {
                op: AluOp::Pass,
                rn,
                rx,
                ..
            } => Ok(self.compute_pass(rn, rx)),
            Compute::Alu {
                op: AluOp::Dec,
                rn,
                rx,
                ..
            } => Ok(self.compute_dec(w, (rn, rx))),
            _ => {
                let ps = parts(c)?;
                let mut out = Vec::new();
                for lane in 0..self.lanes() {
                    out.extend(self.compute_lane(w, &ps, lane));
                }
                Ok(out)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-784
    /// The writes of operations `ps` in PE `lane`; its ALU flags.
    fn compute_lane(&mut self, w: &mut World, (res, flag): &Parts, lane: usize) -> Vec<W> {
        let r = self.r[lane];
        let mut out = Vec::new();
        for (d, opc, srcs) in res {
            let v = w
                .terms
                .apply(*opc, srcs.iter().map(|&s| r[s as usize]).collect());
            if *flag == Some(*d) {
                self.flags[lane] = Some(v);
            }
            out.push(W::U(Ureg::r(*d), lane, v));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-784
    /// The address of a memory access, and the post-modify of its index register.
    fn address(&self, a: Addr) -> R<(u32, Option<(u8, u32)>)> {
        let i = |k: u8| word(self.dag[0][k as usize]);
        let m = |k: u8| word(self.dag[1][k as usize]);
        Ok(match a {
            Addr::Post { i: k, m: mm } => (i(k)?, Some((k, self.wrap(k, i(k)?, m(mm)?)?))),
            Addr::PostImm { i: k, imm } => (i(k)?, Some((k, self.wrap(k, i(k)?, imm as u32)?))),
            Addr::Pre { i: k, m: mm } => (i(k)?.wrapping_add(m(mm)?), None),
            Addr::PreImm { i: k, imm } => (i(k)?.wrapping_add(imm as u32), None),
            Addr::Abs(x) => (x, None),
        })
    }

    // TRLC-LINKS: REQ-TC-784
    /// `I + d` with the circular buffer of index register `k` (PGR 6-21).
    fn wrap(&self, k: u8, i: u32, d: u32) -> R<u32> {
        let len = word(self.dag[2][k as usize])?;
        let n = i.wrapping_add(d);
        if len == 0 || self.mode1 & CBUFEN == 0 {
            return Ok(n);
        }
        let b = word(self.dag[3][k as usize])?;
        let off = i64::from(n.wrapping_sub(b) as i32);
        Ok(b.wrapping_add(off.rem_euclid(i64::from(len)) as u32))
    }

    // TRLC-LINKS: REQ-TC-784
    /// A data move: SIMD data registers move a word pair (x at the address, y at the next;
    /// broadcast loads give both PEs the word), other registers one word.
    fn data_move(&mut self, w: &mut World, mv: &sharc_isa::Move, out: &mut Vec<W>) -> R<()> {
        if let Some(x) = self.gather(w, mv)? {
            out.extend(x);
            return Ok(());
        }
        let (a, upd) = self.address(mv.addr)?;
        if let Some((k, v)) = upd {
            out.push(W::U(Ureg::i(k), 0, V::C(v)));
        }
        let u = match mv.reg {
            MoveReg::Reg(u) => u,
            MoveReg::Imm(x) => {
                out.push(W::Store(a, V::C(x)));
                return Ok(());
            }
        };
        same_dag_load(mv, u)?;
        self.lane_moves(w, (mv, u, a), out)
    }

    // TRLC-LINKS: REQ-TC-784
    /// The per-PE words of data move `mv` of register `u` at address `a`.
    fn lane_moves(
        &self,
        w: &mut World,
        (mv, u, a): (&sharc_isa::Move, Ureg, u32),
        out: &mut Vec<W>,
    ) -> R<()> {
        let lanes = 1 + usize::from(self.simd() && (u.is_dreg() || u.is_cdreg()));
        let step = u32::from(!self.bcast(mv));
        for lane in 0..lanes {
            let at = a + step * lane as u32;
            out.push(match mv.write {
                true => W::Store(at, self.read(u, lane)?),
                false => W::U(u, lane, self.mem.read(w, at)),
            });
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-819, REQ-TC-850
    /// A SISD load `R = DM(M, I)` (store `DM(M, I) = R`) whose modify register holds a
    /// symbolic index: the gather (scatter) of its span (`None` for any other move).
    fn gather(&self, w: &mut World, mv: &sharc_isa::Move) -> R<Option<Vec<W>>> {
        let Addr::Pre { i, m } = mv.addr else {
            return Ok(None);
        };
        let idx = self.dag[1][m as usize];
        let MoveReg::Reg(u) = mv.reg else {
            return Ok(None);
        };
        if matches!(idx, V::C(_)) {
            return Ok(None);
        }
        if self.simd() || !u.is_dreg() {
            return Err("a symbolic address".into());
        }
        let base = word(self.dag[0][i as usize])?;
        if mv.write {
            let v = self.read(u, 0)?;
            let ws = w.scatter(&self.mem, base, (idx, v));
            let ws = ws.ok_or("a symbolic address")?;
            return Ok(Some(ws.into_iter().map(|(a, v)| W::Store(a, v)).collect()));
        }
        let v = w.gather(&self.mem, base, idx).ok_or("a symbolic address")?;
        Ok(Some(vec![W::U(u, 0, v)]))
    }

    // TRLC-LINKS: REQ-TC-784
    /// A broadcast load: BDCST1 through I1 on the DM bus, BDCST9 through I9 on the PM bus,
    /// in any addressing mode that indexes with them (PRM "Broadcast Load Mode", as the
    /// simulator's `broadcast`).
    fn bcast(&self, mv: &sharc_isa::Move) -> bool {
        let Some(i) = mv.addr.ireg() else {
            return false;
        };
        let bit = match (mv.pm, i) {
            (false, 1) => BDCST1,
            (true, 9) => BDCST9,
            _ => return false,
        };
        !mv.write && self.mode1 & bit != 0
    }

    // TRLC-LINKS: REQ-TC-784
    /// The instruction kind's effect.
    fn kind(&mut self, insn: &Insn, out: &mut Vec<W>) -> R<()> {
        match insn.kind {
            Kind::Plain | Kind::Nop | Kind::Do { .. } => {}
            Kind::Stack(st) => self.ctl.flow.stack(st)?,
            Kind::Rframe => out.push(W::U(Ureg::i(7), 0, self.dag[0][6])),
            k => self.register_kind(k, out)?,
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784
    /// The effect of a register move, immediate load, index modify or MODE1 bit operation.
    fn register_kind(&mut self, k: Kind, out: &mut Vec<W>) -> R<()> {
        match k {
            Kind::UregMove { dst, src } => self.ureg_move(dst, src, out)?,
            Kind::LoadImm { dst, data } => {
                let lanes = 1 + usize::from(self.simd() && dst.is_dreg());
                out.extend((0..lanes).map(|lane| W::U(dst, lane, V::C(data))));
            }
            Kind::Modify { is, id, m, imm, .. } => {
                let i = word(self.dag[0][is as usize])?;
                let d = m.map_or(Ok(imm as u32), |k| word(self.dag[1][k as usize]))?;
                out.push(W::U(Ureg::i(id), 0, V::C(self.wrap(is, i, d)?)));
            }
            Kind::Bit { op, sreg, data } if sreg == Ureg::MODE1 => self.mode_bits(op, data)?,
            Kind::Bit { op, sreg, data } if matches!(sreg, Ureg::ASTATX | Ureg::ASTATY) => {
                self.astat_bits(op, sreg, data)?
            }
            k => return Err(format!("{k:?}")),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784
    /// `BIT SET` / `BIT CLR MODE1`.
    fn mode_bits(&mut self, op: sharc_isa::insn::BitOp, data: u32) -> R<()> {
        match op {
            sharc_isa::insn::BitOp::Set => self.mode1 |= data,
            sharc_isa::insn::BitOp::Clr => self.mode1 &= !data,
            _ => return Err("a MODE1 bit operation".into()),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784
    /// `dst = src`: to a data register in SIMD in both PEs (an `S` register is the other
    /// PE's; PEy reads the source's complement, or the source itself when it has none, as
    /// the simulator's `ureg_move`), else in PEx.
    fn ureg_move(&self, dst: Ureg, src: Ureg, out: &mut Vec<W>) -> R<()> {
        let data = |u: Ureg| u.is_dreg() || u.is_cdreg();
        let both = self.simd() && data(dst);
        for lane in 0..1 + usize::from(both) {
            out.push(W::U(dst, lane, self.read(src, lane)?));
        }
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-784
/// Decodes an instruction's [`Op`] field into its [`Compute`] operation (`Ok(None)` for no
/// compute; shifts are refused).
fn decode_compute(op: &Op) -> R<Option<Compute>> {
    match *op {
        Op::None => Ok(None),
        Op::Compute(c) => Ok(Some(c)),
        Op::Short(s) => Ok(Some(s.to_compute())),
        Op::ShiftImm(_) => Err("a shift".into()),
    }
}

/// The results of a compute: (destination, operation, sources), and the destination whose
/// value sets the ALU flags.
type Parts = (Vec<(u8, Opc, Vec<u8>)>, Option<u8>);

// TRLC-LINKS: REQ-TC-784
/// The operations of compute `c`.
fn parts(c: Compute) -> R<Parts> {
    Ok(match c {
        Compute::Nop => (Vec::new(), None),
        Compute::Alu { op, rn, rx, ry } => {
            let (o, unary) = lookup(&ALU_OPS, op).ok_or_else(|| format!("ALU {op:?}"))?;
            (vec![(rn, o, operands(unary, rx, ry))], Some(rn))
        }
        Compute::Mul {
            op: MulOp::FMul,
            rn,
            rx,
            ry,
        } => (vec![(rn, Opc::FMul, vec![rx, ry])], None),
        Compute::Mul {
            op: MulOp::Mul { dst: MulDst::Rn, m },
            rn,
            rx,
            ry,
        } if m == SSI => (vec![(rn, Opc::IMul, vec![rx, ry])], None),
        Compute::DualAddSub {
            float: true,
            ra,
            rs,
            rx,
            ry,
        } => (
            vec![(ra, Opc::FAdd, vec![rx, ry]), (rs, Opc::FSub, vec![rx, ry])],
            None,
        ),
        c => multifunction(c)?,
    })
}

// TRLC-LINKS: REQ-TC-784
/// The operations of a multiplier/ALU multifunction compute `c`.
fn multifunction(c: Compute) -> R<Parts> {
    Ok(match c {
        Compute::MulAlu {
            mul: MfMul::FMul,
            alu,
            rm,
            ra,
            xm,
            ym,
            xa,
            ya,
        } => {
            let (o, unary) = lookup(&MF_ALU_OPS, alu).ok_or_else(|| format!("ALU {alu:?}"))?;
            (
                vec![
                    (rm, Opc::FMul, vec![xm, ym]),
                    (ra, o, operands(unary, xa, ya)),
                ],
                Some(ra),
            )
        }
        Compute::MulDualAddSub {
            float: true,
            rm,
            ra,
            rs,
            xm,
            ym,
            xa,
            ya,
        } => {
            let mut v = vec![(rm, Opc::FMul, vec![xm, ym])];
            v.extend([(ra, Opc::FAdd, vec![xa, ya]), (rs, Opc::FSub, vec![xa, ya])]);
            (v, None)
        }
        c => return Err(format!("compute {c:?}")),
    })
}

// TRLC-LINKS: REQ-TC-784
/// The operand registers of an operation: `x` alone when `unary`.
fn operands(unary: bool, x: u8, y: u8) -> Vec<u8> {
    if unary {
        vec![x]
    } else {
        vec![x, y]
    }
}

/// The integer multiply's mode (`SSI`: signed operands, integer result).
const SSI: MulMod = MulMod {
    xs: true,
    ys: true,
    frac: false,
    rnd: false,
};

/// ALU opcodes: the operation and whether it has one operand.
const ALU_OPS: [(AluOp, Opc, bool); 13] = [
    (AluOp::FAdd, Opc::FAdd, false),
    (AluOp::FSub, Opc::FSub, false),
    (AluOp::FMin, Opc::FMin, false),
    (AluOp::FMax, Opc::FMax, false),
    (AluOp::FAbs, Opc::FAbs, true),
    (AluOp::FloatBy, Opc::FloatBy, false),
    (AluOp::Trunc, Opc::Trunc, true),
    (AluOp::Add, Opc::IAdd, false),
    (AluOp::Sub, Opc::ISub, false),
    (AluOp::And, Opc::IAnd, false),
    (AluOp::Min, Opc::IMin, false),
    (AluOp::Max, Opc::IMax, false),
    (AluOp::Recips, Opc::Recips, true),
];

/// Multifunction ALU opcodes, as [`ALU_OPS`].
const MF_ALU_OPS: [(MfAlu, Opc, bool); 8] = [
    (MfAlu::FAdd, Opc::FAdd, false),
    (MfAlu::FSub, Opc::FSub, false),
    (MfAlu::FMin, Opc::FMin, false),
    (MfAlu::FMax, Opc::FMax, false),
    (MfAlu::FAbs, Opc::FAbs, true),
    (MfAlu::FloatBy, Opc::FloatBy, false),
    (MfAlu::Add, Opc::IAdd, false),
    (MfAlu::Sub, Opc::ISub, false),
];

// TRLC-LINKS: REQ-TC-784
/// The operation of opcode `op` in `table`.
fn lookup<T: PartialEq>(table: &[(T, Opc, bool)], op: T) -> Option<(Opc, bool)> {
    table.iter().find(|x| x.0 == op).map(|x| (x.1, x.2))
}

// TRLC-LINKS: REQ-TC-784
/// A concrete word (addresses, counts).
pub fn word(v: V) -> R<u32> {
    match v {
        V::C(c) => Ok(c),
        V::T(_) => Err("an address or count from a computed value".into()),
    }
}

// TRLC-LINKS: REQ-TC-888
/// A DAG register (I, M, L, B) loaded from memory through an index register of its own DAG
/// is refused (PGR 9-13).
fn same_dag_load(mv: &sharc_isa::Move, u: Ureg) -> R<()> {
    let Some(i) = mv.addr.ireg() else {
        return Ok(());
    };
    if !mv.write && u.is_dag() && (u.index() >= 8) == (i >= 8) {
        return Err(format!(
            "{u} loaded through I{i}, of its own DAG (PGR 9-13)"
        ));
    }
    Ok(())
}
