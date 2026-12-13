// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Abstract machine state and the transfer function of one instruction (value analysis).
//!
//! Tracked: the data registers R0-R15 as fixed-point integers (floats are [`Val::Top`]), the
//! DAG registers, LCNTR, the stack words the code addresses through the frame and stack
//! pointers, whether SIMD may be on, and which comparison the ALU flags describe (to refine
//! values on the two sides of a conditional branch). Everything else is unknown. Values follow
//! the PGR semantics of the operations (chapter 11 ALU, 6 DAG) or become unknown.

use crate::pipe::PipeState;
use crate::val::{Base, Val};
use sharc_isa::compute::{AluOp, Compute, MfAlu, ShiftOp};
use sharc_isa::insn::LoopCount;
use sharc_isa::{Addr, Cond, Insn, Kind, MoveReg, Op, Ureg};
use std::collections::BTreeMap;

/// Three-valued truth.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Tri {
    No,
    Yes,
    Maybe,
}
impl Tri {
    // TRLC-LINKS: REQ-TC-110
    pub fn join(self, o: Tri) -> Tri {
        if self == o {
            self
        } else {
            Tri::Maybe
        }
    }
}

/// Second operand of a comparison the ALU flags describe.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Rhs {
    Reg(u8),
    Const(i64),
}

/// The flags AZ/AN (with AV = 0, AF = 0) describe `R[x] - rhs` compared with zero: EQ is
/// `x == rhs`, LT `x < rhs`, LE `x <= rhs` (signed, or unsigned for COMPU). `alias`: a register
/// known to hold the same value as R[x].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FlagSrc {
    pub x: u8,
    pub rhs: Rhs,
    pub unsigned: bool,
    pub alias: Option<u8>,
    /// The operation may have overflowed: only AZ (EQ/NE) is a comparison of the result.
    pub eq_only: bool,
    /// `AluOp::Add` of non-negative intervals whose sum cannot reach 2^32 (AC is 0).
    pub no_carry: bool,
}
impl FlagSrc {
    // TRLC-LINKS: REQ-TC-110
    fn mentions(&self, mask: u16) -> bool {
        mask >> self.x & 1 != 0
            || matches!(self.rhs, Rhs::Reg(r) if mask >> r & 1 != 0)
            || self.alias.is_some_and(|a| mask >> a & 1 != 0)
    }
}

/// Abstract state at a program point.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct State {
    pub r: [Val; 16],
    pub i: [Val; 16],
    pub m: [Val; 16],
    pub l: [Val; 16],
    pub b: [Val; 16],
    pub lcntr: Val,
    /// Stack words by offset from [`Base::Stack`].
    pub stack: BTreeMap<i64, Val>,
    /// A stack address may have been stored outside the stack (stores through unknown
    /// pointers may then change stack words).
    pub escaped: bool,
    pub simd: Tri,
    /// MODE1.CBUFEN (bit 24): circular buffering enabled for post-modify addressing (PGR 6-22).
    pub cbufen: Tri,
    pub flags: Option<FlagSrc>,
    pub pipe: PipeState,
    /// Value origins inside a versioning guard's test blocks (`guards.rs`), else `None`.
    pub guard: Option<Box<crate::guards::Track>>,
    /// Exact forms of the entry arguments under a ring fact (`ring.rs`), else `None`.
    pub sym: Option<Box<crate::ring::Syms>>,
    /// Index registers the active straight-line hardware loops step by a constant.
    pub hw: Vec<crate::hwind::HwInd>,
}

/// A data access of an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    pub addr: Val,
    pub pm: bool,
    pub write: bool,
    /// Two words (forced long word, long-word space, or SIMD implicit second transfer).
    pub double: bool,
    /// Conditional instruction (may not execute).
    pub cond: bool,
}

/// What the value analysis may assume about memory: read-only facts from annotations.
pub trait MemFacts {
    /// Value read from `addr` (a single address), if the annotations fix it.
    fn read(&self, addr: Val) -> Option<Val>;
    /// The stack word range (absolute addresses) if known: absolute stores there clobber the
    /// tracked stack words.
    fn stack_range(&self) -> Option<(i64, i64)>;
    // TRLC-LINKS: REQ-TC-110
    /// The data section containing address `a`: (index, start).
    fn object_of(&self, _a: i64) -> Option<(u16, i64)> {
        None
    }
    // TRLC-LINKS: REQ-TC-115
    /// The initial word at `addr` (a single address) if it is read-only data (crate::rodata).
    fn const_word(&self, _addr: Val) -> Option<u32> {
        None
    }
}

impl State {
    // TRLC-LINKS: REQ-TC-110
    /// ABI state at a function boundary (docs/abi.md): constant M registers, L = 0, SISD,
    /// frame pointer = stack anchor, stack pointer two words below, return marker in the
    /// return-address slot.
    pub fn abi_entry() -> State {
        let mut s = State {
            r: [Val::Top; 16],
            i: [Val::Top; 16],
            m: [Val::Top; 16],
            l: [Val::int(0); 16],
            b: [Val::Top; 16],
            lcntr: Val::Top,
            stack: BTreeMap::new(),
            escaped: false,
            simd: Tri::No,
            cbufen: Tri::Yes,
            flags: None,
            pipe: PipeState::worst(),
            guard: None,
            sym: None,
            hw: vec![],
        };
        for (k, v) in [(5, 0), (6, 1), (7, -1), (13, 0), (14, 1), (15, -1)] {
            s.m[k] = Val::int(v);
        }
        s.i[6] = Val::Rel(Base::Stack, 0, 0);
        s.i[7] = Val::Rel(Base::Stack, -2, -2);
        s.stack.insert(-1, Val::Rel(Base::Ret, 0, 0));
        s
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-491
    /// Least upper bound (`widen`: with widening of the values).
    pub fn join(&self, o: &State, widen: bool) -> State {
        let f = |a: Val, b: Val| if widen { a.widen(b) } else { a.join(b) };
        let arr = |x: &[Val; 16], y: &[Val; 16]| -> [Val; 16] {
            let mut r = [Val::Top; 16];
            for k in 0..16 {
                r[k] = f(x[k], y[k]);
            }
            r
        };
        State {
            r: arr(&self.r, &o.r),
            i: arr(&self.i, &o.i),
            m: arr(&self.m, &o.m),
            l: arr(&self.l, &o.l),
            b: arr(&self.b, &o.b),
            lcntr: f(self.lcntr, o.lcntr),
            stack: join_stack(&self.stack, &o.stack, &f),
            escaped: self.escaped | o.escaped,
            simd: self.simd.join(o.simd),
            cbufen: self.cbufen.join(o.cbufen),
            flags: join_flags(self.flags, o.flags),
            pipe: self.pipe.join(o.pipe),
            guard: match (&self.guard, &o.guard) {
                (Some(a), Some(b)) => Some(Box::new(a.join(b))),
                _ => None,
            },
            sym: match (&self.sym, &o.sym) {
                (Some(a), Some(b)) => a.join(b).map(Box::new),
                _ => None,
            },
            hw: crate::hwind::join(&self.hw, &o.hw, &f),
        }
    }

    // TRLC-LINKS: REQ-TC-110
    pub fn ureg(&self, u: Ureg, pc: u32) -> Val {
        let n = u.index() as usize;
        match u.group() {
            0 => self.r[n],
            1 => self.i[n],
            2 => self.m[n],
            3 => self.l[n],
            4 => self.b[n],
            _ => self.system_ureg(u, pc),
        }
    }

    // TRLC-LINKS: REQ-TC-110
    fn system_ureg(&self, u: Ureg, pc: u32) -> Val {
        if u == Ureg::LCNTR {
            self.lcntr
        } else if u == Ureg::PC {
            Val::bits(pc)
        } else if u == Ureg::MODE1 {
            Val::Rel(Base::Mode1(pack_mode1(self.simd, self.cbufen)), 0, 0)
        } else {
            Val::Top
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// Writes a universal register. Returns the R registers written (mask).
    fn set_ureg(&mut self, u: Ureg, v: Val) -> u16 {
        let n = u.index() as usize;
        match u.group() {
            0 => {
                self.r[n] = v;
                return 1 << n;
            }
            1 => self.i[n] = v,
            2 => self.m[n] = v,
            3 => self.l[n] = v,
            4 => {
                // a B write also loads I (PGR 6-24)
                self.b[n] = v;
                self.i[n] = v;
            }
            _ => self.set_system_ureg(u, v),
        }
        0
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    fn set_system_ureg(&mut self, u: Ureg, v: Val) {
        if u == Ureg::LCNTR {
            self.lcntr = v;
        } else if u == Ureg::MODE1 {
            self.simd = mode1_bit(v, 0, 1 << 21);
            self.cbufen = mode1_bit(v, 2, 1 << 24);
        } else if u == Ureg::ASTATX || u == Ureg::ASTATY {
            self.flags = None;
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// Address of a move and the I register update (PGR 6-9..6-12).
    fn addr(&self, a: Addr) -> (Val, Option<(usize, Val)>) {
        match a {
            Addr::Post { i, m } => {
                let i = i as usize;
                (
                    self.i[i],
                    Some((i, self.modify(i, self.m[m as usize], false))),
                )
            }
            Addr::Pre { i, m } => (self.i[i as usize].plus(self.m[m as usize]), None),
            Addr::PostImm { i, imm } => {
                let i = i as usize;
                (
                    self.i[i],
                    Some((i, self.modify(i, Val::int(imm as i64), false))),
                )
            }
            Addr::PreImm { i, imm } => (self.i[i as usize].plus(Val::int(imm as i64)), None),
            Addr::Abs(a) => (Val::bits(a), None),
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// `I[i] + m` with circular buffering when L[i] may be non-zero (PGR 6-23; `force`: MODIFY
    /// instruction, circular independent of CBUFEN).
    fn modify(&self, i: usize, m: Val, force: bool) -> Val {
        if self.l[i].konst() == Some(0) || (!force && self.cbufen == Tri::No) {
            return self.i[i].plus(m);
        }
        let circ = self.circ_modify(i, m);
        if force || self.cbufen == Tri::Yes {
            circ
        } else {
            self.i[i].plus(m).join(circ)
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// Circular update when `L[i]` may be non-zero: stays in `[B, B + L)` when `|m| <= L`
    /// (PGR 6-23), else falls back to object confinement.
    fn circ_modify(&self, i: usize, m: Val) -> Val {
        let within = match (m.interval(), self.l[i]) {
            (Some((m0, m1)), Val::Int(l0, _)) if l0 > 0 => m0 >= -l0 && m1 <= l0,
            _ => false,
        };
        if within {
            match (self.b[i], self.l[i]) {
                (Val::Int(b0, b1), Val::Int(_, l1)) => return Val::range(b0, b1 + l1 - 1),
                (Val::Rel(x, b0, b1), Val::Int(_, l1)) if b1 < i64::MAX - l1 => {
                    return Val::Rel(x, b0, b1 + l1 - 1);
                }
                _ => {}
            }
        }
        circ_in_object(self.b[i], self.i[i])
    }

    // TRLC-LINKS: REQ-TC-110
    fn load(&self, a: Val, facts: &dyn MemFacts) -> Val {
        if let Some(v) = facts.read(a) {
            return v;
        }
        match a {
            Val::Rel(Base::Stack, o, p) if o == p => {
                self.stack.get(&o).copied().unwrap_or(Val::Top)
            }
            _ => Val::Top,
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// Store `v` at `a` (`double`: two words).
    fn store(&mut self, (a, v): (Val, Val), double: bool, facts: &dyn MemFacts) {
        let n = if double { 2 } else { 1 };
        match a {
            Val::Rel(Base::Stack, o, p) if o == p => self.store_stack_word((o, n), v),
            Val::Rel(Base::Stack, o, p) => self.store_frame(o, p.saturating_add(n - 1)),
            // annotated objects hold invariant facts (stores do not change what reads see)
            Val::Rel(..) => self.note_escape(v),
            Val::Int(lo, hi) => {
                self.note_escape(v);
                self.clobber_stack(may_hit_stack((lo, hi + n), facts));
            }
            Val::Top => {
                self.note_escape(v);
                self.clobber_stack(true);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// A store of `v` to the `n` stack words at offset `o`.
    fn store_stack_word(&mut self, (o, n): (i64, i64), v: Val) {
        for k in 0..n {
            if k == 0 && v != Val::Top {
                self.stack.insert(o, v);
            } else {
                self.stack.remove(&(o + k));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// A store at an unknown place in the frame (a local array, words `o..=hi`): it may
    /// change any word except the frame's linkage and saved registers (return address, saved
    /// frame pointer, the caller's register values): assumption that the program does not
    /// write outside its local objects (README "Assumptions").
    fn store_frame(&mut self, o: i64, hi: i64) {
        let ks: Vec<i64> = self
            .stack
            .range(o..=hi)
            .filter(|(_, v)| {
                !matches!(
                    v,
                    Val::Rel(Base::Ret | Base::EntryR(..) | Base::EntrySlot(..), ..)
                        | Val::Rel(Base::Stack, ..)
                )
            })
            .map(|(k, _)| *k)
            .collect();
        for k in ks {
            self.stack.remove(&k);
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// A stack address stored outside the stack escapes.
    fn note_escape(&mut self, v: Val) {
        if matches!(v, Val::Rel(Base::Stack, ..)) {
            self.escaped = true;
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// A store that may `hit` the stack clears the tracked words once a stack address escaped.
    fn clobber_stack(&mut self, hit: bool) {
        if hit && self.escaped {
            self.stack.clear();
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// Fixed-point results of a compute: (register, value) writes, and the new flag source
    /// (`Some(None)`: flags changed to something not tracked; `None`: flags unchanged).
    fn compute(&self, op: &Op) -> Computed {
        match *op {
            Op::None => (vec![], None),
            Op::Compute(c) => self.compute_c(c),
            Op::Short(s) => self.compute_c(s.to_compute()),
            Op::ShiftImm(sharc_isa::compute::ShiftImm::Op { op, rn, rx, data12 }) => shift_compute(
                op,
                (rn, self.r[rx as usize], Val::int(data12 as u8 as i8 as i64)),
            ),
            Op::ShiftImm(_) => (vec![], None),
        }
    }

    // TRLC-LINKS: REQ-TC-110
    fn compute_c(&self, c: Compute) -> Computed {
        let r = |n: u8| self.r[n as usize];
        match c {
            Compute::Nop | Compute::Invalid(_) => (vec![], None),
            Compute::Alu { op, rn, rx, ry } => self.alu_compute(op, (rn, rx, ry)),
            Compute::Mul { op, rn, rx, ry } => self.mul_compute(op, (rn, rx, ry)),
            Compute::Shift { op, rn, rx, ry } => shift_compute(op, (rn, r(rx), r(ry))),
            Compute::DualAddSub {
                float,
                ra,
                rs,
                rx,
                ry,
            } => {
                let (a, s) = add_sub(float, r(rx), r(ry));
                (vec![(ra, a), (rs, s)], Some(None))
            }
            _ => self.multifunction(c),
        }
    }

    // TRLC-LINKS: REQ-TC-110
    fn multifunction(&self, c: Compute) -> Computed {
        let r = |n: u8| self.r[n as usize];
        match c {
            Compute::MrMove { to_mr, dreg, .. } => {
                let w = if to_mr {
                    vec![]
                } else {
                    vec![(dreg, Val::Top)]
                };
                (w, None)
            }
            Compute::MulAlu {
                mul,
                alu: a,
                rm,
                ra,
                xa,
                ya,
                ..
            } => (mul_alu(mul, a, (rm, ra, r(xa), r(ya))), Some(None)),
            Compute::MulDualAddSub {
                float,
                rm,
                ra,
                rs,
                xa,
                ya,
                ..
            } => {
                let (a, s) = add_sub(float, r(xa), r(ya));
                (vec![(rm, Val::Top), (ra, a), (rs, s)], Some(None))
            }
            _ => (vec![], None),
        }
    }

    // TRLC-LINKS: REQ-TC-110
    fn alu_compute(&self, op: AluOp, (rn, rx, ry): (u8, u8, u8)) -> Computed {
        let cmp = |unsigned| FlagSrc {
            rhs: Rhs::Reg(ry),
            unsigned,
            ..FlagSrc::zero(rx)
        };
        match op {
            AluOp::Comp => (vec![], Some(Some(cmp(false)))),
            AluOp::CompU => (vec![], Some(Some(cmp(true)))),
            AluOp::FComp => (vec![], Some(None)),
            _ => {
                let (vx, vy) = (self.r[rx as usize], self.r[ry as usize]);
                let v = alu(op, vx, vy);
                let nc = op == AluOp::Add && add_no_carry(vx, vy);
                let fl = alu_flags(op, (rn, rx), v).map(|f| FlagSrc { no_carry: nc, ..f });
                (vec![(rn, v)], Some(fl))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-110
    fn mul_compute(&self, op: sharc_isa::compute::MulOp, (rn, rx, ry): (u8, u8, u8)) -> Computed {
        if !op.writes_rn() {
            return (vec![], None);
        }
        // integer multiply to Rn (Rn = Rx * Ry (SSI/UUI...)): the product when it cannot
        // overflow
        let v = match op {
            sharc_isa::compute::MulOp::Mul { m, .. } if !m.frac => {
                self.r[rx as usize].times(self.r[ry as usize])
            }
            _ => Val::Top,
        };
        (vec![(rn, v)], None)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-491
    /// Executes `insn` (its compute, moves and register effects; not the sequencing) as if its
    /// condition held (and steps the ring forms, `ring.rs`). Returns the accesses made.
    pub fn exec(&mut self, insn: &Insn, pc: u32, facts: &dyn MemFacts) -> Vec<Access> {
        let st = Step {
            old: self.clone(),
            insn,
            pc,
            facts,
        };
        let (cw, fl) = st.old.compute(&insn.op);
        let mut written: u16 = 0;
        // compute results
        for (n, v) in &cw {
            self.r[*n as usize] = *v;
            written |= 1 << n;
        }
        // moves: memory now, register writes after the compute (they take precedence, PGR 2-6)
        let mut e = Effects::default();
        for mv in [insn.mv[1], insn.mv[0]].into_iter().flatten() {
            self.exec_move(&st, mv, &mut e);
        }
        let mut later: u16 = 0;
        for (u, v) in std::mem::take(&mut e.regw) {
            later |= self.set_ureg(u, v);
        }
        for (i, v) in std::mem::take(&mut e.dag_upd) {
            self.i[i] = v;
        }
        later |= self.exec_kind(&st, &mut e.acc);
        self.update_flags(fl, (written, later));
        if let Some(sy) = &st.old.sym {
            self.sym = Some(Box::new(sy.step(insn, &st.old)));
        }
        e.acc
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-115
    /// One data move: the access, the store or the register load, the DAG update.
    fn exec_move(&mut self, st: &Step, mv: sharc_isa::Move, e: &mut Effects) {
        let (a, upd) = st.old.addr(mv.addr);
        let simd_pair =
            st.old.simd != Tri::No && matches!(mv.reg, MoveReg::Reg(u) if u.complement().is_some());
        let double = mv.lw || in_lw_space(a) || simd_pair;
        e.acc.push(Access {
            addr: a,
            pm: mv.pm,
            write: mv.write,
            double,
            cond: !st.insn.cond.is_true(),
        });
        if mv.write {
            let v = match mv.reg {
                MoveReg::Reg(u) => st.old.ureg(u, st.pc),
                MoveReg::Imm(x) => Val::bits(x),
            };
            self.store((a, v), double, st.facts);
        } else if let MoveReg::Reg(u) = mv.reg {
            load_reg(st, (u, a, mv.lw, mv.pm), e);
        }
        e.dag_upd.extend(upd);
    }

    // TRLC-LINKS: REQ-TC-110
    /// The register effects of the instruction kind; the R registers written (mask).
    fn exec_kind(&mut self, st: &Step, acc: &mut Vec<Access>) -> u16 {
        let old = &st.old;
        match st.insn.kind {
            Kind::UregMove { dst, src } => self.set_ureg(dst, old.ureg(src, st.pc)),
            Kind::Swap { dreg, .. } => {
                self.r[dreg as usize] = Val::Top;
                1 << dreg
            }
            Kind::Modify {
                is,
                id,
                m,
                imm,
                bitrev,
            } => {
                self.i[id as usize] = old.modify_by(is, (m, imm, bitrev));
                0
            }
            Kind::LoadImm { dst, data } => self.set_ureg(dst, load_imm(dst, data, st.facts)),
            Kind::Cjump(_) => {
                // R2 = I6, I6 = I7 (PGR table 9-2)
                self.r[2] = old.i[6];
                self.i[6] = old.i[7];
                1 << 2
            }
            _ => {
                self.exec_system(st, acc);
                0
            }
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// MODIFY / BITREV of I[is] by M[m] or `imm`.
    fn modify_by(&self, is: u8, (m, imm, bitrev): (Option<u8>, i32, bool)) -> Val {
        if bitrev {
            return Val::Top;
        }
        let d = match m {
            Some(m) => self.m[m as usize],
            None => Val::int(imm as i64),
        };
        self.modify(is as usize, d, true)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// The system effects of the instruction kind (bit operations, loops, stacks, RFRAME).
    fn exec_system(&mut self, st: &Step, acc: &mut Vec<Access>) {
        let old = &st.old;
        match st.insn.kind {
            Kind::Bit { op, sreg, data } => self.bit_op(op, sreg, data),
            Kind::Do { count: Some(c), .. } => {
                self.lcntr = match c {
                    LoopCount::Imm(n) => Val::int(n as i64),
                    LoopCount::Ureg(u) => old.ureg(u, st.pc),
                };
            }
            Kind::Stack(s) if s.pop_sts => {
                self.simd = Tri::Maybe;
                self.cbufen = Tri::Maybe;
                self.flags = None;
            }
            Kind::Rframe => {
                // I7 = I6, I6 = DM(0, I6)
                acc.push(Access {
                    addr: old.i[6],
                    pm: false,
                    write: false,
                    double: false,
                    cond: false,
                });
                self.i[7] = old.i[6];
                self.i[6] = old.load(old.i[6], st.facts);
            }
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    fn bit_op(&mut self, op: sharc_isa::insn::BitOp, sreg: Ureg, data: u32) {
        if sreg == Ureg::MODE1 {
            if data & (1 << 21) != 0 {
                self.simd = flag_after_bit(op, self.simd);
            }
            if data & (1 << 24) != 0 {
                self.cbufen = flag_after_bit(op, self.cbufen);
            }
        }
        if sreg == Ureg::ASTATX || sreg == Ureg::ASTATY {
            self.flags = None;
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// Flags: set by this instruction's ALU operation, or kept while the registers they
    /// describe are unchanged (`written` by the compute, `later` by moves and transfers).
    fn update_flags(&mut self, fl: Option<Option<FlagSrc>>, (written, later): (u16, u16)) {
        match fl {
            Some(f) => self.flags = f.filter(|f| !f.mentions(later)),
            None => {
                if self.flags.is_some_and(|f| f.mentions(written | later)) {
                    self.flags = None;
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-491
    /// The state on the path where `cond` evaluated to `truth`; `None` if impossible (also
    /// when a ring fact decides the comparison, `ring.rs`). Only SISD conditions on tracked
    /// comparisons are refined (in SIMD both PEs decide).
    pub fn refine(&self, cond: Cond, truth: bool) -> Option<State> {
        if cond.is_true() {
            return truth.then(|| self.clone());
        }
        if self
            .sym
            .as_ref()
            .is_some_and(|y| y.excludes(self, cond, truth))
            || self.ac_impossible(cond, truth)
        {
            return None;
        }
        let Some((f, rel)) = self.tracked(cond, truth) else {
            return Some(self.clone());
        };
        let Some((x, y)) = self.operands(&f) else {
            return Some(self.clone());
        };
        let nx = narrow(x, y, rel)?;
        let mut s = self.clone();
        s.r[f.x as usize] = nx;
        if let Some(a) = f.alias {
            s.r[a as usize] = nx;
        }
        Some(s)
    }

    // TRLC-LINKS: REQ-TC-110
    /// Whether `cond == truth` requires `AC = 1` when the last `Add` proved `AC = 0`.
    fn ac_impossible(&self, cond: Cond, truth: bool) -> bool {
        let wants_ac = matches!((cond.0, truth), (3, true) | (19, false));
        wants_ac && self.simd == Tri::No && self.flags.is_some_and(|f| f.no_carry)
    }

    // TRLC-LINKS: REQ-TC-110
    /// The flag source a SISD condition tests, and the relation (code: 0 EQ, 1 LT, 2 LE;
    /// whether it holds).
    pub(crate) fn tracked(&self, cond: Cond, truth: bool) -> Option<(FlagSrc, (u8, bool))> {
        if self.simd != Tri::No {
            return None;
        }
        let f = self.flags?;
        let (code, neg) = if cond.0 >= 16 {
            (cond.0 - 16, true)
        } else {
            (cond.0, false)
        };
        if !matches!(code, 0..=2) || (f.eq_only && code != 0) {
            return None;
        }
        Some((f, (code, truth ^ neg)))
    }

    // TRLC-LINKS: REQ-TC-110
    /// The compared value and the interval of the other operand, if they can be refined.
    fn operands(&self, f: &FlagSrc) -> Option<(Val, (Val, i64, i64))> {
        let x = self.r[f.x as usize];
        let y = match f.rhs {
            Rhs::Reg(r) => self.r[r as usize],
            Rhs::Const(c) => Val::int(c),
        };
        if f.unsigned && (x.unsigned().is_none() || y.unsigned().is_none()) {
            return None;
        }
        let (yl, yh) = y.interval()?;
        if matches!(x, Val::Rel(..)) {
            return None;
        }
        Some((x, (y, yl, yh)))
    }
}

/// Register writes of a compute and its flag source (see [`State::compute`]).
type Computed = (Vec<(u8, Val)>, Option<Option<FlagSrc>>);

/// The state before an instruction and what it executes.
struct Step<'a> {
    old: State,
    insn: &'a Insn,
    pc: u32,
    facts: &'a dyn MemFacts,
}

/// The accesses of an instruction and its register writes made after the compute.
#[derive(Default)]
struct Effects {
    acc: Vec<Access>,
    regw: Vec<(Ureg, Val)>,
    dag_upd: Vec<(usize, Val)>,
}

// TRLC-LINKS: REQ-TC-110
/// An address in the long-word space (0x40000..0x80000).
fn in_lw_space(a: Val) -> bool {
    let lw = |x: i64| (0x4_0000..0x8_0000).contains(&x);
    matches!(a, Val::Int(lo, hi) if lw(lo) || lw(hi))
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-115
/// A register load from `a`; a long-word access also loads the neighbour register (PGR
/// 7-32); SIMD's implicit second transfer goes to the complement (S) register, not tracked.
/// Assumption (docs/abi.md: pointers are normal-word addresses): only an explicit (LW) or a
/// long-word space address loads the neighbour. A plain DM load of one word reads a read-only
/// data word as a constant, like an immediate (crate::rodata); an (LW) or PM load does not.
fn load_reg(st: &Step, (u, a, lw, pm): (Ureg, Val, bool, bool), e: &mut Effects) {
    let wide = lw || in_lw_space(a);
    let v = match st.old.load(a, st.facts) {
        Val::Top if !wide && !pm => st
            .facts
            .const_word(a)
            .map_or(Val::Top, |w| load_imm(u, w, st.facts)),
        v => v,
    };
    e.regw.push((u, v));
    if wide && u.group() <= 4 {
        e.regw.push((Ureg(u.0 ^ 1), Val::Top));
    }
}

// TRLC-LINKS: REQ-TC-110
/// An immediate load: an address of a data object keeps its section as the base.
fn load_imm(dst: Ureg, data: u32, facts: &dyn MemFacts) -> Val {
    match facts.object_of(data as i64) {
        Some((k, s0)) if matches!(dst.group(), 0 | 1 | 4) => {
            let o = data as i64 - s0;
            Val::Rel(Base::Sec(k), o, o)
        }
        _ => Val::bits(data),
    }
}

// TRLC-LINKS: REQ-TC-110
/// Whether an absolute store to `lo..hi_end` may hit the stack.
fn may_hit_stack((lo, hi_end): (i64, i64), facts: &dyn MemFacts) -> bool {
    match facts.stack_range() {
        Some((s0, s1)) => lo <= s1 && hi_end > s0,
        None => true,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
/// A MODE1 bit state after a bit operation.
fn flag_after_bit(op: sharc_isa::insn::BitOp, cur: Tri) -> Tri {
    use sharc_isa::insn::BitOp;
    match op {
        BitOp::Set => Tri::Yes,
        BitOp::Clr => Tri::No,
        BitOp::Tgl => Tri::Maybe,
        _ => cur,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
/// Packs SIMD and CBUFEN states into a `Base::Mode1` byte.
fn pack_mode1(simd: Tri, cbufen: Tri) -> u8 {
    (simd as u8) | ((cbufen as u8) << 2)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
/// Extracts a packed `Tri` bit pair from `Base::Mode1`, or tests `bit` of a constant MODE1.
fn mode1_bit(v: Val, shift: u8, bit: u32) -> Tri {
    match v {
        Val::Rel(Base::Mode1(m), ..) => match (m >> shift) & 3 {
            0 => Tri::No,
            1 => Tri::Yes,
            _ => Tri::Maybe,
        },
        _ => match v.konst() {
            Some(m) if m as u32 & bit != 0 => Tri::Yes,
            Some(_) => Tri::No,
            None => Tri::Maybe,
        },
    }
}

// TRLC-LINKS: REQ-TC-110
/// The stack words both states know, joined with `f` (unknown words dropped).
fn join_stack(
    a: &BTreeMap<i64, Val>,
    b: &BTreeMap<i64, Val>,
    f: &dyn Fn(Val, Val) -> Val,
) -> BTreeMap<i64, Val> {
    a.iter()
        .filter_map(|(k, v)| b.get(k).map(|w| (*k, f(*v, *w))))
        .filter(|(_, j)| *j != Val::Top)
        .collect()
}

// TRLC-LINKS: REQ-TC-110
/// The flag sources of two states joined: the same comparison (overflow possible if it is in
/// either).
fn join_flags(a: Option<FlagSrc>, b: Option<FlagSrc>) -> Option<FlagSrc> {
    let (a, b) = (a?, b?);
    let same = FlagSrc {
        eq_only: false,
        ..a
    } == FlagSrc {
        eq_only: false,
        ..b
    };
    same.then_some(FlagSrc {
        eq_only: a.eq_only | b.eq_only,
        ..a
    })
}

// TRLC-LINKS: REQ-TC-110
/// Narrow `x` by its relation (code, holds) to `y` (with interval yl..=yh): EQ, LT, LE and
/// their negations NE, GE, GT. None: impossible.
fn narrow(x: Val, (y, yl, yh): (Val, i64, i64), rel: (u8, bool)) -> Option<Val> {
    let (lo, hi) = (crate::val::MIN, crate::val::MAX);
    match rel {
        (0, true) => x.meet(yl, yh),
        (0, false) => not_equal(x, y.konst()),
        (1, true) => x.meet(lo, yh - 1),
        (1, false) => x.meet(yl, hi),
        (2, true) => x.meet(lo, yh),
        (2, false) => x.meet(yl + 1, hi),
        _ => Some(x),
    }
}

// TRLC-LINKS: REQ-TC-110
/// `x != c`: an interval loses `c` at an end.
fn not_equal(x: Val, c: Option<i64>) -> Option<Val> {
    let (Val::Int(a, b), Some(c)) = (x, c) else {
        return Some(x);
    };
    if a == c && b == c {
        return None;
    }
    if a == c {
        return Some(Val::Int(a + 1, b));
    }
    if b == c {
        return Some(Val::Int(a, b - 1));
    }
    Some(x)
}

// TRLC-LINKS: REQ-TC-110
/// The flags of an ALU result: a comparison with zero when no overflow can have happened
/// (AV = 0) and the result is fixed-point.
fn alu_flags(op: AluOp, (rn, rx): (u8, u8), v: Val) -> Option<FlagSrc> {
    match op {
        AluOp::Pass => Some(FlagSrc {
            alias: (rx != rn).then_some(rx),
            ..FlagSrc::zero(rn)
        }),
        AluOp::Add | AluOp::Sub | AluOp::Inc | AluOp::Dec | AluOp::Neg => FlagSrc::zero(rn).with(v),
        AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Not => Some(FlagSrc::zero(rn)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-110
/// `Rx + Ry` and `Rx - Ry` (floats unknown).
fn add_sub(float: bool, x: Val, y: Val) -> (Val, Val) {
    if float {
        (Val::Top, Val::Top)
    } else {
        (x.plus(y), x.minus(y))
    }
}

// TRLC-LINKS: REQ-TC-110
fn shift_compute(op: ShiftOp, (rn, x, y): (u8, Val, Val)) -> Computed {
    if matches!(op, ShiftOp::Btst) {
        return (vec![], None);
    }
    (vec![(rn, shift(op, x, y))], None)
}

// TRLC-LINKS: REQ-TC-110
/// The writes of a multiplier/ALU multifunction (the ALU result of `xa`, `ya`).
fn mul_alu(
    mul: sharc_isa::compute::MfMul,
    a: MfAlu,
    (rm, ra, xa, ya): (u8, u8, Val, Val),
) -> Vec<(u8, Val)> {
    use sharc_isa::compute::MfMul;
    let av = match a {
        MfAlu::Add => xa.plus(ya),
        MfAlu::Sub => xa.minus(ya),
        _ => Val::Top,
    };
    let mut w = vec![(ra, av)];
    if matches!(mul, MfMul::Mul | MfMul::RmAdd | MfMul::RmSub | MfMul::FMul) {
        w.insert(0, (rm, Val::Top));
    }
    w
}

impl FlagSrc {
    // TRLC-LINKS: REQ-TC-110
    /// `R[x]` compared with zero.
    fn zero(x: u8) -> FlagSrc {
        FlagSrc {
            x,
            rhs: Rhs::Const(0),
            unsigned: false,
            alias: None,
            eq_only: false,
            no_carry: false,
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// Valid only if `v` (the result) cannot have overflowed: a known interval.
    fn with(self, v: Val) -> Option<FlagSrc> {
        Some(FlagSrc {
            eq_only: !matches!(v, Val::Int(..)),
            ..self
        })
    }
}

// TRLC-LINKS: REQ-TC-110
/// True when `x + y` cannot produce an unsigned 32-bit carry (`AC = 0`).
fn add_no_carry(x: Val, y: Val) -> bool {
    matches!((x, y), (Val::Int(a, b), Val::Int(c, d)) if a >= 0 && c >= 0 && b + d <= u32::MAX as i64)
}

// TRLC-LINKS: REQ-TC-110
fn alu(op: AluOp, x: Val, y: Val) -> Val {
    match op {
        AluOp::Add => x.plus(y),
        AluOp::Sub => x.minus(y),
        AluOp::Inc => x.plus(Val::int(1)),
        AluOp::Dec => x.minus(Val::int(1)),
        AluOp::Neg => x.negate(),
        AluOp::Pass => x,
        _ => alu_logic(op, x, y),
    }
}

// TRLC-LINKS: REQ-TC-110
fn alu_logic(op: AluOp, x: Val, y: Val) -> Val {
    match op {
        AluOp::Abs => abs(x),
        AluOp::And => and(x, y),
        AluOp::Or | AluOp::Xor => or_xor(op, x, y),
        AluOp::Not => x.konst().map_or(Val::Top, |a| Val::bits(!(a as u32))),
        AluOp::Min => min(x, y),
        AluOp::Max => max(x, y),
        _ => Val::Top,
    }
}

// TRLC-LINKS: REQ-TC-110
fn abs(x: Val) -> Val {
    match x {
        Val::Int(a, b) if a > crate::val::MIN => {
            if a >= 0 {
                x
            } else if b <= 0 {
                Val::Int(-b, -a)
            } else {
                Val::Int(0, b.max(-a))
            }
        }
        _ => Val::Top,
    }
}

// TRLC-LINKS: REQ-TC-110
fn and(x: Val, y: Val) -> Val {
    match (x.konst(), y.konst()) {
        (Some(a), Some(b)) => Val::bits((a as u32) & (b as u32)),
        (_, Some(m)) | (Some(m), _) if m >= 0 => Val::Int(0, m),
        _ => Val::Top,
    }
}

// TRLC-LINKS: REQ-TC-110
fn or_xor(op: AluOp, x: Val, y: Val) -> Val {
    match (x.konst(), y.konst()) {
        (Some(a), Some(b)) => Val::bits(if op == AluOp::Or {
            (a as u32) | (b as u32)
        } else {
            (a as u32) ^ (b as u32)
        }),
        _ => Val::Top,
    }
}

// TRLC-LINKS: REQ-TC-110
// MIN/MAX of a known and an unknown value is still bounded on one side
fn min(x: Val, y: Val) -> Val {
    match (x, y) {
        (Val::Int(a, b), Val::Int(c, d)) => Val::Int(a.min(c), b.min(d)),
        (Val::Int(_, b), _) | (_, Val::Int(_, b)) => Val::Int(crate::val::MIN, b),
        _ => Val::Top,
    }
}

// TRLC-LINKS: REQ-TC-110
fn max(x: Val, y: Val) -> Val {
    match (x, y) {
        (Val::Int(a, b), Val::Int(c, d)) => Val::Int(a.max(c), b.max(d)),
        (Val::Int(a, _), _) | (_, Val::Int(a, _)) => Val::Int(a, crate::val::MAX),
        _ => Val::Top,
    }
}

// TRLC-LINKS: REQ-TC-110
fn shift(op: ShiftOp, x: Val, n: Val) -> Val {
    let Some(k) = n.konst() else { return Val::Top };
    let Val::Int(a, b) = x else { return Val::Top };
    let logical = matches!(op, ShiftOp::Lshift | ShiftOp::Ashift);
    if !logical || !(a >= 0 || op == ShiftOp::Ashift) {
        return Val::Top;
    }
    if (0..=31).contains(&k) {
        Val::range(a << k, b << k)
    } else if (-31..0).contains(&k) {
        Val::range(a >> -k, b >> -k)
    } else {
        Val::Top
    }
}

// TRLC-LINKS: REQ-TC-110
/// The post-modified index of a circular buffer whose length is not a known positive
/// constant: `I + M`, `I + M - L` or `I + M + L` (PGR 6-23), or `I + M` when L is 0 or
/// CBUFEN is clear.
///
/// When B and I both point into the same annotated object or data section, every outcome
/// stays in that object: with `I` in `[B, B + L)` and `|M| <= L` the wrap keeps it in
/// `[B, B + L)` (the invariant the hardware maintains, PGR 6-22), the buffer `[B, B + L)` lies
/// in the object B points into (the object-confinement assumption, as for the known-L rule
/// and for pointer arithmetic), and the unwrapped `I + M` (L = 0, CBUFEN clear) is a pointer
/// derived from I. The offset is unknown. Any other B or I (an absolute or unknown address,
/// the stack, a caller placeholder, or B and I in different objects) gives `Top`.
fn circ_in_object(b: Val, i: Val) -> Val {
    match (b, i) {
        (Val::Rel(x @ (Base::Obj(_) | Base::Sec(_)), ..), Val::Rel(y, ..)) if x == y => {
            Val::Rel(x, i64::MIN, i64::MAX)
        }
        _ => Val::Top,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sharc_isa::{decode, Space};

    struct NoFacts;
    impl MemFacts for NoFacts {
        fn read(&self, _: Val) -> Option<Val> {
            None
        }
        fn stack_range(&self) -> Option<(i64, i64)> {
            None
        }
    }

    fn d(w: u64) -> Insn {
        decode(w, Space::Isa).unwrap()
    }

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn stack_argument_and_count() {
        let mut s = State::abi_entry();
        s.stack.insert(1, Val::int(32));
        // R0 = DM(1, I6)
        s.exec(&d(0x6C3E08000000), 0, &NoFacts);
        assert_eq!(s.r[0], Val::int(32));
        // R2 = 0; COMPU(R2, R0)
        s.exec(&d(0x0F0200000000), 0, &NoFacts);
        assert_eq!(s.r[2], Val::int(0));
        s.exec(&d(0x703E8200B020), 0, &NoFacts);
        let f = s.flags.unwrap();
        assert!(f.unsigned);
        // IF GE (not taken: R2 < R0)
        let nt = s.refine(Cond(17), false).unwrap();
        assert_eq!(nt.r[2], Val::int(0));
        // taken: R2 >= R0 impossible for 0 >= 32
        assert!(s.refine(Cond(17), true).is_none());
    }

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn frame_spill_restore() {
        let mut s = State::abi_entry();
        s.i[0] = Val::int(0xC0000);
        // MODIFY(I7, -2); DM(-2, I6) = I0; I0 = DM(-2, I6)
        s.exec(&d(0x1607FFFFFFFE), 0, &NoFacts);
        assert_eq!(s.i[7], Val::Rel(Base::Stack, -4, -4));
        s.exec(&d(0xAD10FFFFFFFE), 0, &NoFacts);
        s.i[0] = Val::Top;
        s.exec(&d(0xAC10FFFFFFFE), 0, &NoFacts);
        assert_eq!(s.i[0], Val::int(0xC0000));
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// A circular post-modify with an unknown length stays in the object B and I point into
    /// (DESIGN wcet item 1); anything else stays unknown.
    #[test]
    fn circ_unknown_length_stays_in_object() {
        let obj = |k, o| Val::Rel(Base::Obj(k), o, o);
        let any = |b| Val::Rel(b, i64::MIN, i64::MAX);
        let mut s = State::abi_entry();
        s.b[0] = obj(0, 0);
        s.i[0] = obj(0, 5);
        s.l[0] = Val::Top;
        assert_eq!(s.modify(0, Val::int(1), false), any(Base::Obj(0)));
        assert_eq!(s.modify(0, Val::Top, false), any(Base::Obj(0)));
        // a data section
        s.b[0] = Val::Rel(Base::Sec(2), 0, 0);
        s.i[0] = Val::Rel(Base::Sec(2), 3, 9);
        s.l[0] = Val::Top;
        assert_eq!(s.modify(0, Val::int(1), false), any(Base::Sec(2)));
        // conservative: I outside B's object, unknown or absolute B or I, the stack
        s.b[0] = obj(0, 0);
        s.i[0] = obj(1, 0);
        assert_eq!(s.modify(0, Val::int(1), false), Val::Top);
        s.i[0] = Val::Top;
        assert_eq!(s.modify(0, Val::int(1), false), Val::Top);
        s.i[0] = Val::int(0xC0000);
        assert_eq!(s.modify(0, Val::int(1), false), Val::Top);
        s.b[0] = Val::Top;
        s.i[0] = obj(0, 0);
        assert_eq!(s.modify(0, Val::int(1), false), Val::Top);
        s.b[0] = Val::int(0xC0000);
        s.i[0] = Val::int(0xC0000);
        assert_eq!(s.modify(0, Val::int(1), false), Val::Top);
        s.b[0] = Val::Rel(Base::Stack, -8, -8);
        s.i[0] = Val::Rel(Base::Stack, -8, -8);
        assert_eq!(s.modify(0, Val::int(1), false), Val::Top);
        // known length with |m| <= L: stays in [B, B + L)
        s.b[0] = obj(0, 0);
        s.i[0] = obj(0, 0);
        s.l[0] = Val::int(16);
        assert_eq!(
            s.modify(0, Val::int(1), false),
            Val::Rel(Base::Obj(0), 0, 15)
        );
        // |m| > L: does not pretend to stay inside [B, B + L)
        assert_eq!(s.modify(0, Val::int(32), false), any(Base::Obj(0)));
        // CBUFEN clear: post-modify is linear, MODIFY (force = true) stays circular
        s.cbufen = Tri::No;
        assert_eq!(s.modify(0, Val::int(1), false), obj(0, 1));
        assert_eq!(
            s.modify(0, Val::int(1), true),
            Val::Rel(Base::Obj(0), 0, 15)
        );
    }
}
