// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! SHARC+ stalls of the timing evaluator (docs/design/ksyn.md section 4): an issue model of
//! the 11-stage pipeline (PRM rev 1.5 tables 4-36..4-43). Each producing event records the
//! cycle from which a consumer may issue without stalling; an instruction waits for the
//! latest operand it needs. The stall values are `sharc_isa::machine::SharcPlus`'s.

use sharc_isa::compute::{Compute as C, MfAlu, MfMul, MulOp};
use sharc_isa::machine::{Hazard, Machine, SharcPlus};
use sharc_isa::{Addr, Insn, Kind, MoveReg, Op, Target, Ureg};
use sharc_wcet::pipe;

/// Ready cycles of the resources the stall rules track.
#[derive(Clone, Debug, Default)]
pub struct Hist {
    /// Data register from a two-cycle unit: first cycle a compute may read it (4-36 row 1).
    fp_ready: [u64; 16],
    /// Its producer was a floating-point multiply (no stall into a fixed-point ALU, row 3).
    fp_by_fmul: u16,
    /// (issue cycle, ALU / multiplier destinations) of the last two instructions (row 2).
    alu_mul: [(u64, u16); 2],
    /// First cycle a two-cycle result may move out of the PE (table 4-43 row 1).
    out_ready: [u64; 16],
    /// DAG registers by class I, M, L, B: first cycle they may generate an address (4-38).
    dag_ready: [[u64; 16]; 4],
    /// I6/I7 after CJUMP or RFRAME (table 4-40 rows 1-2).
    i67_ready: u64,
}

/// What an instruction needs.
#[derive(Clone, Copy, Debug, Default)]
struct Uses {
    reads: u16,
    fixed_alu: bool,
    mul_xy: Option<(u8, u8)>,
    dag: [u16; 4],
    i67: bool,
    moved_out: u16,
    slow_read: bool,
}

// TRLC-LINKS: REQ-TC-783
fn bit(r: u8) -> u16 {
    1 << (r & 15)
}

// TRLC-LINKS: REQ-TC-783
fn bits(m: u16) -> impl Iterator<Item = usize> {
    (0..16).filter(move |&k| m >> k & 1 != 0)
}

// TRLC-LINKS: REQ-TC-783
/// The latest of `ready[r]` over the registers of `m`.
fn latest(ready: &[u64; 16], m: u16) -> u64 {
    bits(m).map(|r| ready[r]).max().unwrap_or(0)
}

impl Hist {
    // TRLC-LINKS: REQ-TC-783
    /// Stall cycles of `insn` issuing at cycle `t`.
    pub fn stall(&self, insn: &Insn, t: u64) -> u32 {
        let u = uses_of(insn);
        let excused = if u.fixed_alu { self.fp_by_fmul } else { 0 };
        let mul = u.mul_xy.map_or(0, |(x, y)| {
            let both = bit(x) | bit(y);
            let n = u64::from(SharcPlus.stall(Hazard::MulOperandsFresh, 1));
            self.alu_mul
                .iter()
                .filter(|e| e.1 & both == both)
                .map(|e| e.0 + 1 + n)
                .max()
                .unwrap_or(0)
        });
        let dag = (0..4)
            .map(|c| latest(&self.dag_ready[c], u.dag[c]))
            .max()
            .unwrap_or(0);
        let ready = [
            latest(&self.fp_ready, u.reads & !excused),
            mul,
            latest(&self.out_ready, u.moved_out),
            dag,
            if u.i67 { self.i67_ready } else { 0 },
        ]
        .into_iter()
        .max()
        .unwrap_or(0);
        (ready.saturating_sub(t) as u32).max(u32::from(u.slow_read))
    }

    // TRLC-LINKS: REQ-TC-783
    /// Record what `insn`, issued at cycle `t`, produced.
    pub fn record(&mut self, insn: &Insn, t: u64) {
        let m = SharcPlus;
        let c = pipe::compute_use(&insn.op);
        let (fp, fmul) = two_cycle_writes(&insn.op);
        let any = c.alu_mul_dst | fp | loads_of(insn);
        for r in bits(any) {
            self.fp_ready[r] = 0;
        }
        let two = t + 1 + u64::from(m.stall(Hazard::TwoCycleResult, 1));
        for r in bits(fp) {
            self.fp_ready[r] = two;
            self.out_ready[r] = two;
        }
        self.fp_by_fmul &= !any;
        self.fp_by_fmul |= if fmul { fp } else { 0 };
        self.alu_mul = [(t, c.alu_mul_dst), self.alu_mul[0]];
        self.record_dag(insn, t);
        if matches!(insn.kind, Kind::Cjump(_) | Kind::Rframe) {
            self.i67_ready = t + 1 + u64::from(m.stall(Hazard::CjumpToI67, 1));
        }
    }
}

impl Hist {
    // TRLC-LINKS: REQ-TC-783
    /// Record the DAG registers `insn`, issued at cycle `t`, loads (an immediate load is
    /// ready at once).
    fn record_dag(&mut self, insn: &Insn, t: u64) {
        if matches!(insn.kind, Kind::LoadImm { .. }) {
            return;
        }
        let ready = t + 1 + u64::from(SharcPlus.stall(Hazard::DagLoadToAddr, 1));
        let loads = pipe::dag_loads(insn);
        for (cl, r) in (0..loads.len()).flat_map(|cl| bits(loads[cl]).map(move |r| (cl, r))) {
            self.dag_ready[cl][r] = ready;
        }
    }
}

// TRLC-LINKS: REQ-TC-783
/// The compute of an operation part.
fn compute_of(op: &Op) -> Option<C> {
    match *op {
        Op::Compute(c) => Some(c),
        Op::Short(s) => Some(s.to_compute()),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-783
/// Data registers a compute reads (its operand fields, as the pipeline reads them).
fn op_reads(op: &Op) -> u16 {
    if let Op::ShiftImm(sharc_isa::compute::ShiftImm::Op { rn, rx, .. }) = *op {
        return bit(rn) | bit(rx);
    }
    match compute_of(op) {
        Some(C::Alu { rx, ry, .. } | C::Mul { rx, ry, .. } | C::DualAddSub { rx, ry, .. }) => {
            bit(rx) | bit(ry)
        }
        Some(C::Shift { rn, rx, ry, .. }) => bit(rn) | bit(rx) | bit(ry),
        Some(C::MrMove {
            to_mr: true, dreg, ..
        }) => bit(dreg),
        Some(C::MulAlu { xm, ym, xa, ya, .. } | C::MulDualAddSub { xm, ym, xa, ya, .. }) => {
            bit(xm) | bit(ym) | bit(xa) | bit(ya)
        }
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-783
/// Registers a two-cycle unit writes, and whether by a floating-point multiply.
fn two_cycle_writes(op: &Op) -> (u16, bool) {
    match compute_of(op) {
        Some(C::Alu { op, rn, .. }) if op.is_float() => (bit(rn), false),
        Some(C::Mul { op, rn, .. }) if op.writes_rn() => (bit(rn), op == MulOp::FMul),
        Some(C::DualAddSub {
            float: true,
            ra,
            rs,
            ..
        }) => (bit(ra) | bit(rs), false),
        Some(C::MrMove {
            to_mr: false, dreg, ..
        }) => (bit(dreg), false),
        Some(c) => multifunction_writes(c),
        None => (0, false),
    }
}

// TRLC-LINKS: REQ-TC-783
/// [`two_cycle_writes`] of a multifunction compute (none for other computes).
fn multifunction_writes(c: C) -> (u16, bool) {
    let when = |x: bool, m: u16| if x { m } else { 0 };
    match c {
        C::MulAlu {
            mul, alu, rm, ra, ..
        } => {
            let m = when(!matches!(mul, MfMul::MrfAdd | MfMul::MrfSub), bit(rm));
            let a = when(matches!(alu, MfAlu::FAdd | MfAlu::FSub), bit(ra));
            (m | a, mul == MfMul::FMul)
        }
        C::MulDualAddSub {
            float, rm, ra, rs, ..
        } => (bit(rm) | when(float, bit(ra) | bit(rs)), float),
        _ => (0, false),
    }
}

// TRLC-LINKS: REQ-TC-783
/// System registers whose read costs one cycle (table 4-43 row 4).
fn slow_read(u: Ureg) -> bool {
    const SLOW: [Ureg; 15] = [
        Ureg::IRPTL,
        Ureg::IMASKP,
        Ureg::LADDR,
        Ureg::CURLCNTR,
        Ureg::LCNTR,
        Ureg::PCSTK,
        Ureg::PCSTKP,
        Ureg::MODE1,
        Ureg::FLAGS,
        Ureg::ASTATX,
        Ureg::ASTATY,
        Ureg::STKYX,
        Ureg::STKYY,
        Ureg::FADDR,
        Ureg::DADDR,
    ];
    SLOW.contains(&u)
}

// TRLC-LINKS: REQ-TC-783
/// DAG registers an instruction generates addresses or branch targets from (I, M classes).
fn dag_uses(insn: &Insn) -> [u16; 4] {
    let mut d = [0u16; 4];
    let mut add = |i: u8, m: Option<u8>| {
        d[0] |= bit(i);
        d[1] |= m.map_or(0, bit);
    };
    for mv in insn.mv.iter().flatten() {
        match mv.addr {
            Addr::Post { i, m } | Addr::Pre { i, m } => add(i, Some(m)),
            Addr::PostImm { i, .. } | Addr::PreImm { i, .. } => add(i, None),
            Addr::Abs(_) => {}
        }
    }
    match insn.kind {
        Kind::Branch {
            target: Target::Indirect { i, m },
            ..
        }
        | Kind::Cjump(Target::Indirect { i, m }) => add(i, Some(m)),
        Kind::Modify { is, m, .. } => add(is, m),
        _ => {}
    }
    d
}

// TRLC-LINKS: REQ-TC-783
/// What `insn` needs.
fn uses_of(insn: &Insn) -> Uses {
    let c = pipe::compute_use(&insn.op);
    let dag = dag_uses(insn);
    let mut u = Uses {
        reads: op_reads(&insn.op),
        fixed_alu: c.fixed && !c.mul,
        mul_xy: c.mul_xy,
        dag,
        i67: dag[0] & (1 << 6 | 1 << 7) != 0,
        ..Default::default()
    };
    match insn.kind {
        Kind::UregMove { dst, src } => u.ureg_move(dst, src),
        Kind::Swap { dreg, cdreg } => u.moved_out |= bit(dreg) | bit(cdreg),
        _ => {}
    }
    u.slow_read |= insn
        .mv
        .iter()
        .flatten()
        .any(|m| matches!((m.write, m.reg), (true, MoveReg::Reg(r)) if slow_read(r)));
    u
}

impl Uses {
    // TRLC-LINKS: REQ-TC-783
    /// What a register move `dst = src` needs: a data register moved to another group,
    /// a slow system register read, I6 / I7.
    fn ureg_move(&mut self, dst: Ureg, src: Ureg) {
        let data = src.is_dreg() || src.is_cdreg();
        if data && src.group() != dst.group() {
            self.moved_out |= bit(src.index());
        }
        self.slow_read = slow_read(src);
        self.i67 |= src == Ureg::i(6) || src == Ureg::i(7);
    }
}

// TRLC-LINKS: REQ-TC-783
/// Data registers an instruction loads (memory reads, immediates, register transfers).
fn loads_of(insn: &Insn) -> u16 {
    let moved = insn
        .mv
        .iter()
        .flatten()
        .filter_map(|mv| match (mv.write, mv.reg) {
            (false, MoveReg::Reg(r)) => Some(r),
            _ => None,
        });
    let set = match insn.kind {
        Kind::LoadImm { dst, .. } | Kind::UregMove { dst, .. } => Some(dst),
        _ => None,
    };
    moved
        .chain(set)
        .filter(|r| r.is_dreg())
        .fold(0, |m, r| m | bit(r.index()))
}

/// A compute's profile ([`compute_profile`]) by operation, packing and CPU.
type Profiles = std::collections::BTreeMap<
    (crate::desc::Opc, bool, sharc_isa::target::Cpu),
    Option<(u16, bool)>,
>;

thread_local! {
    /// The profiles this thread has assembled (REQ-TC-1064): a profile depends on its key
    /// alone, and the swing evaluator asks for the same few on every repair.
    static PROFILES: std::cell::RefCell<Profiles> = const { std::cell::RefCell::new(Profiles::new()) };
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-1064
/// What the SHARC+ stall rules see of the compute of `opc` as the encoder encodes it: the
/// data registers they count as read beyond the ones the compute names (an operand field
/// the operation does not use, which the encoder fills: a unary ALU operation's second
/// operand), and whether it writes through a two-cycle unit (table 4-36 row 1). `packed`:
/// the ALU op of a multifunction compute, whose operand fields are its role groups' (the
/// multiply beside it is `F2 = F1 * F5`; the unit is the op's own). `None` when it does
/// not assemble.
pub fn compute_profile(
    opc: crate::desc::Opc,
    packed: bool,
    cpu: sharc_isa::target::Cpu,
) -> Option<(u16, bool)> {
    let key = (opc, packed, cpu);
    if let Some(&got) = PROFILES.with(|p| p.borrow().get(&key).copied()).as_ref() {
        return got;
    }
    let got = assembled_profile(key);
    PROFILES.with(|p| p.borrow_mut().insert(key, got));
    got
}

// TRLC-LINKS: REQ-TC-783
/// [`compute_profile`] from the assembler.
fn assembled_profile(
    (opc, packed, cpu): (crate::desc::Opc, bool, sharc_isa::target::Cpu),
) -> Option<(u16, bool)> {
    let alone = crate::asm::one(&crate::text::compute(opc, &[11, 12], &[13, 14]), cpu).ok()?;
    let two = two_cycle_writes(&alone.op).0 != 0;
    if !packed {
        return Some((op_reads(&alone.op) & !(0xf << 11), two));
    }
    let text = format!(
        "F2 = F1 * F5, {}",
        crate::text::compute(opc, &[10, 3], &[9, 13])
    );
    let insn = crate::asm::one(&text, cpu).ok()?;
    let named: u16 = [1, 2, 3, 5, 9, 10, 13].iter().fold(0, |m, &r| m | 1 << r);
    Some((op_reads(&insn.op) & !named, two))
}
