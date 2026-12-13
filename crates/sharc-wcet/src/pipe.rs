// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Pipeline interactions between neighbouring instructions (PGR 4-109..4-120, SHARC+ PRM
//! tables 4-36..4-40): what an instruction leaves behind for the following ones, and the
//! stalls an instruction takes from what the previous ones left.
//!
//! The analysis carries, for every program point, the union over all paths of the last
//! [`depth`] instructions' [`PipeInfo`] ([`PipeState`]); a stall is charged when any path could
//! incur it. The depth is the target's stall window: 2 on the ADSP-2146x (no hazard stalls
//! beyond N-2), 6 on SHARC+ (CJUMP to I6/I7 stalls 6 at N-1, so 1 is still owed at N-6). The
//! rules are those of the PGR and PRM, at least as pessimistic as the `sharc` simulator's
//! (`exec.rs` `dag_stall`, `hazards`; SHARC+ `plus/timing.rs` `Hist`), which implements the
//! same pages.

use sharc_isa::compute::{AluOp, Compute, MfMul, MulOp};
use sharc_isa::machine::{Hazard, Machine};
use sharc_isa::target::Core;
use sharc_isa::{Addr, Insn, Kind, Op, Target, Ureg};

/// What one instruction leaves for the following ones.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PipeInfo {
    /// DAG registers loaded, per class I, M, L, B (bit n = register n), PGR 4-111.
    pub dag: [u16; 4],
    /// Data registers written by the ALU or the multiplier (PGR 4-111).
    pub alu_mul_dst: u16,
    /// A floating-point multiply (PGR 4-118).
    pub fmul: bool,
    /// A compute or bit manipulation (PGR 4-115 case 1).
    pub compute: bool,
    /// A multiplier operation (PGR 4-116 case 2).
    pub mul: bool,
    /// A write to a peripheral IOP register (PGR table 7-2, back to back).
    pub iop_write: bool,
    /// I registers post-modified by a conditional instruction (PGR 4-117).
    pub cond_postmod: u16,
    /// A CJUMP (SHARC+: or RFRAME): I6/I7 stall (PGR 4-119, PRM table 4-40 rows 1-2).
    pub cjump: bool,
    /// SHARC+ only: the DAG loads of [`PipeInfo::dag`] are conditional; on a condition set
    /// just before they stall one cycle longer (the simulator's `Writes::dag_cond`).
    pub dag_cond: bool,
}

impl PipeInfo {
    /// Everything set: an unknown predecessor.
    pub const WORST: PipeInfo = PipeInfo {
        dag: [0xFFFF; 4],
        alu_mul_dst: 0xFFFF,
        fmul: true,
        compute: true,
        mul: true,
        iop_write: true,
        cond_postmod: 0xFFFF,
        cjump: true,
        dag_cond: true,
    };
    // TRLC-LINKS: REQ-TC-110
    pub fn join(self, o: PipeInfo) -> PipeInfo {
        PipeInfo {
            dag: [
                self.dag[0] | o.dag[0],
                self.dag[1] | o.dag[1],
                self.dag[2] | o.dag[2],
                self.dag[3] | o.dag[3],
            ],
            alu_mul_dst: self.alu_mul_dst | o.alu_mul_dst,
            fmul: self.fmul | o.fmul,
            compute: self.compute | o.compute,
            mul: self.mul | o.mul,
            iop_write: self.iop_write | o.iop_write,
            cond_postmod: self.cond_postmod | o.cond_postmod,
            cjump: self.cjump | o.cjump,
            dag_cond: self.dag_cond | o.dag_cond,
        }
    }
}

/// The deepest stall window of any target: [`depth`] never exceeds it.
pub const WINDOW: usize = 6;

/// The hazards [`stalls_on`] charges.
const CHARGED: [Hazard; 8] = [
    Hazard::DagLoadToAddr,
    Hazard::CondPostModToUse,
    Hazard::CjumpToI67,
    Hazard::MulOperandsFresh,
    Hazard::FmulToFixed,
    Hazard::CondBranchAfterCompute,
    Hazard::MulFlagsAfterMul,
    Hazard::IopWriteBackToBack,
];

// TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
/// How many earlier instructions can still stall an instruction on machine `m`: the largest
/// distance at which a charged hazard stalls (2146x 2, SHARC+ 6).
pub fn depth(m: &dyn Machine) -> usize {
    (1..=WINDOW)
        .filter(|&d| CHARGED.iter().any(|&h| m.stall(h, d as u32) > 0))
        .max()
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-110
/// [`depth`] of the analysed target ([`crate::machine`]).
fn target_depth() -> usize {
    static D: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *D.get_or_init(|| depth(crate::machine()))
}

// TRLC-LINKS: REQ-TC-095
/// Whether `m` is a SHARC+ core (its rules beyond the 2146x ones apply).
fn is_plus(m: &dyn Machine) -> bool {
    m.cpu().core() == Core::SharcPlus
}

/// The last instructions on any path to a point: `k[0]` the previous one (N-1), `k[d - 1]`
/// instruction N-d. Entries at and beyond the target's [`depth`] stay empty, so the state
/// distinguishes no more than the target's stall window.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PipeState {
    pub k: [PipeInfo; WINDOW],
}

impl PipeState {
    // TRLC-LINKS: REQ-TC-110
    /// Unknown predecessors on the analysed target.
    pub fn worst() -> PipeState {
        Self::worst_n(target_depth())
    }
    // TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
    /// Unknown predecessors on machine `m`.
    pub fn worst_on(m: &dyn Machine) -> PipeState {
        Self::worst_n(depth(m))
    }
    // TRLC-LINKS: REQ-TC-110
    fn worst_n(n: usize) -> PipeState {
        let mut p = PipeState::default();
        p.k.iter_mut().take(n).for_each(|e| *e = PipeInfo::WORST);
        p
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn join(self, o: PipeState) -> PipeState {
        let mut p = self;
        for (a, b) in p.k.iter_mut().zip(o.k) {
            *a = a.join(b);
        }
        p
    }
    // TRLC-LINKS: REQ-TC-110
    /// The state after an instruction leaving `i`, on the analysed target.
    pub fn push(self, i: PipeInfo) -> PipeState {
        self.push_n(i, target_depth())
    }
    // TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
    /// The state after an instruction leaving `i`, on machine `m`.
    pub fn push_on(self, m: &dyn Machine, i: PipeInfo) -> PipeState {
        self.push_n(i, depth(m))
    }
    // TRLC-LINKS: REQ-TC-110
    fn push_n(self, i: PipeInfo, n: usize) -> PipeState {
        let mut p = PipeState::default();
        if n > 0 {
            p.k[0] = i;
            p.k[1..n].copy_from_slice(&self.k[..n - 1]);
        }
        p
    }
}

/// Register use of a compute (as the simulator's `compute_info`, PGR 4-111, 4-118).
#[derive(Clone, Copy, Debug, Default)]
pub struct ComputeUse {
    pub mul_xy: Option<(u8, u8)>,
    pub fixed: bool,
    pub fmul: bool,
    pub mul: bool,
    pub any: bool,
    pub alu_mul_dst: u16,
}

// TRLC-LINKS: REQ-TC-110
pub fn compute_use(op: &Op) -> ComputeUse {
    match *op {
        Op::None => ComputeUse::default(),
        Op::Compute(c) => use_of(c),
        Op::Short(s) => use_of(s.to_compute()),
        Op::ShiftImm(_) => ComputeUse {
            fixed: true,
            any: true,
            ..Default::default()
        },
    }
}

// TRLC-LINKS: REQ-TC-110
/// Register `r`'s bit if `cond`.
fn bit_if(cond: bool, r: u8) -> u16 {
    if cond {
        1 << r
    } else {
        0
    }
}

const ANY: ComputeUse = ComputeUse {
    mul_xy: None,
    fixed: false,
    fmul: false,
    mul: false,
    any: true,
    alu_mul_dst: 0,
};

// TRLC-LINKS: REQ-TC-110
fn use_of(c: Compute) -> ComputeUse {
    match c {
        Compute::Alu { op, rn, .. } => ComputeUse {
            fixed: alu_fixed(op),
            alu_mul_dst: 1 << rn,
            ..ANY
        },
        Compute::Mul { op, rn, rx, ry } => mul_use(op, (rn, rx, ry)),
        Compute::Shift { .. } => ComputeUse { fixed: true, ..ANY },
        Compute::DualAddSub { float, ra, rs, .. } => ComputeUse {
            fixed: !float,
            alu_mul_dst: 1 << ra | 1 << rs,
            ..ANY
        },
        Compute::MrMove { to_mr, dreg, .. } => ComputeUse {
            mul: true,
            fixed: true,
            alu_mul_dst: bit_if(!to_mr, dreg),
            ..ANY
        },
        Compute::Nop | Compute::Invalid(_) => ComputeUse::default(),
        _ => multifunction_use(c),
    }
}

// TRLC-LINKS: REQ-TC-110
/// A fixed-point ALU operation (FLOAT converts from fixed point).
fn alu_fixed(op: AluOp) -> bool {
    !op.is_float() || matches!(op, AluOp::Float | AluOp::FloatBy)
}

// TRLC-LINKS: REQ-TC-110
fn mul_use(op: MulOp, (rn, rx, ry): (u8, u8, u8)) -> ComputeUse {
    let i = ComputeUse {
        mul: true,
        mul_xy: Some((rx, ry)),
        ..ANY
    };
    match op {
        MulOp::FMul => ComputeUse {
            fmul: true,
            alu_mul_dst: 1 << rn,
            ..i
        },
        MulOp::Mul { .. } | MulOp::Mac { .. } => ComputeUse {
            fixed: true,
            alu_mul_dst: bit_if(op.writes_rn(), rn),
            ..i
        },
        // SAT/RND/clear read MR only; a fixed-point operation for PGR 4-118
        _ => ComputeUse {
            fixed: true,
            mul_xy: None,
            alu_mul_dst: bit_if(op.writes_rn(), rn),
            ..i
        },
    }
}

// TRLC-LINKS: REQ-TC-110
fn multifunction_use(c: Compute) -> ComputeUse {
    match c {
        Compute::MulAlu {
            mul,
            rm,
            ra,
            xm,
            ym,
            ..
        } => {
            let fmul = mul == MfMul::FMul;
            ComputeUse {
                mul: true,
                fmul,
                fixed: !fmul,
                mul_xy: Some((xm, ym)),
                alu_mul_dst: 1 << rm | 1 << ra,
                ..ANY
            }
        }
        Compute::MulDualAddSub {
            float,
            rm,
            ra,
            rs,
            xm,
            ym,
            ..
        } => ComputeUse {
            mul: true,
            fmul: float,
            fixed: !float,
            mul_xy: Some((xm, ym)),
            alu_mul_dst: 1 << rm | 1 << ra | 1 << rs,
            ..ANY
        },
        _ => ANY,
    }
}

// TRLC-LINKS: REQ-TC-110
/// A load of DAG register `u` (a B write also loads I, PGR 6-24).
fn mark(w: &mut [u16; 4], u: Ureg) {
    if !u.is_dag() {
        return;
    }
    let c = (u.group() - 1) as usize;
    w[c] |= 1 << u.index();
    if c == 3 {
        w[0] |= 1 << u.index();
    }
}

// TRLC-LINKS: REQ-TC-110
/// DAG registers the instruction kind loads.
fn kind_dag_loads(insn: &Insn, w: &mut [u16; 4]) {
    match insn.kind {
        Kind::UregMove { dst, .. } => mark(w, dst),
        Kind::LoadImm { dst, .. } => mark(w, dst),
        Kind::Modify { id, .. } => w[0] |= 1 << id,
        Kind::Cjump(_) => w[0] |= 1 << 6,
        Kind::Rframe => w[0] |= 1 << 6 | 1 << 7,
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-110
/// DAG registers an instruction loads (any write of an I, M, L or B register other than a
/// post-modify update), per class.
pub fn dag_loads(insn: &Insn) -> [u16; 4] {
    let mut w = [0u16; 4];
    for mv in insn.mv.iter().flatten().filter(|m| !m.write) {
        let sharc_isa::MoveReg::Reg(u) = mv.reg else {
            continue;
        };
        mark(&mut w, u);
        if mv.lw && u.is_dag() {
            // long word load: the neighbour register too (PGR 4-111 "implicit")
            mark(&mut w, Ureg(u.0 ^ 1));
        }
    }
    kind_dag_loads(insn, &mut w);
    w
}

// TRLC-LINKS: REQ-TC-110
/// (I register, M register) pairs an instruction generates addresses from.
pub fn addr_regs(insn: &Insn) -> Vec<(u8, Option<u8>)> {
    let mut v = Vec::new();
    for mv in insn.mv.iter().flatten() {
        match mv.addr {
            Addr::Post { i, m } | Addr::Pre { i, m } => v.push((i, Some(m))),
            Addr::PostImm { i, .. } | Addr::PreImm { i, .. } => v.push((i, None)),
            Addr::Abs(_) => {}
        }
    }
    match insn.kind {
        Kind::Branch {
            target: Target::Indirect { i, m },
            ..
        }
        | Kind::Cjump(Target::Indirect { i, m }) => v.push((i, Some(m))),
        Kind::Modify { is, m, .. } => v.push((is, m)),
        // RFRAME reads DM(0, I6)
        Kind::Rframe => v.push((6, None)),
        _ => {}
    }
    v
}

// TRLC-LINKS: REQ-TC-110
/// I registers an instruction post-modifies.
pub fn postmods(insn: &Insn) -> u16 {
    let mut m = 0;
    for mv in insn.mv.iter().flatten() {
        if let Addr::Post { i, .. } | Addr::PostImm { i, .. } = mv.addr {
            m |= 1 << i;
        }
    }
    m
}

// TRLC-LINKS: REQ-TC-110
/// Registers read as the source of a transfer (register to register or to memory).
pub fn xfer_sources(insn: &Insn) -> Vec<Ureg> {
    let mut v: Vec<Ureg> = insn
        .mv
        .iter()
        .flatten()
        .filter(|mv| mv.write)
        .filter_map(|mv| match mv.reg {
            sharc_isa::MoveReg::Reg(u) => Some(u),
            _ => None,
        })
        .collect();
    if let Kind::UregMove { src, .. } = insn.kind {
        v.push(src);
    }
    v
}

// TRLC-LINKS: REQ-TC-110
/// A write to a peripheral IOP register by absolute address (the simulator's rule for back to
/// back writes); accesses through I registers are charged in the timing model by region.
pub fn iop_abs_write(insn: &Insn) -> bool {
    insn.mv
        .iter()
        .flatten()
        .any(|m| m.write && matches!(m.addr, Addr::Abs(a) if a < 0x3_0000))
}

// TRLC-LINKS: REQ-TC-110
/// The PipeInfo an instruction leaves on the analysed target ([`info_on`]).
pub fn info_of(insn: &Insn, iop_write_any: bool) -> PipeInfo {
    info_on(crate::machine(), insn, iop_write_any)
}

// TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
/// The PipeInfo an instruction leaves on machine `m` (assuming it executes, which covers both
/// outcomes).
pub fn info_on(m: &dyn Machine, insn: &Insn, iop_write_any: bool) -> PipeInfo {
    let c = compute_use(&insn.op);
    let (cjump, dag_cond) = plus_marks(m, insn);
    PipeInfo {
        dag: dag_loads(insn),
        alu_mul_dst: c.alu_mul_dst,
        fmul: c.fmul,
        compute: c.any || matches!(insn.kind, Kind::Bit { .. }),
        mul: c.mul,
        iop_write: iop_abs_write(insn) || iop_write_any,
        cond_postmod: cond_postmods(insn),
        cjump,
        dag_cond,
    }
}

// TRLC-LINKS: REQ-TC-110
/// I registers post-modified by a conditional instruction.
fn cond_postmods(insn: &Insn) -> u16 {
    if insn.cond.is_true() {
        0
    } else {
        postmods(insn)
    }
}

// TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
/// [`PipeInfo::cjump`] and [`PipeInfo::dag_cond`] on machine `m`: on SHARC+ RFRAME counts as
/// CJUMP (PRM table 4-40 rows 1-2) and conditional DAG loads are marked.
fn plus_marks(m: &dyn Machine, insn: &Insn) -> (bool, bool) {
    let plus = is_plus(m);
    let cjump = match insn.kind {
        Kind::Cjump(_) => true,
        Kind::Rframe => plus,
        _ => false,
    };
    let cond_load = !insn.cond.is_true() && dag_loads(insn) != [0; 4];
    (cjump, plus && cond_load)
}

// TRLC-LINKS: REQ-TC-110
/// The largest stall `f(info, distance)` over the instructions of `p` (stalls of different
/// causes and ages overlap: the pipeline waits for the latest operand).
fn worst_of(p: &PipeState, f: impl Fn(&PipeInfo, u32) -> u32) -> u32 {
    p.k.iter().zip(1..).map(|(i, d)| f(i, d)).max().unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-110
/// The stall of hazard `h` from the nearest instruction of `p` with `hit` (stalls do not grow
/// with distance, so the nearest is the largest).
fn by_age((m, h): (&dyn Machine, Hazard), p: &PipeState, hit: impl Fn(&PipeInfo) -> bool) -> u32 {
    worst_of(p, |i, d| if hit(i) { m.stall(h, d) } else { 0 })
}

// TRLC-LINKS: REQ-TC-110
/// An address register pair whose I or M register was loaded (`w`, per class).
fn dag_hit(w: &[u16; 4], regs: &[(u8, Option<u8>)]) -> bool {
    regs.iter().any(|&(i, m)| {
        let ib = 1u16 << i;
        (w[0] | w[2] | w[3]) & ib != 0 || m.is_some_and(|m| w[1] >> m & 1 != 0)
    })
}

// TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
/// DAG register load stalls (PGR 4-111, table 4-53: same register number, M only itself),
/// indirect branch targets included (PGR 4-114). A conditional load on SHARC+ may stall one
/// more (the condition just set), the conditional row of the same table:
/// [`Hazard::CondPostModToUse`] (2146x: the same two and one cycles).
fn dag_stall(m: &dyn Machine, regs: &[(u8, Option<u8>)], p: &PipeState) -> u32 {
    worst_of(p, |i, d| {
        if !dag_hit(&i.dag, regs) {
            return 0;
        }
        let load = m.stall(Hazard::DagLoadToAddr, d);
        if i.dag_cond {
            load.max(m.stall(Hazard::CondPostModToUse, d))
        } else {
            load
        }
    })
}

// TRLC-LINKS: REQ-TC-110
/// Control hazard: a conditional post-modify, then the same I register used (PGR 4-117).
fn postmod_stall(
    m: &dyn Machine,
    insn: &Insn,
    (regs, p): (&[(u8, Option<u8>)], &PipeState),
) -> u32 {
    let mut used: u16 = regs.iter().fold(0, |a, &(i, _)| a | 1 << i);
    for u in xfer_sources(insn).into_iter().filter(|u| u.group() == 1) {
        used |= 1 << u.index();
    }
    by_age((m, Hazard::CondPostModToUse), p, |i| {
        i.cond_postmod & used != 0
    })
}

// TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
/// CJUMP then I6/I7 as a transfer source (PGR 4-119); on SHARC+ any use of I6/I7, after
/// CJUMP or RFRAME (PRM table 4-40 rows 1-2, the simulator's `Uses::i67`).
fn cjump_stall(m: &dyn Machine, insn: &Insn, (regs, p): (&[(u8, Option<u8>)], &PipeState)) -> u32 {
    let is67 = |i: u8| i == 6 || i == 7;
    let src67 = xfer_sources(insn)
        .iter()
        .any(|&u| u == Ureg::i(6) || u == Ureg::i(7));
    let addr67 = is_plus(m) && regs.iter().any(|&(i, _)| is67(i));
    if src67 || addr67 {
        by_age((m, Hazard::CjumpToI67), p, |i| i.cjump)
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-110
/// Multiplier operand load stall: both operands written by one earlier instruction (PGR
/// 4-111; PRM table 4-36 row 2, N-1 and N-2).
fn mul_stall(m: &dyn Machine, c: &ComputeUse, p: &PipeState) -> u32 {
    let Some((x, y)) = c.mul_xy else { return 0 };
    by_age((m, Hazard::MulOperandsFresh), p, |i| {
        i.alu_mul_dst >> x & 1 != 0 && i.alu_mul_dst >> y & 1 != 0
    })
}

// TRLC-LINKS: REQ-TC-110
/// Conditional branch after a compute; multiplier flags after a multiply (PGR 4-115, 4-116).
fn branch_stall(m: &dyn Machine, insn: &Insn, p: &PipeState) -> u32 {
    let cond_branch =
        matches!(insn.kind, Kind::Branch { .. } | Kind::Return { .. }) && !insn.cond.is_true();
    if !cond_branch || insn.cond.0 == 15 {
        return 0;
    }
    let flags = matches!(insn.cond.0, 5 | 6 | 21 | 22);
    by_age((m, Hazard::CondBranchAfterCompute), p, |i| i.compute)
        + by_age((m, Hazard::MulFlagsAfterMul), p, |i| {
            flags && i.mul && i.compute
        })
}

// TRLC-LINKS: REQ-TC-110
/// Stall cycles of `insn` after the instructions in `p` on the analysed target
/// ([`stalls_on`]).
pub fn stalls(insn: &Insn, p: &PipeState, iop_write: bool) -> u32 {
    stalls_on(crate::machine(), (insn, p), iop_write)
}

// TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
/// Stall cycles of `insn` after the instructions in `p` on machine `m` (PGR 4-111..4-119,
/// PRM tables 4-36..4-40). `iop_write`: the instruction may write a peripheral IOP register.
pub fn stalls_on(m: &dyn Machine, (insn, p): (&Insn, &PipeState), iop_write: bool) -> u32 {
    let regs = addr_regs(insn);
    let c = compute_use(&insn.op);
    // fixed-point operand after a floating-point multiply (PGR 4-118)
    let fixed_after_fmul = by_age((m, Hazard::FmulToFixed), p, |i| i.fmul && c.fixed);
    // back-to-back peripheral IOP writes (PGR table 7-2)
    let iop_here = iop_abs_write(insn) || iop_write;
    let iop = by_age((m, Hazard::IopWriteBackToBack), p, |i| {
        i.iop_write && iop_here
    });
    dag_stall(m, &regs, p)
        + postmod_stall(m, insn, (&regs, p))
        + cjump_stall(m, insn, (&regs, p))
        + mul_stall(m, &c, p)
        + fixed_after_fmul
        + branch_stall(m, insn, p)
        + iop
}

#[cfg(test)]
mod tests {
    use super::*;
    use sharc_isa::{decode, Space};

    fn d(w: u64) -> Insn {
        decode(w, Space::Isa).unwrap()
    }

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn dag_load_stall() {
        // I4 = R4; then R1 = DM(0, I4): two stall cycles (PGR listing 4-7)
        let load = d(0x707E0A000000);
        let use_ = d(0x683E00800000);
        let p = PipeState::default().push(info_of(&load, false));
        assert_eq!(stalls(&use_, &p, false), 2);
        let p = p.push(PipeInfo::default());
        assert_eq!(stalls(&use_, &p, false), 1);
    }
}
