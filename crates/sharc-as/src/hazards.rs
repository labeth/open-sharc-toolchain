// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! System-register effect-latency hazards (PGR "Universal Register Effect Latency", A-31..A-35,
//! tables A-10 and A-11; "Core Memory-Mapped Registers" 4-109; "Alternate (Secondary) DAG
//! Registers" 6-28 and "Alternate Data Registers" A-15; "IF NOT LCE Condition in Counter Based
//! Loops" 4-52).
//!
//! A write to one of these registers does not affect the next instruction(s): MODE1, MODE2,
//! MMASK, ASTATx/y, STKYx/y have one instruction of effect latency when executing from internal
//! memory and two from external memory (table A-11; the stall the hardware inserts after a MODE1
//! write does not make the next instruction see the new mode, A-34 example); FLAGS, IMASK,
//! IRPTL, LIRPTL, IMASKP, PCSTKP one (A-10/A-11); SYSCTL one (4-109). An instruction inside that
//! window whose behaviour depends on the changed register is reported (rules H1-H9 in
//! `docs/assembler.md`). The window follows program order: (DB) delay slots and the wrap from
//! the end of a loop body to its first instruction are included.
//!
//! Errors where the bits changed are known (BIT SET/CLR/TGL/XOR) or the dependence is certain;
//! warnings where only "some bits may change" is known (a whole-register load) or where the PGR
//! says the hardware stalls (conditional branch after an ASTAT load, A-34).

use crate::loops::{Finding, LInsn};
use sharc_isa::compute::{MfAlu, MulOp, ShiftImm};
use sharc_isa::insn::{BitOp, LoopCount};
use sharc_isa::{Addr, Compute, Cond, Insn, Kind, MoveReg, Op, Target, Ureg};

// MODE1 bits (PGR table A-1)
pub const BR8: u32 = 1 << 0;
pub const BR0: u32 = 1 << 1;
pub const SRCU: u32 = 1 << 2;
pub const SRD1H: u32 = 1 << 3;
pub const SRD1L: u32 = 1 << 4;
pub const SRD2H: u32 = 1 << 5;
pub const SRD2L: u32 = 1 << 6;
pub const SRRFH: u32 = 1 << 7;
pub const SRRFL: u32 = 1 << 10;
pub const ALUSAT: u32 = 1 << 13;
pub const SSE: u32 = 1 << 14;
pub const TRUNC: u32 = 1 << 15;
pub const RND32: u32 = 1 << 16;
pub const PEYEN: u32 = 1 << 21;
pub const BDCST9: u32 = 1 << 22;
pub const BDCST1: u32 = 1 << 23;
pub const CBUFEN: u32 = 1 << 24;

const SYSCTL_ADDR: u32 = 0x3_0024;

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// A move between two registers without a SIMD complement (the index and modify registers, for
/// example) does the same in both modes (PGR table 4-39, note 2). Only for a move without an
/// arithmetic condition: each element has flags of its own.
fn mode_free_move(i: &Insn) -> bool {
    !astat_cond(i.cond)
        && matches!(i.kind, Kind::UregMove { dst, src }
        if dst.complement().is_none() && src.complement().is_none())
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// `x` leaves SIMD mode and `y` only computes: the results in PEx are the same, PEy writes its
/// registers once more (PGR 3-40). Not so for a branch or an index register update with an
/// arithmetic condition: SIMD mode joins the conditions of both elements (PGR table 4-39).
fn extra_lane_only(x: &Insn, y: &Insn) -> bool {
    let clears = matches!(x.kind, Kind::Bit { op: BitOp::Clr, .. });
    let joint = astat_cond(y.cond) && (is_branch(y) || matches!(y.kind, Kind::Modify { .. }));
    clears && !has_move(y) && !joint
}

/// What an instruction changes, for the hazard rules.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Src {
    /// MODE1 bits known to change (BIT op), or all bits (whole-register write).
    Mode1 {
        bits: u32,
        known: bool,
    },
    Astat,
    Flags,
    Curlcntr,
    Pcstkp,
    Imaskp,
    Sysctl,
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn bitop_mask(i: &Insn, u: Ureg) -> Option<u32> {
    match i.kind {
        Kind::Bit { op, sreg, data } if sreg == u && op != BitOp::Tst => Some(data),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// Whole-register writes of `u` (register moves, immediate loads, memory loads).
fn writes(i: &Insn, u: Ureg) -> bool {
    let mv =
        i.mv.iter()
            .flatten()
            .any(|m| !m.write && m.reg == MoveReg::Reg(u));
    let k = match i.kind {
        Kind::UregMove { dst, .. } | Kind::LoadImm { dst, .. } => dst == u,
        Kind::Do {
            count: Some(LoopCount::Ureg(_)),
            ..
        } => false,
        _ => false,
    };
    mv || k
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn pop_sts(i: &Insn) -> bool {
    matches!(i.kind, Kind::Stack(s) if s.pop_sts)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn mode1_source(i: &Insn) -> Option<Src> {
    if let Some(m) = bitop_mask(i, Ureg::MODE1) {
        return Some(Src::Mode1 {
            bits: m,
            known: true,
        });
    }
    (writes(i, Ureg::MODE1) || pop_sts(i)).then_some(Src::Mode1 {
        bits: u32::MAX,
        known: false,
    })
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn astat_source(i: &Insn) -> bool {
    let astat = [Ureg::ASTATX, Ureg::ASTATY];
    let any = astat
        .iter()
        .any(|&u| writes(i, u) || bitop_mask(i, u).is_some());
    any || pop_sts(i)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn flags_source(i: &Insn) -> bool {
    writes(i, Ureg::FLAGS) || bitop_mask(i, Ureg::FLAGS).is_some()
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn curlcntr_source(i: &Insn) -> bool {
    writes(i, Ureg::CURLCNTR)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn pcstkp_source(i: &Insn) -> bool {
    writes(i, Ureg::PCSTKP)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn imaskp_source(i: &Insn) -> bool {
    writes(i, Ureg::IMASKP) || bitop_mask(i, Ureg::IMASKP).is_some()
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn sysctl_source(i: &Insn) -> bool {
    i.mv.iter()
        .flatten()
        .any(|m| m.write && m.addr == Addr::Abs(SYSCTL_ADDR))
}

/// Whether an instruction makes a change.
type SourceTest = fn(&Insn) -> bool;

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn sources(i: &Insn) -> Vec<Src> {
    let mut v: Vec<Src> = mode1_source(i).into_iter().collect();
    let rest: [(Src, SourceTest); 6] = [
        (Src::Astat, astat_source),
        (Src::Flags, flags_source),
        (Src::Curlcntr, curlcntr_source),
        (Src::Pcstkp, pcstkp_source),
        (Src::Imaskp, imaskp_source),
        (Src::Sysctl, sysctl_source),
    ];
    v.extend(rest.into_iter().filter(|(_, f)| f(i)).map(|(s, _)| s));
    v
}

// ---- what an instruction depends on ----

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn computes(i: &Insn) -> Vec<Compute> {
    match i.op {
        Op::Compute(c) => vec![c],
        Op::Short(s) => vec![s.to_compute()],
        Op::ShiftImm(ShiftImm::Op { op, rn, rx, .. }) => vec![Compute::Shift { op, rn, rx, ry: 0 }],
        _ => vec![],
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn alu_fixed(c: &Compute) -> bool {
    match *c {
        Compute::Alu { op, .. } => !op.is_float(),
        Compute::DualAddSub { float, .. } | Compute::MulDualAddSub { float, .. } => !float,
        Compute::MulAlu { alu, .. } => matches!(alu, MfAlu::Add | MfAlu::Sub | MfAlu::Avg),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn float_op(c: &Compute) -> bool {
    match *c {
        Compute::Alu { op, .. } => op.is_float(),
        Compute::Mul { op, .. } => op == MulOp::FMul,
        Compute::DualAddSub { float, .. } | Compute::MulDualAddSub { float, .. } => float,
        Compute::MulAlu { alu, .. } => !matches!(alu, MfAlu::Add | MfAlu::Sub | MfAlu::Avg),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn multiplier(c: &Compute) -> bool {
    matches!(
        c,
        Compute::Mul { .. }
            | Compute::MrMove { .. }
            | Compute::MulAlu { .. }
            | Compute::MulDualAddSub { .. }
    )
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// Data-register numbers a compute names.
fn compute_regs(c: &Compute) -> Vec<u8> {
    match *c {
        Compute::Alu { rn, rx, ry, .. }
        | Compute::Mul { rn, rx, ry, .. }
        | Compute::Shift { rn, rx, ry, .. } => vec![rn, rx, ry],
        Compute::DualAddSub { ra, rs, rx, ry, .. } => vec![ra, rs, rx, ry],
        Compute::MrMove { dreg, .. } => vec![dreg],
        Compute::MulAlu {
            rm,
            ra,
            xm,
            ym,
            xa,
            ya,
            ..
        } => vec![rm, ra, xm, ym, xa, ya],
        Compute::MulDualAddSub {
            rm,
            ra,
            rs,
            xm,
            ym,
            xa,
            ya,
            ..
        } => vec![rm, ra, rs, xm, ym, xa, ya],
        _ => vec![],
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// Universal registers an instruction names (data registers as R0-R15 codes).
fn uregs(i: &Insn) -> Vec<Ureg> {
    let mut v: Vec<Ureg> = computes(i)
        .iter()
        .flat_map(compute_regs)
        .map(Ureg)
        .collect();
    move_uregs(i, &mut v);
    kind_uregs(i, &mut v);
    v
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn move_uregs(i: &Insn, v: &mut Vec<Ureg>) {
    for m in i.mv.iter().flatten() {
        if let MoveReg::Reg(r) = m.reg {
            v.push(r);
        }
        match m.addr {
            Addr::Post { i, m } | Addr::Pre { i, m } => v.extend([Ureg(0x10 | i), Ureg(0x20 | m)]),
            Addr::PostImm { i, .. } | Addr::PreImm { i, .. } => v.push(Ureg(0x10 | i)),
            Addr::Abs(_) => {}
        }
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn kind_uregs(i: &Insn, v: &mut Vec<Ureg>) {
    match i.kind {
        Kind::UregMove { dst, src } => v.extend([dst, src]),
        Kind::Swap { dreg, cdreg } => v.extend([Ureg(dreg), Ureg(0x50 | cdreg)]),
        Kind::Modify { is, id, m, .. } => {
            v.extend([Ureg(0x10 | is), Ureg(0x10 | id)]);
            v.extend(m.map(|m| Ureg(0x20 | m)));
        }
        Kind::Branch {
            target: Target::Indirect { i, m },
            ..
        } => v.extend([Ureg(0x10 | i), Ureg(0x20 | m)]),
        Kind::LoadImm { dst: u, .. }
        | Kind::Bit { sreg: u, .. }
        | Kind::Do {
            count: Some(LoopCount::Ureg(u)),
            ..
        } => v.push(u),
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn index_regs(i: &Insn) -> Vec<u8> {
    let mut v: Vec<u8> =
        i.mv.iter()
            .flatten()
            .filter_map(|m| m.addr.ireg())
            .collect();
    if let Kind::Modify { is, .. } = i.kind {
        v.push(is);
    }
    v
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn post_modify(i: &Insn) -> bool {
    i.mv.iter()
        .flatten()
        .any(|m| matches!(m.addr, Addr::Post { .. } | Addr::PostImm { .. }))
        || matches!(i.kind, Kind::Modify { bitrev: false, .. })
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn has_move(i: &Insn) -> bool {
    i.mv.iter().any(|m| m.is_some()) || matches!(i.kind, Kind::UregMove { .. } | Kind::Swap { .. })
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn mem_load(i: &Insn) -> bool {
    i.mv.iter().flatten().any(|m| !m.write)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn mem_access(i: &Insn) -> bool {
    i.mv.iter().any(|m| m.is_some())
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// ASTAT-based condition (not FLAGn_IN, LCE/NOT LCE, TRUE; PGR table 10-4).
fn astat_cond(c: Cond) -> bool {
    !c.is_true() && !matches!(c.0 & 15, 9..=12 | 15)
}
// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn flag_cond(c: Cond) -> bool {
    matches!(c.0, 9..=12 | 25..=28)
}
// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn is_branch(i: &Insn) -> bool {
    matches!(
        i.kind,
        Kind::Branch { .. } | Kind::Return { .. } | Kind::Cjump(_)
    )
}

type Dep = (u32, &'static str);

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// MODE1 bits the computes and moves of an instruction depend on.
fn compute_deps(i: &Insn) -> Vec<Dep> {
    let cs = computes(i);
    let moves = !cs.is_empty() || (has_move(i) && !mode_free_move(i));
    let deps: [(bool, Dep); 5] = [
        (
            cs.iter().any(alu_fixed),
            (ALUSAT, "fixed-point ALU operation (ALUSAT)"),
        ),
        (
            cs.iter().any(float_op),
            (TRUNC | RND32, "floating-point operation (TRUNC/RND32)"),
        ),
        (
            cs.iter().any(multiplier),
            (TRUNC | SRCU, "multiplier operation (TRUNC/SRCU)"),
        ),
        (moves, (PEYEN, "compute or data move (PEYEN: SIMD)")),
        (mem_load(i), (SSE, "memory load (SSE sign extension)")),
    ];
    deps.into_iter().filter(|d| d.0).map(|d| d.1).collect()
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// MODE1 bits the DAG operations of an instruction depend on.
fn dag_deps(i: &Insn) -> Vec<Dep> {
    let ir = index_regs(i);
    let (load, post) = (mem_load(i), post_modify(i));
    let deps: [(bool, Dep); 5] = [
        (
            ir.contains(&1) && load,
            (BDCST1, "load indexed with I1 (BDCST1)"),
        ),
        (
            ir.contains(&9) && load,
            (BDCST9, "load indexed with I9 (BDCST9)"),
        ),
        (
            ir.contains(&0) && post,
            (BR0, "I0 post-modify (BR0 bit reverse)"),
        ),
        (
            ir.contains(&8) && post,
            (BR8, "I8 post-modify (BR8 bit reverse)"),
        ),
        (
            post,
            (CBUFEN, "post-modify DAG update (CBUFEN circular buffering)"),
        ),
    ];
    deps.into_iter().filter(|d| d.0).map(|d| d.1).collect()
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// The secondary-set bit of MODE1 that selects register `u` (PGR 2-14, 6-28).
fn secondary_bit(u: Ureg) -> Option<u32> {
    let (g, n) = (u.0 >> 4, u.0 & 15);
    match (g, n) {
        (0 | 5, 0..=7) => Some(SRRFL),
        (0 | 5, _) => Some(SRRFH),
        (1..=4, 0..=3) => Some(SRD1L),
        (1..=4, 4..=7) => Some(SRD1H),
        (1..=4, 8..=11) => Some(SRD2L),
        (1..=4, _) => Some(SRD2H),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// MODE1 bits an instruction's behaviour depends on.
fn mode1_deps(i: &Insn) -> Vec<Dep> {
    let mut d = compute_deps(i);
    d.extend(dag_deps(i));
    // secondary register sets (PGR 2-14, 6-28)
    for bit in uregs(i).into_iter().filter_map(secondary_bit) {
        if !d.iter().any(|x| x.0 == bit) {
            d.push((bit, "register of a secondary set (SRRF/SRD)"));
        }
    }
    d
}

/// The code being checked and its program order.
struct Hz<'a> {
    code: &'a [LInsn],
    by_addr: std::collections::HashMap<u32, usize>,
    loops: &'a [(u32, u32)],
    /// MODE1/ASTAT effect latency (2 from external memory).
    lat_mode: usize,
}

impl Hz<'_> {
    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    /// Successors in program order (next instruction; loop end -> loop start as well).
    fn succ(&self, k: usize) -> Vec<usize> {
        let mut v = Vec::new();
        if k + 1 < self.code.len() {
            v.push(k + 1);
        }
        let addr = self.code[k].addr;
        let wraps = self
            .loops
            .iter()
            .filter(|&&(_, end)| addr == end)
            .filter_map(|(first, _)| self.by_addr.get(first).copied());
        v.extend(wraps);
        v
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    /// Instructions within `n` steps after k, with their step.
    fn window(&self, k: usize, n: usize) -> Vec<(usize, usize)> {
        let mut seen = Vec::new();
        let mut front = vec![k];
        for step in 1..=n {
            front = self.advance(&front, step, &mut seen);
        }
        seen
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn advance(&self, front: &[usize], step: usize, seen: &mut Vec<(usize, usize)>) -> Vec<usize> {
        let mut next = Vec::new();
        for s in front.iter().flat_map(|&f| self.succ(f)) {
            if !seen.iter().any(|&(x, _)| x == s) {
                seen.push((s, step));
                next.push(s);
            }
        }
        next
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    /// The findings of one change `src` made by instruction `k`.
    fn source(&self, k: usize, src: Src, out: &mut Vec<Finding>) {
        match src {
            Src::Mode1 { bits, known } => self.mode1(k, (bits, known), out),
            Src::Astat => self.astat(k, out),
            Src::Flags => self.flags(k, out),
            Src::Curlcntr => self.curlcntr(k, out),
            Src::Pcstkp => self.pcstkp(k, out),
            Src::Imaskp => self.imaskp(k, out),
            Src::Sysctl => self.sysctl(k, out),
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn mode1(&self, k: usize, (bits, known): (u32, bool), out: &mut Vec<Finding>) {
        let x = &self.code[k];
        let lat_mode = self.lat_mode;
        let how = if matches!(x.insn.kind, Kind::Stack(_)) {
            " (PUSH/POP STS, MMASK)"
        } else {
            ""
        };
        for (j, step) in self.window(k, lat_mode) {
            let y = &self.code[j];
            let deps = mode1_deps(&y.insn);
            let extra = extra_lane_only(&x.insn, &y.insn);
            let harmless = |d: &Dep| d.0 == PEYEN && extra;
            let old_mode = |d: &&Dep| d.0 & bits != 0;
            // A dependency that changes the result hides behind no harmless one.
            let Some(dep) = (deps.iter().filter(old_mode).find(|d| !harmless(d)))
                .or_else(|| deps.iter().find(old_mode))
            else {
                continue;
            };
            let what = dep.1;
            let msg = format!(
                "{what} {step} instruction(s) after a MODE1 change{how} at {:#x}: still runs with the old mode (effect latency {lat_mode}, PGR A-33, A-34, 4-40)",
                x.addr
            );
            out.push(Finding {
                addr: y.addr,
                error: known && !harmless(dep),
                msg,
            });
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn astat(&self, k: usize, out: &mut Vec<Finding>) {
        let x = &self.code[k];
        for (j, _) in self.window(k, self.lat_mode) {
            let y = &self.code[j];
            if astat_cond(y.insn.cond) {
                out.push(astat_finding(x, y, self.lat_mode));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn flags(&self, k: usize, out: &mut Vec<Finding>) {
        let x = &self.code[k];
        for (j, _) in self.window(k, 1) {
            let y = &self.code[j];
            if flag_cond(y.insn.cond) {
                out.push(Finding {
                    addr: y.addr,
                    error: true,
                    msg: format!("FLAGn_IN condition right after a FLAGS write at {:#x} (effect latency 1, PGR A-35)", x.addr),
                });
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011, REQ-TC-033
    fn curlcntr(&self, k: usize, out: &mut Vec<Finding>) {
        let x = &self.code[k];
        for (j, step) in self.window(k, 2) {
            let y = &self.code[j];
            let branch = is_branch(&y.insn);
            if y.insn.cond == Cond(15) && (step == 1 || branch) {
                out.push(Finding {
                    addr: y.addr,
                    error: true,
                    msg: format!(
                        "IF NOT LCE {step} instruction(s) after a CURLCNTR write at {:#x} (NOT LCE latency: 2 for branches, 1 otherwise, PGR 4-52)",
                        x.addr
                    ),
                });
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn pcstkp(&self, k: usize, out: &mut Vec<Finding>) {
        let x = &self.code[k];
        for (j, _) in self.window(k, 1) {
            let y = &self.code[j];
            if uses_pc_stack(&y.insn) {
                out.push(Finding {
                    addr: y.addr,
                    error: true,
                    msg: format!("PC stack used right after a PCSTKP write at {:#x} (latency 1, PGR table A-10)", x.addr),
                });
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn imaskp(&self, k: usize, out: &mut Vec<Finding>) {
        let x = &self.code[k];
        for (j, _) in self.window(k, 1) {
            let y = &self.code[j];
            if uregs(&y.insn).contains(&Ureg::IMASKP) && !writes(&y.insn, Ureg::IMASKP) {
                out.push(Finding {
                    addr: y.addr,
                    error: true,
                    msg: format!("IMASKP read right after a write at {:#x} returns the old value (read latency 1, PGR table A-11)", x.addr),
                });
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn sysctl(&self, k: usize, out: &mut Vec<Finding>) {
        let x = &self.code[k];
        for (j, _) in self.window(k, 1) {
            let y = &self.code[j];
            if mem_access(&y.insn) {
                out.push(Finding {
                    addr: y.addr,
                    error: false,
                    msg: format!(
                        "memory access right after a SYSCTL write at {:#x} runs with the old SYSCTL (e.g. IMDW; effect latency 1, PGR 4-109)",
                        x.addr
                    ),
                });
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// A condition tested right after an ASTAT write at `x` (a branch stalls: warning).
fn astat_finding(x: &LInsn, y: &LInsn, lat_mode: usize) -> Finding {
    let branch = is_branch(&y.insn);
    let msg = if branch {
        format!("conditional branch right after an ASTAT write at {:#x} (the hardware stalls, PGR A-34)", x.addr)
    } else {
        format!("condition tested right after an ASTAT write at {:#x} sees the old flags (effect latency {lat_mode}, PGR A-33)", x.addr)
    };
    Finding {
        addr: y.addr,
        error: !branch,
        msg,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// The PC stack is used: PCSTK/PCSTKP named, PUSH/POP PC, CALL or return.
fn uses_pc_stack(i: &Insn) -> bool {
    let named = uregs(i)
        .iter()
        .any(|&u| u == Ureg::PCSTKP || u == Ureg(0x64));
    let stack = matches!(i.kind, Kind::Stack(s) if s.push_pc || s.pop_pc);
    let call = matches!(
        i.kind,
        Kind::Branch { call: true, .. } | Kind::Return { .. }
    );
    named || stack || call
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// MMASK as last loaded with an immediate after instruction `i` (None: unknown).
fn next_mmask(i: &Insn, mmask: Option<u32>) -> Option<u32> {
    match i.kind {
        Kind::LoadImm { dst, data } if dst == Ureg::MMASK => Some(data),
        _ if writes(i, Ureg::MMASK) || bitop_mask(i, Ureg::MMASK).is_some() => None,
        _ => mmask,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// The changes of instruction `x`; PUSH STS clears the MODE1 bits set in MMASK (PGR 4-40),
/// unknown MMASK -> any bit may change.
fn sources_at(x: &LInsn, mmask: Option<u32>) -> Vec<Src> {
    let mut srcs = sources(&x.insn);
    if matches!(x.insn.kind, Kind::Stack(s) if s.push_sts) {
        srcs.push(Src::Mode1 {
            bits: mmask.unwrap_or(u32::MAX),
            known: mmask.is_some(),
        });
    }
    srcs
}

// TRLC-LINKS: REQ-TC-010
/// Check `code` (address order). `external`: the code executes from external memory (MODE1/
/// MODE2/MMASK/ASTAT/STKY latency 2, table A-11). `loops`: (first body address, end address)
/// of each loop, for the wrap-around of the window.
pub fn check(code: &[LInsn], external: bool, loops: &[(u32, u32)]) -> Vec<Finding> {
    let hz = Hz {
        code,
        by_addr: code.iter().enumerate().map(|(k, x)| (x.addr, k)).collect(),
        loops,
        lat_mode: if external { 2 } else { 1 },
    };
    let mut out = Vec::new();
    // MMASK as last loaded with an immediate (scanning in address order)
    let mut mmask: Option<u32> = None;
    for (k, x) in code.iter().enumerate() {
        let srcs = sources_at(x, mmask);
        mmask = next_mmask(&x.insn, mmask);
        for src in srcs {
            hz.source(k, src, &mut out);
        }
    }
    out.sort_by_key(|f| (f.addr, !f.error));
    out.dedup();
    out
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// (first body address, end address) of the loops in `code`, for [`check`].
pub fn loop_ranges(code: &[LInsn]) -> Vec<(u32, u32)> {
    code.iter()
        .enumerate()
        .filter_map(|(k, x)| match x.loop_end {
            Some(Some(e)) if e > x.addr && k + 1 < code.len() => Some((code[k + 1].addr, e)),
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::{Env, Val};
    use crate::lex::tokenize;
    use crate::loops::from_insn;
    use crate::parse::{assemble, Ctx};

    struct NoSyms;
    impl Env for NoSyms {
        fn lookup(&self, _: &str) -> Option<Val> {
            None
        }
    }
    fn run(lines: &[&str], external: bool) -> Vec<Finding> {
        let code: Vec<LInsn> = lines
            .iter()
            .enumerate()
            .map(|(k, l)| {
                let cx = Ctx::isa(&NoSyms, (0, k as i64), false);
                from_insn(
                    k as u32,
                    1,
                    assemble(&tokenize(l).unwrap(), &cx).unwrap().insn,
                )
            })
            .collect();
        let lr = loop_ranges(&code);
        check(&code, external, &lr)
    }
    fn errs(f: &[Finding]) -> Vec<u32> {
        f.iter().filter(|x| x.error).map(|x| x.addr).collect()
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    #[test]
    fn alusat_change_then_alu() {
        // the compiler bug: an ALU op right after clearing ALUSAT
        assert_eq!(
            errs(&run(
                &["BIT CLR MODE1 0x2000", "R0 = R1 + R2", "R3 = R1 + R2"],
                false
            )),
            vec![1]
        );
        assert!(errs(&run(
            &["BIT CLR MODE1 0x2000", "NOP", "R0 = R1 + R2"],
            false
        ))
        .is_empty());
        // external code: two instructions of latency
        assert_eq!(
            errs(&run(&["BIT CLR MODE1 0x2000", "NOP", "R0 = R1 + R2"], true)),
            vec![2]
        );
        // a float op does not depend on ALUSAT
        assert!(errs(&run(&["BIT CLR MODE1 0x2000", "F0 = F1 + F2"], false)).is_empty());
        // a whole-register write: warning only
        let f = run(&["MODE1 = 0x0", "R0 = R1 + R2"], false);
        assert!(errs(&f).is_empty() && !f.is_empty(), "{f:?}");
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    #[test]
    fn peyen_bdcst_br_and_secondary_sets() {
        assert_eq!(
            errs(&run(&["BIT CLR MODE1 0x200000", "DM(I7, M7) = R0"], false)),
            vec![1]
        );
        assert_eq!(
            errs(&run(&["BIT SET MODE1 0x2", "R0 = DM(I0, M1)"], false)),
            vec![1]
        );
        assert!(errs(&run(&["BIT SET MODE1 0x2", "R0 = DM(I2, M1)"], false)).is_empty());
        // BR0 is I0 only
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    #[test]
    fn secondary_sets() {
        assert_eq!(
            errs(&run(&["BIT SET MODE1 0x80", "R8 = R9 + R10"], false)),
            vec![1]
        ); // SRRFH
        assert!(errs(&run(&["BIT SET MODE1 0x80", "R0 = R1 + R2"], false)).is_empty());
        assert_eq!(
            errs(&run(&["BIT SET MODE1 0x10", "I2 = 5"], false)),
            vec![1]
        ); // SRD1L
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    /// The register swap names an S register (PGR 9-22): its group's secondary set bit.
    #[test]
    fn swap_counts_its_s_register_set() {
        assert_eq!(
            errs(&run(&["BIT SET MODE1 0x80", "R0 <-> S9"], false)),
            vec![1]
        ); // SRRFH through S9
        assert!(errs(&run(&["BIT SET MODE1 0x80", "R0 <-> S1"], false)).is_empty());
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    #[test]
    fn push_sts_applies_mmask() {
        // MMASK known: PUSH STS clears PEYEN, so a move right after it is an error
        assert_eq!(
            errs(&run(
                &["MMASK = 0x200000", "NOP", "PUSH STS", "DM(I7, M7) = R0"],
                false
            )),
            vec![3]
        );
        // MMASK clears only ALUSAT: a move is fine, an ALU op is not
        assert!(errs(&run(
            &["MMASK = 0x2000", "NOP", "PUSH STS", "DM(I7, M7) = R0"],
            false
        ))
        .is_empty());
        assert_eq!(
            errs(&run(
                &["MMASK = 0x2000", "NOP", "PUSH STS", "R0 = R0 + 1"],
                false
            )),
            vec![3]
        );
        // MMASK unknown: warning
        let f = run(&["PUSH STS", "DM(I7, M7) = R0"], false);
        assert!(errs(&f).is_empty() && !f.is_empty(), "{f:?}");
        // the libsharc-rt vector shape is clean
        assert!(run(
            &[
                "PUSH STS",
                "BIT CLR MODE1 0xE0A4FF",
                "BIT SET MODE1 0x1010000",
                "NOP",
                "DM(I7, M7) = R0"
            ],
            false
        )
        .iter()
        .all(|f| !f.error));
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    #[test]
    fn astat_flags_curlcntr() {
        assert_eq!(
            errs(&run(&["ASTATX = R0", "IF EQ R1 = R1 + 1"], false)),
            vec![1]
        );
        let f = run(&["ASTATX = R0", "IF EQ JUMP (PC, 2)"], false);
        assert!(errs(&f).is_empty() && f.len() == 1, "{f:?}"); // stall: warning
        assert_eq!(
            errs(&run(
                &["BIT SET FLAGS 0x1", "IF FLAG0_IN R0 = R0 + 1"],
                false
            )),
            vec![1]
        );
        assert_eq!(
            errs(&run(
                &["CURLCNTR = R0", "NOP", "IF NOT LCE JUMP (PC, 2)"],
                false
            )),
            vec![2]
        );
        assert!(errs(&run(
            &["CURLCNTR = R0", "NOP", "IF NOT LCE R1 = R1 + 1"],
            false
        ))
        .is_empty());
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011, REQ-TC-033
    #[test]
    fn loop_wrap_and_delay_slots() {
        // a MODE1 change at the end of a loop body affects its first instruction
        let f = run(
            &[
                "LCNTR = 4, DO (PC, 3) UNTIL LCE",
                "R0 = R0 + 1",
                "NOP",
                "BIT CLR MODE1 0x2000",
                "NOP",
            ],
            false,
        );
        assert_eq!(errs(&f), vec![1]);
        // delay slots are program order
        assert_eq!(
            errs(&run(
                &["JUMP (PC, 5) (DB)", "BIT CLR MODE1 0x2000", "R0 = R0 + 1"],
                false
            )),
            vec![2]
        );
    }
}
