// ENGMODEL-OWNER-UNIT: FU-TC-SIR-EGRAPH
//! Extraction cost models, in tenths of an instruction, following what sharc-cc's
//! instruction selection emits for each operation (`crates/sharc-cc/src/isel.rs`).
//!
//! * [`CostModel::Size`] (`-Os`): instruction words. A constant costs one `Rn = <data32>`
//!   unless every use takes it as an immediate (shift amounts, `+ 1` / `- 1`, MODIFY
//!   offsets).
//! * [`CostModel::Cycles`] (`-O2`): the same counts, but ALU and multiplier work are
//!   discounted against the shifter because a multifunction instruction can pair one ALU
//!   and one multiplier operation (PGR 9-4, types 1 and 2) while shifter operations never
//!   pair. New constants cost a full instruction in both models: loop constants are
//!   hoisted to the entry block (`sir::opt::hoist_loop_constants` runs after this pass), so
//!   each one holds a register for the whole function (measured: a folded `x + 33` in
//!   place of `(x + 32) + 1` cost a spill in a hot loop).
//!
//! The numbers are a model, not a schedule: a block is only rewritten when the model says
//! it got strictly cheaper, and the measured tables in docs/perf.md are the arbiter.

use crate::lang::{OpInfo, Sym};
use sir::{Opcode, Type};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostModel {
    Size,
    Cycles,
}

#[derive(Clone, Copy, Debug)]
pub struct Costs {
    pub model: CostModel,
    /// A constant in a register.
    pub konst: u64,
}

impl Costs {
    // TRLC-LINKS: REQ-TC-105
    pub fn new(model: CostModel) -> Costs {
        Costs {
            model,
            // A new constant is an `Rn = <data32>` and, once hoisted out of loops, a
            // register held for the whole function: in cycle terms it can cost a spill in
            // the hottest loop, so it is never cheap.
            konst: 10,
        }
    }

    // TRLC-LINKS: REQ-TC-105
    /// Whether operand `pos` with constant value `k` is an immediate of the selected
    /// instruction (no register needed).
    pub fn immediate(&self, s: &Sym, pos: usize, k: u32) -> bool {
        let Sym::Op(o) = s else {
            return false;
        };
        match o.op {
            Opcode::Shl | Opcode::Rotl | Opcode::Shr => pos == 1 && shift_imm(o.op, k),
            // `Rn = Rx + 1`, `Rn = Rx - 1` (PGR 11-13, 11-14).
            Opcode::Add | Opcode::Sub => pos == 1 && !o.sat && unit_imm(o.ty, k),
            // MODIFY (Ix, <data32>) or a load/store offset.
            Opcode::PtrAdd => pos == 1,
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-105
    /// The cost of one node without its operands. `ks` and `ts` are the operands'
    /// constants and types.
    pub fn node(&self, s: &Sym, ks: &[Option<u32>], ts: &[Type]) -> u64 {
        let o = match s {
            Sym::Leaf(..) => return 0,
            Sym::Const(..) => return self.konst,
            Sym::Opaque(..) => return 10,
            Sym::Op(o) => o,
        };
        let _ = ts;
        use Opcode::*;
        match o.op {
            Add | Sub | And | Or | Xor | Neg | Abs | Clip | Clz | Not | Min | Max => {
                self.alu_cost(o)
            }
            Mul | Shl | Rotl | Shr => self.mul_shift_cost(o, ks),
            _ => self.other_cost(o, ks),
        }
    }

    // TRLC-LINKS: REQ-TC-105
    fn cycles(&self) -> bool {
        self.model == CostModel::Cycles
    }

    // TRLC-LINKS: REQ-TC-105
    fn alu(&self) -> u64 {
        if self.cycles() {
            9
        } else {
            10
        }
    }

    // TRLC-LINKS: REQ-TC-105
    /// ALUSAT on and off around the operation; unsigned saturation through the carry:
    /// limit constant, operation, conditional move.
    fn alu_cost(&self, o: &OpInfo) -> u64 {
        let unsigned = matches!(o.ty, Type::U32 | Type::UQ32);
        match o.op {
            Opcode::Not if o.ty == Type::I1 => 20,
            Opcode::Not => self.alu(),
            Opcode::Min | Opcode::Max if unsigned => 30,
            Opcode::Min | Opcode::Max => self.alu(),
            _ if o.sat => 30,
            _ => self.alu(),
        }
    }

    // TRLC-LINKS: REQ-TC-105
    fn mul_shift_cost(&self, o: &OpInfo, ks: &[Option<u32>]) -> u64 {
        let mul = if self.cycles() { 9 } else { 10 };
        let shift = if self.cycles() { 11 } else { 10 };
        let by_const = ks.get(1).copied().flatten().is_some();
        match o.op {
            Opcode::Mul if o.sat => 2 * mul,
            Opcode::Mul => mul,
            Opcode::Shr if !by_const => shift + self.alu(),
            _ => shift,
        }
    }

    // TRLC-LINKS: REQ-TC-105
    fn other_cost(&self, o: &OpInfo, ks: &[Option<u32>]) -> u64 {
        let by_const = ks.get(1).copied().flatten().is_some();
        match o.op {
            // A compare used by a select or branch is one COMP; select is a move plus a
            // conditional move.
            Opcode::Cmp => 10,
            Opcode::Select => 20,
            Opcode::Conv if o.ty == Type::I1 => 30,
            Opcode::Conv | Opcode::Bitcast => 5,
            Opcode::PtrAdd if by_const => 5,
            Opcode::PtrDiff => self.alu(),
            _ => 10,
        }
    }
}

// TRLC-LINKS: REQ-TC-105
/// `Rn = LSHIFT/ASHIFT/ROT Rx BY <data8>` (PGR 11-58..11-62).
fn shift_imm(op: Opcode, k: u32) -> bool {
    let range = if op == Opcode::Shr {
        -127..=128
    } else {
        -128..=127
    };
    range.contains(&(k as i32))
}

// TRLC-LINKS: REQ-TC-105
/// `+1` or `-1` of a 32-bit integer.
fn unit_imm(t: Type, k: u32) -> bool {
    matches!(t, Type::I32 | Type::U32) && matches!(k as i32, 1 | -1)
}
