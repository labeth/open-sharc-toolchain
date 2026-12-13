// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Routines (docs/design/ksyn.md section 3.4): the out-of-line code a kernel's guard calls,
//! as blocks of SISD statements on variables ending in a branch, a jump or the return.
//!
//! A routine reads the kernel's objects (one lane each: `REGION.OBJ.x|y`), its stream
//! words of the iteration at the call, its ring words `back K` iterations, the guard's kept
//! values (`keep NAME x|y`), the iteration number (`iter`) and its own words: `table` words
//! filled by the setup code and `state` words kept between calls. A variable may be
//! assigned in several blocks; its type (float or integer) is the same at every definition.

/// The type of a variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    F,
    I,
}

/// A word of the routine's own block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Word {
    pub name: String,
    /// A table word (setup code fills it from `expr`); else a state word (`expr`: its
    /// value after clearing, 0 without).
    pub table: bool,
    pub expr: Option<String>,
    pub int: bool,
}

/// Where a load or store goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// A word of the routine's block.
    Word(usize),
    /// One lane of a kernel object (stream objects: of the iteration at the call).
    Obj { obj: usize, lane: u8 },
    /// One lane of a ring object `back` iterations before the one at the call.
    Ring { obj: usize, lane: u8, back: u32 },
}

/// Operations on variables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ROp {
    FMul,
    FAdd,
    FSub,
    FMin,
    FMax,
    FAbs,
    FNeg,
    /// Integer to float (round to nearest).
    Float,
    /// Float to integer, toward zero.
    Trunc,
    IAdd,
    ISub,
    IAnd,
    IOr,
    /// Set or clear bit K.
    BSet(u8),
    BClr(u8),
    /// Correctly rounded float division (the run-time `__sharc_fdiv`).
    FDiv,
}

/// (keyword, op, operands, result type); bit ops take their bit number after the operand.
const ROPS: [(&str, ROp, usize, Ty); 16] = [
    ("fmul", ROp::FMul, 2, Ty::F),
    ("fadd", ROp::FAdd, 2, Ty::F),
    ("fsub", ROp::FSub, 2, Ty::F),
    ("fmin", ROp::FMin, 2, Ty::F),
    ("fmax", ROp::FMax, 2, Ty::F),
    ("fabs", ROp::FAbs, 1, Ty::F),
    ("fneg", ROp::FNeg, 1, Ty::F),
    ("float", ROp::Float, 1, Ty::F),
    ("trunc", ROp::Trunc, 1, Ty::I),
    ("iadd", ROp::IAdd, 2, Ty::I),
    ("isub", ROp::ISub, 2, Ty::I),
    ("iand", ROp::IAnd, 2, Ty::I),
    ("ior", ROp::IOr, 2, Ty::I),
    ("bset", ROp::BSet(0), 1, Ty::I),
    ("bclr", ROp::BClr(0), 1, Ty::I),
    ("fdiv", ROp::FDiv, 2, Ty::F),
];

impl ROp {
    // TRLC-LINKS: REQ-TC-785
    /// The op of keyword `s` (bit ops with bit 0), its operand count and result type.
    pub fn parse(s: &str) -> Option<(ROp, usize, Ty)> {
        ROPS.iter().find(|e| e.0 == s).map(|e| (e.1, e.2, e.3))
    }
    // TRLC-LINKS: REQ-TC-785
    /// The keyword of the op.
    pub fn name(self) -> &'static str {
        let key = match self {
            ROp::BSet(_) => ROp::BSet(0),
            ROp::BClr(_) => ROp::BClr(0),
            o => o,
        };
        ROPS.iter().find(|e| e.1 == key).map_or("?", |e| e.0)
    }
}

/// A branch or select condition on the flags of `a - b` (`b` given) or of `a`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RCond {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// Bit K of the integer `a` is set / clear.
    Set(u8),
    Clr(u8),
}

/// A condition and its operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Test {
    pub cond: RCond,
    pub a: usize,
    pub b: Option<usize>,
}

/// One statement of a block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RStmt {
    /// `v = const C`: the bits of a float or integer literal.
    Const {
        dst: usize,
        bits: u32,
    },
    /// `v = keep NAME x|y`: a lane of a value the guard keeps in a register.
    Keep {
        dst: usize,
        val: usize,
        lane: u8,
    },
    /// `v = iter`: the iteration number at the call.
    Iter {
        dst: usize,
    },
    Load {
        dst: usize,
        at: Place,
    },
    Store {
        at: Place,
        src: usize,
    },
    Op {
        op: ROp,
        dst: usize,
        srcs: Vec<usize>,
    },
    /// `v = sel TEST then a else b`.
    Sel {
        dst: usize,
        test: Test,
        a: usize,
        b: usize,
    },
}

/// How a block ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    Jump(usize),
    Br { test: Test, t: usize, f: usize },
    Return,
}

/// A block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RBlock {
    pub name: String,
    pub stmts: Vec<RStmt>,
    pub exit: Exit,
}

/// A routine: the symbol the guard calls, its words, variables and blocks (the first is
/// the entry).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Routine {
    pub sym: String,
    pub words: Vec<Word>,
    pub vars: Vec<String>,
    pub tys: Vec<Ty>,
    pub blocks: Vec<RBlock>,
}

impl Routine {
    // TRLC-LINKS: REQ-TC-785
    /// The variable a statement defines.
    pub fn def(s: &RStmt) -> Option<usize> {
        match s {
            RStmt::Const { dst, .. }
            | RStmt::Keep { dst, .. }
            | RStmt::Iter { dst }
            | RStmt::Load { dst, .. }
            | RStmt::Op { dst, .. }
            | RStmt::Sel { dst, .. } => Some(*dst),
            RStmt::Store { .. } => None,
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// The variables a statement reads.
    pub fn uses(s: &RStmt) -> Vec<usize> {
        match s {
            RStmt::Store { src, .. } => vec![*src],
            RStmt::Op { srcs, .. } => srcs.clone(),
            RStmt::Sel { test, a, b, .. } => {
                let mut v = test_uses(test);
                v.extend([*a, *b]);
                v
            }
            _ => Vec::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// The variables an exit reads.
    pub fn exit_uses(e: &Exit) -> Vec<usize> {
        match e {
            Exit::Br { test, .. } => test_uses(test),
            _ => Vec::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// The successor blocks of block `b`.
    pub fn succs(&self, b: usize) -> Vec<usize> {
        match self.blocks[b].exit {
            Exit::Jump(t) => vec![t],
            Exit::Br { t, f, .. } => vec![t, f],
            Exit::Return => Vec::new(),
        }
    }
}

// TRLC-LINKS: REQ-TC-785
/// The variables a test reads.
pub fn test_uses(t: &Test) -> Vec<usize> {
    let mut v = vec![t.a];
    v.extend(t.b);
    v
}
