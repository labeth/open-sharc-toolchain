// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The kernel description: the engine's input contract (docs/design/ksyn.md section 3).
//!
//! A description is a sequential program for one iteration of a counted loop plus the memory
//! it touches. Loads return the last value stored to the word in program order (this or an
//! earlier iteration); the engine derives every dependence from that order.

use std::fmt;

/// Which data bus (and so which memory block) a region's accesses use.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bus {
    /// DM bus, DAG1, block 1 (`.data`).
    Dm,
    /// PM bus, DAG2, block 2 (`.pmdata`).
    Pm,
    /// The engine chooses (per access for tables, per region otherwise).
    Any,
}

/// How a region's words are laid out and how they move between iterations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionKind {
    /// Read-only in the kernel, filled by setup code; the engine orders the words.
    Table,
    /// Per-instance state read and written by the kernel; the engine orders the words.
    Record,
    /// Engine-private words (spill slots, REQ-TC-843): every load of a word reads a store of
    /// the same iteration, so the words carry nothing between iterations or calls and are
    /// not part of the kernel's result; no guard routine reads or writes them. The engine
    /// orders the words.
    Scratch,
    /// Words at producer-given offsets.
    Fixed,
    /// An external array advancing by `step` words per iteration; `circ`: the pointer wraps
    /// at the iteration count (a SIMD pair access of the last iteration reads the first word).
    Stream { step: i32, circ: bool },
    /// A circular window of `len` words advancing by `step` words per iteration.
    Ring { len: u32, step: i32 },
}

/// A memory region of the kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    pub name: String,
    pub kind: RegionKind,
    pub bus: Bus,
}

/// A word pair (SIMD) or word (SISD) of a region.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Obj {
    pub region: usize,
    pub name: String,
    /// Word offset for fixed, stream and ring regions; the engine chooses it otherwise.
    pub at: Option<u32>,
    /// What the lanes of a table entry hold: references the producer resolves. A standalone
    /// producer's setup function copies them as C expressions; a compiler names its own values
    /// (`%12`) and fills the words itself from `Kernel::setup` (the engine never reads them).
    pub x: Option<String>,
    pub y: Option<String>,
    /// The setup expressions are integers (the words hold their bits).
    pub int: bool,
}

/// Operation codes of compute statements. Float ops are SHARC float ops (RND32), integer
/// ops SHARC fixed-point ALU ops.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Opc {
    FMul,
    FAdd,
    FSub,
    FMin,
    FMax,
    FAbs,
    /// Lane exchange: x <- y, y <- x (`Rn = Sm` in SIMD mode).
    Swap,
    /// Dual add/subtract: two results, a + b and a - b.
    FAddSub,
    /// `FLOAT a BY b` (b an integer scale register, 0 for a plain conversion).
    FloatBy,
    Trunc,
    IAdd,
    ISub,
    IAnd,
    /// Integer multiply, the low 32 bits of the product (`Rn = Rx * Ry (SSI)`).
    IMul,
    IMin,
    IMax,
    /// `RECIPS a`: the reciprocal seed (PGR 11-41), the first step of a division.
    Recips,
    /// A register copy (`Rn = Rx`, both lanes).
    Copy,
    /// `sel a b c d`: `c` where `a CMP b` holds, else `d` (float compare when `float`).
    Sel {
        float: bool,
        cmp: Cmp,
    },
}

/// The comparison of a select.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Cmp {
    // TRLC-LINKS: REQ-TC-787
    /// The operands of the compare and the condition tested after it for `a CMP b`: a float
    /// compare is tested only with EQ, NE, LT and LE (an unordered compare clears AZ and AN,
    /// so `>` and `>=` exchange the operands), an integer one with any condition.
    pub fn order(self, float: bool) -> (bool, Cmp) {
        match self {
            Cmp::Gt if float => (true, Cmp::Lt),
            Cmp::Ge if float => (true, Cmp::Le),
            c => (false, c),
        }
    }
    // TRLC-LINKS: REQ-TC-787
    /// The SHARC condition mnemonic.
    pub fn cc(self) -> &'static str {
        match self {
            Cmp::Eq => "EQ",
            Cmp::Ne => "NE",
            Cmp::Lt => "LT",
            Cmp::Le => "LE",
            Cmp::Gt => "GT",
            Cmp::Ge => "GE",
        }
    }
}

/// (name, opcode, operand count, result count) of every opcode.
const OPCODES: [(&str, Opc, usize, usize); 30] = [
    ("fmul", Opc::FMul, 2, 1),
    ("fadd", Opc::FAdd, 2, 1),
    ("fsub", Opc::FSub, 2, 1),
    ("fmin", Opc::FMin, 2, 1),
    ("fmax", Opc::FMax, 2, 1),
    ("fabs", Opc::FAbs, 1, 1),
    ("swap", Opc::Swap, 1, 1),
    ("faddsub", Opc::FAddSub, 2, 2),
    ("floatby", Opc::FloatBy, 2, 1),
    ("trunc", Opc::Trunc, 1, 1),
    ("iadd", Opc::IAdd, 2, 1),
    ("isub", Opc::ISub, 2, 1),
    ("iand", Opc::IAnd, 2, 1),
    ("imul", Opc::IMul, 2, 1),
    ("imin", Opc::IMin, 2, 1),
    ("imax", Opc::IMax, 2, 1),
    ("recips", Opc::Recips, 1, 1),
    ("copy", Opc::Copy, 1, 1),
    (
        "fsel.eq",
        Opc::Sel {
            float: true,
            cmp: Cmp::Eq,
        },
        4,
        1,
    ),
    (
        "fsel.ne",
        Opc::Sel {
            float: true,
            cmp: Cmp::Ne,
        },
        4,
        1,
    ),
    (
        "fsel.lt",
        Opc::Sel {
            float: true,
            cmp: Cmp::Lt,
        },
        4,
        1,
    ),
    (
        "fsel.le",
        Opc::Sel {
            float: true,
            cmp: Cmp::Le,
        },
        4,
        1,
    ),
    (
        "fsel.gt",
        Opc::Sel {
            float: true,
            cmp: Cmp::Gt,
        },
        4,
        1,
    ),
    (
        "fsel.ge",
        Opc::Sel {
            float: true,
            cmp: Cmp::Ge,
        },
        4,
        1,
    ),
    (
        "isel.eq",
        Opc::Sel {
            float: false,
            cmp: Cmp::Eq,
        },
        4,
        1,
    ),
    (
        "isel.ne",
        Opc::Sel {
            float: false,
            cmp: Cmp::Ne,
        },
        4,
        1,
    ),
    (
        "isel.lt",
        Opc::Sel {
            float: false,
            cmp: Cmp::Lt,
        },
        4,
        1,
    ),
    (
        "isel.le",
        Opc::Sel {
            float: false,
            cmp: Cmp::Le,
        },
        4,
        1,
    ),
    (
        "isel.gt",
        Opc::Sel {
            float: false,
            cmp: Cmp::Gt,
        },
        4,
        1,
    ),
    (
        "isel.ge",
        Opc::Sel {
            float: false,
            cmp: Cmp::Ge,
        },
        4,
        1,
    ),
];

impl Opc {
    // TRLC-LINKS: REQ-TC-780
    /// The opcode of a description keyword.
    pub fn parse(s: &str) -> Option<Opc> {
        OPCODES.iter().find(|e| e.0 == s).map(|e| e.1)
    }
    // TRLC-LINKS: REQ-TC-780
    /// The keyword of the opcode.
    pub fn name(self) -> &'static str {
        Self::entry(self).0
    }
    // TRLC-LINKS: REQ-TC-780
    /// (operands, results).
    pub fn arity(self) -> (usize, usize) {
        let e = Self::entry(self);
        (e.2, e.3)
    }
    // TRLC-LINKS: REQ-TC-780
    fn entry(self) -> &'static (&'static str, Opc, usize, usize) {
        OPCODES
            .iter()
            .find(|e| e.1 == self)
            .expect("every opcode is in OPCODES")
    }
}

/// How a guard's kernel tracks hot iterations between fires (REQ-TC-939): none, an
/// elapsed iteration count passed to the routine and returned in R0, or that plus an
/// integer table word `budget` that clamps each segment and forces a fire when it runs
/// out.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Track {
    #[default]
    None,
    Elapsed,
    Budget(usize),
}

/// Branch conditions a guard may test (on the ALU flags of its value: AN the sign, AZ
/// zero; of a fixed-point result, bit 31 and all bits clear).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cond {
    Le,
    Lt,
    Eq,
    Ne,
}

/// One statement of the iteration, in program order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// `v = load OBJ [bcast]`: both lanes of the pair, or the word broadcast to both lanes.
    Load { dst: usize, obj: usize, bcast: bool },
    /// `v = load R@K idx i span N`: the word `K + i` of a stream region that does not move
    /// (`step=0`) or of a ring (from its base), `0 <= i < N` an integer value (single lane).
    Gather {
        dst: usize,
        obj: usize,
        idx: usize,
        span: u32,
    },
    /// `store R@K idx i span N v`: `v` to the word `K + i` of a still stream region or of a
    /// ring (from the ring's base, not its moving place), `0 <= i < N` (single lane).
    Scatter {
        src: usize,
        obj: usize,
        idx: usize,
        span: u32,
    },
    /// `store OBJ v [swap] [junky] [keepx] [lane=x|y]`: `swap` stores (y, x); `junky`: the
    /// y-lane word is overwritten by the next iteration, and the last iteration stores the x
    /// lane only; `keepx`: the x lane runs one iteration ahead, and the last iteration leaves
    /// the x word as the one before stored it; `lane` (0: x, 1: y): only that lane's value
    /// to that lane's word, the other word untouched (lanes 2).
    Store {
        src: usize,
        obj: usize,
        swap: bool,
        junk_y: bool,
        keep_x: bool,
        lane: Option<u8>,
    },
    /// `d.. = opc s..`.
    Op {
        opc: Opc,
        dsts: Vec<usize>,
        srcs: Vec<usize>,
    },
    /// `guard call|exit SYM if COND on v keep a,b`: call the routine when the condition holds
    /// on the flags `v` set (x lane); the `keep` values are readable in registers by it.
    Guard {
        sym: String,
        cond: Cond,
        on: usize,
        keep: Vec<usize>,
        /// Objects the called routine may store to (`None`: any; the next pass's memory
        /// accesses then all wait for the call).
        writes: Option<Vec<usize>>,
        /// `reads OBJ,...`: a residual call (docs/design/ksyn.md 3.7), placed after every
        /// access of the objects its routine reads or writes; the routine touches only the
        /// words of those objects its own iteration accesses (`writes` absent: every object
        /// may be written). `None`: the routine may read anything (the barrier form).
        reads: Option<Vec<usize>>,
        /// `guard exit`: on fire the kernel leaves its loop before any store of the
        /// iteration, the routine runs the exact iteration, and the kernel enters again
        /// with the iterations left (docs/design/ksyn.md 3.6).
        exit: bool,
        /// Elapsed hot-iteration tracking and optional deadline budget word (REQ-TC-939).
        track: Track,
        /// `leave OBJ`: after a fire, the kernel leaves at the sample boundary when the
        /// word's bit 31 is set, the samples left in its `left` word (REQ-TC-1100).
        leave: Option<usize>,
    },
}

/// A residual guard call (docs/design/ksyn.md 3.7).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Residual {
    /// The guard's statement.
    pub at: usize,
    /// Objects the routine reads (scratch aside).
    pub reads: Vec<usize>,
    /// Objects the routine writes (scratch aside).
    pub writes: Vec<usize>,
}

impl Residual {
    // TRLC-LINKS: REQ-TC-858
    /// Whether the routine reads or writes object `obj`.
    pub fn touches(&self, obj: usize) -> bool {
        self.reads.contains(&obj) || self.writes.contains(&obj)
    }
}

/// A value held in a fixed register for the whole kernel (both lanes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pin {
    pub val: usize,
    pub reg: u8,
    pub init: String,
}

/// A kernel description.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Desc {
    pub name: String,
    /// 2: SIMD over a lane pair, 1: SISD.
    pub lanes: u8,
    pub regions: Vec<Region>,
    pub objs: Vec<Obj>,
    pub pins: Vec<Pin>,
    /// Value names (indices are value ids).
    pub vals: Vec<String>,
    pub stmts: Vec<Stmt>,
    /// Statements run once before the loop, in SISD (lane x; a pair object is its x word).
    pub once: Vec<Stmt>,
    /// The C parameter declaration of the setup function that fills the tables (`setup`).
    pub setup: Option<String>,
    /// The guard's routine, when the description gives it.
    pub routine: Option<crate::routine::Routine>,
}

/// A description error: line number (1-based, 0 for whole-description checks) and reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DescError {
    pub line: usize,
    pub msg: String,
}

impl fmt::Display for DescError {
    // TRLC-LINKS: REQ-TC-780
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.msg)
    }
}

impl Desc {
    // TRLC-LINKS: REQ-TC-780
    /// Index of the region `name`.
    pub fn region(&self, name: &str) -> Option<usize> {
        self.regions.iter().position(|r| r.name == name)
    }
    // TRLC-LINKS: REQ-TC-780
    /// Index of the object `name` of region `region`.
    pub fn obj(&self, region: usize, name: &str) -> Option<usize> {
        self.objs
            .iter()
            .position(|o| o.region == region && o.name == name)
    }
    // TRLC-LINKS: REQ-TC-780
    /// Index of the value `name`.
    pub fn val(&self, name: &str) -> Option<usize> {
        self.vals.iter().position(|v| v == name)
    }
    // TRLC-LINKS: REQ-TC-780
    /// The full name `REGION.OBJ` of an object.
    pub fn obj_name(&self, obj: usize) -> String {
        let o = &self.objs[obj];
        format!("{}.{}", self.regions[o.region].name, o.name)
    }
    // TRLC-LINKS: REQ-TC-843
    /// Whether object `obj` is a scratch word (engine-private, [`RegionKind::Scratch`]).
    pub fn scratch(&self, obj: usize) -> bool {
        self.regions[self.objs[obj].region].kind == RegionKind::Scratch
    }
    // TRLC-LINKS: REQ-TC-820
    /// Whether the guard is an exit (docs/design/ksyn.md 3.6).
    pub fn exit_guard(&self) -> bool {
        self.stmts
            .iter()
            .any(|s| matches!(s, Stmt::Guard { exit: true, .. }))
    }

    // TRLC-LINKS: REQ-TC-939
    /// The guard's elapsed / budget tracking mode (`Track::None` without a guard or without
    /// `elapsed` / `budget`).
    pub fn track(&self) -> Track {
        self.stmts
            .iter()
            .find_map(|s| match s {
                Stmt::Guard { track, .. } => Some(*track),
                _ => None,
            })
            .unwrap_or(Track::None)
    }

    // TRLC-LINKS: REQ-TC-939
    /// The integer table object holding the segment budget, if the guard declares `budget`.
    pub fn budget(&self) -> Option<usize> {
        match self.track() {
            Track::Budget(o) => Some(o),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-1100
    /// The table object whose bit 31, after a fire, makes the kernel leave (`leave OBJ`).
    pub fn leave(&self) -> Option<usize> {
        self.stmts.iter().find_map(|s| match s {
            Stmt::Guard { leave, .. } => *leave,
            _ => None,
        })
    }

    // TRLC-LINKS: REQ-TC-1105
    /// The description without its `leave` clause (the search's cache key: `leave` changes
    /// only the fire code, so the schedules of both replay).
    pub fn without_leave(&self) -> Desc {
        let mut d = self.clone();
        for s in &mut d.stmts {
            if let Stmt::Guard { leave, .. } = s {
                *leave = None;
            }
        }
        d
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-939
    /// Whether firing the guard leaves the loop and re-enters at the next iteration: true
    /// for `guard exit` and for any guard that tracks `elapsed` or `budget`.
    pub fn exits_on_fire(&self) -> bool {
        self.exit_guard() || self.track() != Track::None
    }

    // TRLC-LINKS: REQ-TC-902
    /// Whether the guard calls a routine the description does not give (a residual call's
    /// callee, which may change any status the ABI lets it).
    pub fn calls_out(&self) -> bool {
        let call = (self.stmts.iter()).any(|s| matches!(s, Stmt::Guard { exit: false, .. }));
        call && self.routine.is_none()
    }

    // TRLC-LINKS: REQ-TC-858
    /// The residual guard call (`reads` given, docs/design/ksyn.md 3.7): its statement and
    /// the objects its routine reads and writes (scratch aside; `writes` absent: all).
    pub fn residual(&self) -> Option<Residual> {
        self.stmts.iter().enumerate().find_map(|(at, s)| match s {
            Stmt::Guard {
                reads: Some(r),
                writes,
                exit: false,
                ..
            } => {
                let all = || (0..self.objs.len()).collect();
                let live = |v: Vec<usize>| v.into_iter().filter(|&o| !self.scratch(o)).collect();
                Some(Residual {
                    at,
                    reads: live(r.clone()),
                    writes: live(writes.clone().unwrap_or_else(all)),
                })
            }
            _ => None,
        })
    }

    // TRLC-LINKS: REQ-TC-780
    /// Whether a pin defines value `v`.
    pub fn is_pinned(&self, v: usize) -> bool {
        self.pins.iter().any(|p| p.val == v)
    }
}
