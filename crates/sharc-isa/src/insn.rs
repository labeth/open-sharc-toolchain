// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! Instruction forms (PGR ch. 10) as a table, and the typed instruction built from them.
//!
//! Decoding finds the one form whose fixed bits match, extracts its fields into a [`Fields`]
//! vector and builds an [`Insn`]. Encoding goes the other way through the same table:
//! [`Insn::fields`] produces the field values and [`Form::pack`] places them. Bits a form neither
//! fixes nor uses (reserved) are kept in [`Insn::reserved`], so `encode(decode(w)) == w` for
//! every word that decodes.
//!
//! VISA instructions (short-word space, ADSP-214xx) are handled in a 48-bit frame, MSB-aligned
//! (PGR 10-1): a 32-bit form occupies bits 47-16 and a 16-bit form bits 47-32.

use crate::compute::{Compute, ShiftImm, ShortCompute};
use crate::cond::Cond;
use crate::ureg::Ureg;

/// Code space an instruction is fetched from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Space {
    /// Normal-word (48-bit) instruction space: ISA forms only.
    Isa,
    /// Short-word space: VISA, 16/32/48-bit forms (PGR 10-1).
    Visa,
}

/// Instruction fields. Each field has one meaning across all forms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum F {
    Cond,
    Term,
    Comp,
    Short,
    Dataex,
    /// Move: direction (1 = register to memory).
    D,
    /// Move: index register, low 3 bits.
    I,
    /// Move: modify register, low 3 bits.
    M,
    /// Move/DAG select (0 = DAG1/DM, 1 = DAG2/PM).
    G,
    /// Move: 1 = post-modify with update, 0 = pre-modify.
    U,
    /// Move: forced long word.
    L,
    Ureg,
    Dreg,
    Data6,
    Data7,
    Data16,
    Data32,
    Addr32,
    /// Type 1 PM move: direction, I, M (low 3 bits, DAG2), DREG.
    D2,
    I2,
    M2,
    Dreg2,
    /// Branch: B (call), A (loop abort), J (delayed), E (else), CI, LR.
    B,
    A,
    J,
    E,
    Ci,
    Lr,
    /// Indirect branch I/M, low 3 bits (DAG2).
    BrI,
    BrM,
    Addr24,
    Rel24,
    Rel6,
    SrcHi,
    SrcLo,
    Dst,
    Cdreg,
    Is,
    IdIs,
    /// Type 7 modify register, low 3 bits.
    Mm,
    Br,
    Count16,
    Bop,
    Sreg,
    /// Type 20 stack bits LPU LPO SPU SPO PPU PPO FC (bits 39-33).
    Stack,
    /// SHARC+ sub-word access bits x and w (PRM 14-18, 14-23, 14-31, 16-5) and the exclusive
    /// access bit (PRM 14-23, 16-5).
    X,
    W,
    Ex,
    /// SHARC+ type 7d: B register instead of I register, word to byte (PRM 14-52).
    Breg,
    Toby,
}
pub const NF: usize = F::Toby as usize + 1;

/// Field values, indexed by `F as usize`.
pub type Fields = [u32; NF];

/// What an instruction does besides compute and data moves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    /// Compute and/or data moves only (types 1, 2, 3, 4, 6, 14, 15, 16).
    Plain,
    /// Type 5: `dst = src`.
    UregMove {
        dst: Ureg,
        src: Ureg,
    },
    /// Type 5: `Rd <-> Sc`.
    Swap {
        dreg: u8,
        cdreg: u8,
    },
    /// Type 7 (`m` = M register) and type 19 (`imm`): `[Id =] MODIFY|BITREV(Is, m|imm)`.
    /// Register numbers are absolute (0-15).
    Modify {
        is: u8,
        id: u8,
        m: Option<u8>,
        imm: i32,
        bitrev: bool,
    },
    /// Types 8, 9, 10.
    Branch {
        call: bool,
        la: bool,
        db: bool,
        ci: bool,
        els: bool,
        target: Target,
    },
    /// Type 11.
    Return {
        rti: bool,
        db: bool,
        lr: bool,
        els: bool,
    },
    /// Type 12 (`count` set) and 13. `target` is PC-relative.
    Do {
        count: Option<LoopCount>,
        term: Cond,
        rel: i32,
    },
    /// Type 17: `dst = data`.
    LoadImm {
        dst: Ureg,
        data: u32,
    },
    /// Type 18: `BIT op sreg data`.
    Bit {
        op: BitOp,
        sreg: Ureg,
        data: u32,
    },
    /// Type 20.
    Stack(StackOps),
    Nop,
    Idle,
    EmuIdle,
    /// Type 25.
    Cjump(Target),
    Rframe,
}

/// Loop count source of type 12.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LoopCount {
    Imm(u16),
    Ureg(Ureg),
}

/// Branch target.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    Abs(u32),
    /// PC-relative, signed offset in instruction-space address units.
    Rel(i32),
    /// `(Mm, Ii)`: absolute register numbers (8-15).
    Indirect {
        i: u8,
        m: u8,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BitOp {
    Set,
    Clr,
    Tgl,
    Tst,
    Xor,
}
impl BitOp {
    // TRLC-LINKS: REQ-TC-002
    fn code(self) -> u32 {
        match self {
            BitOp::Set => 0,
            BitOp::Clr => 1,
            BitOp::Tgl => 2,
            BitOp::Tst => 4,
            BitOp::Xor => 5,
        }
    }
    // TRLC-LINKS: REQ-TC-001
    fn from_code(c: u32) -> Option<BitOp> {
        Some(match c {
            0 => BitOp::Set,
            1 => BitOp::Clr,
            2 => BitOp::Tgl,
            4 => BitOp::Tst,
            5 => BitOp::Xor,
            _ => return None,
        })
    }
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    pub fn name(self) -> &'static str {
        match self {
            BitOp::Set => "SET",
            BitOp::Clr => "CLR",
            BitOp::Tgl => "TGL",
            BitOp::Tst => "TST",
            BitOp::Xor => "XOR",
        }
    }
}

/// Type 20 operations (PGR 10-26).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct StackOps {
    pub push_loop: bool,
    pub pop_loop: bool,
    pub push_sts: bool,
    pub pop_sts: bool,
    pub push_pc: bool,
    pub pop_pc: bool,
    pub flush_cache: bool,
}
impl StackOps {
    // TRLC-LINKS: REQ-TC-001
    fn from_bits(v: u32) -> StackOps {
        StackOps {
            push_loop: v & 64 != 0,
            pop_loop: v & 32 != 0,
            push_sts: v & 16 != 0,
            pop_sts: v & 8 != 0,
            push_pc: v & 4 != 0,
            pop_pc: v & 2 != 0,
            flush_cache: v & 1 != 0,
        }
    }
    // TRLC-LINKS: REQ-TC-002
    fn bits(self) -> u32 {
        (self.push_loop as u32) << 6
            | (self.pop_loop as u32) << 5
            | (self.push_sts as u32) << 4
            | (self.pop_sts as u32) << 3
            | (self.push_pc as u32) << 2
            | (self.pop_pc as u32) << 1
            | self.flush_cache as u32
    }
}

/// Memory address of a data move. Register numbers are absolute (I0-I15, M0-M15).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Addr {
    /// `(Ii, Mm)`: address Ii, then Ii += Mm.
    Post { i: u8, m: u8 },
    /// `(Mm, Ii)`: address Ii + Mm, no update.
    Pre { i: u8, m: u8 },
    /// `(Ii, imm)`: address Ii, then Ii += imm.
    PostImm { i: u8, imm: i32 },
    /// `(imm, Ii)`: address Ii + imm, no update.
    PreImm { i: u8, imm: i32 },
    /// Absolute address (type 14).
    Abs(u32),
}
impl Addr {
    // TRLC-LINKS: REQ-TC-001
    pub fn ireg(self) -> Option<u8> {
        match self {
            Addr::Post { i, .. }
            | Addr::Pre { i, .. }
            | Addr::PostImm { i, .. }
            | Addr::PreImm { i, .. } => Some(i),
            Addr::Abs(_) => None,
        }
    }
}

/// Register or immediate side of a move.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MoveReg {
    Reg(Ureg),
    /// Type 16 immediate store (`DM(Ii, Mm) = data`).
    Imm(u32),
}

/// One data move.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Move {
    /// PM bus / DAG2 (else DM bus / DAG1).
    pub pm: bool,
    /// Register (or immediate) to memory.
    pub write: bool,
    pub addr: Addr,
    pub reg: MoveReg,
    /// `(LW)` forced long word.
    pub lw: bool,
}

/// Compute part of an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    None,
    Compute(Compute),
    Short(ShortCompute),
    ShiftImm(ShiftImm),
}

/// Identifies a form: PGR type number and size letter, plus a variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FormId {
    T1a,
    T1b,
    T2a,
    T2b,
    T2c,
    T3a,
    T3b,
    T3c,
    T4a,
    T4b,
    T5a,
    T5b,
    T5SwapA,
    T5SwapB,
    T6a,
    /// Type 6 without data move (encoding inferred: PGR 10-11 draws the move form twice).
    T6aNoMove,
    T7a,
    T7b,
    T8a,
    T8aRel,
    T9a,
    T9aRel,
    T9b,
    T9bRel,
    T10a,
    T10aRel,
    T11aRts,
    T11aRti,
    T11cRts,
    T11cRti,
    T12a,
    T12aUreg,
    T13a,
    T14a,
    T15a,
    T15b,
    T16a,
    T16b,
    T17a,
    T17b,
    T18a,
    T19a,
    T20a,
    T21a,
    T21c,
    T22aIdle,
    T22aEmu,
    T22cIdle,
    T22cEmu,
    T25a,
    T25aRel,
    T25aRframe,
    T25cRframe,
    // SHARC+ only (crate::target): PRM ch. 14-17.
    /// Type 3b with the sub-word modifiers (bits 17-16 not both set).
    T3bBh,
    T3d,
    /// Type 4b with the sub-word modifiers (bits 18-16 not all set).
    T4bBh,
    T4d,
    T7d,
    T14d,
    /// Type 19a MODIFY with address scaling (`(SW)`, `(NW)`).
    T19aBh,
    /// SHARC+ EMUIDLE (bits 39 and 38 set).
    T22aEmuPlus,
    T26a,
}

/// Where a form may appear.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Spaces {
    Both,
    VisaOnly,
    IsaOnly,
}

/// One instruction form.
#[derive(Debug)]
pub struct Form {
    pub id: FormId,
    /// PGR type number (1-25).
    pub ty: u8,
    /// Size in 16-bit parcels (3 = 48-bit, 2 = 32-bit, 1 = 16-bit).
    pub size: u8,
    pub spaces: Spaces,
    /// Fixed bits (in the MSB-aligned 48-bit frame).
    pub mask: u64,
    pub value: u64,
    /// Bits that must also be zero when the form is fetched in VISA space (they select other
    /// VISA forms there, PGR 10-4).
    pub visa_zero: u64,
    /// (field, msb, lsb).
    pub fields: &'static [(F, u8, u8)],
    /// PGR page of the opcode drawing (`PRM ...` for SHARC+ forms).
    pub page: &'static str,
    /// The processor cores that have the form (crate::target).
    pub cores: Cores,
    /// Forms this one takes precedence over where both exist: a word that fits this form's
    /// fixed bits is not decoded as one of them (SHARC+ forms placed in opcode space a
    /// 2146x form covers with an undefined compute or reserved bits).
    pub shadows: &'static [FormId],
}

/// A set of processor cores (crate::target::Core), as bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Cores(pub u8);
impl Cores {
    /// The ADSP-214xx core (ADSP-2146x).
    pub const C214XX: Cores = Cores(1);
    /// The SHARC+ core (ADSP-2156x, ADSP-SC5xx/215xx).
    pub const PLUS: Cores = Cores(2);
    pub const ALL: Cores = Cores(3);
    // TRLC-LINKS: REQ-TC-001, REQ-TC-091
    pub const fn has(self, o: Cores) -> bool {
        self.0 & o.0 != 0
    }
}

// TRLC-LINKS: REQ-TC-001
const fn fm(hi: u8, lo: u8) -> u64 {
    ((1u64 << (hi - lo + 1)) - 1) << lo
}
// TRLC-LINKS: REQ-TC-001
/// Bits of the 48-bit frame an instruction of `size` parcels occupies.
pub const fn size_mask(size: u8) -> u64 {
    match size {
        1 => fm(47, 32),
        2 => fm(47, 16),
        _ => fm(47, 0),
    }
}

impl Form {
    // TRLC-LINKS: REQ-TC-001, REQ-TC-091
    /// The form decodes `w` in `space` on a core of `on`: its fixed bits match and no form of
    /// that core that shadows it matches.
    pub fn matches_on(&self, w: u64, space: Space, on: Cores) -> bool {
        self.cores.has(on) && self.matches(w, space) && !self.shadowed_on(w, space, on)
    }
    // TRLC-LINKS: REQ-TC-001, REQ-TC-091
    /// A form of a core `on` other than the 2146x that shadows this one matches `w`.
    fn shadowed_on(&self, w: u64, space: Space, on: Cores) -> bool {
        on != Cores::C214XX
            && FORMS
                .iter()
                .any(|g| g.cores.has(on) && g.shadows.contains(&self.id) && g.matches(w, space))
    }
    // TRLC-LINKS: REQ-TC-001
    fn matches(&self, w: u64, space: Space) -> bool {
        // In VISA space the 48-bit form of a type with a 32-bit form must not carry the b marker
        // (PGR 10-5: bits 22-16 = 0111111 select the b form).
        let marker = space == Space::Visa && self.has_b_form() && w & fm(22, 16) == B.2 << 16;
        self.in_space(space) && !marker && w & self.fixed_mask(space) == self.value
    }
    // TRLC-LINKS: REQ-TC-001
    /// The form may appear in `space`.
    fn in_space(&self, space: Space) -> bool {
        match self.spaces {
            Spaces::Both => true,
            Spaces::VisaOnly => space == Space::Visa,
            Spaces::IsaOnly => space == Space::Isa,
        }
    }
    // TRLC-LINKS: REQ-TC-001
    /// The bits that must equal the form's value in `space` (with the VISA-zero bits there).
    fn fixed_mask(&self, space: Space) -> u64 {
        if space == Space::Visa {
            self.mask | self.visa_zero
        } else {
            self.mask
        }
    }
    // TRLC-LINKS: REQ-TC-001
    fn has_b_form(&self) -> bool {
        use FormId::*;
        matches!(
            self.id,
            T1a | T3a | T4a | T5a | T5SwapA | T7a | T9a | T9aRel | T7d
        )
    }
    // TRLC-LINKS: REQ-TC-002
    /// Bits covered by fixed bits or fields (VISA-zero bits are reserved in ISA space).
    pub fn used_mask(&self) -> u64 {
        self.fields
            .iter()
            .fold(self.mask, |m, &(_, hi, lo)| m | fm(hi, lo))
    }
    // TRLC-LINKS: REQ-TC-002
    /// Reserved bits: inside the instruction, neither fixed nor a field.
    pub fn reserved_mask(&self) -> u64 {
        size_mask(self.size) & !self.used_mask()
    }
    // TRLC-LINKS: REQ-TC-001
    pub fn extract(&self, w: u64) -> Fields {
        let mut v = [0u32; NF];
        for &(f, hi, lo) in self.fields {
            v[f as usize] = ((w & fm(hi, lo)) >> lo) as u32;
        }
        v
    }
    // TRLC-LINKS: REQ-TC-002
    /// Place field values; values wider than their field are an error.
    pub fn pack(&self, v: &Fields) -> Result<u64, EncodeError> {
        let mut w = self.value;
        for &(f, hi, lo) in self.fields {
            let x = v[f as usize] as u64;
            if x > fm(hi - lo, 0) {
                return Err(EncodeError::FieldRange(f));
            }
            w |= x << lo;
        }
        Ok(w)
    }
}

macro_rules! form {
    ($id:ident, $ty:expr, $size:expr, $sp:ident, [$(($mhi:expr, $mlo:expr, $mv:expr)),*], $vz:expr, [$(($f:ident, $hi:expr, $lo:expr)),*], $page:expr) => {
        Form {
            id: FormId::$id,
            ty: $ty,
            size: $size,
            spaces: Spaces::$sp,
            mask: 0 $(| fm($mhi, $mlo))*,
            value: 0 $(| (($mv as u64) << $mlo))*,
            visa_zero: $vz,
            fields: &[$((F::$f, $hi, $lo)),*],
            page: $page,
            cores: Cores::ALL,
            shadows: &[],
        }
    };
    ($id:ident, $ty:expr, $size:expr, $sp:ident, [$(($mhi:expr, $mlo:expr, $mv:expr)),*], $vz:expr, [$(($f:ident, $hi:expr, $lo:expr)),*], $page:expr, $cores:ident, [$($sh:ident),*]) => {
        Form {
            id: FormId::$id,
            ty: $ty,
            size: $size,
            spaces: Spaces::$sp,
            mask: 0 $(| fm($mhi, $mlo))*,
            value: 0 $(| (($mv as u64) << $mlo))*,
            visa_zero: $vz,
            fields: &[$((F::$f, $hi, $lo)),*],
            page: $page,
            cores: Cores::$cores,
            shadows: &[$(FormId::$sh),*],
        }
    };
}

/// The marker of the 32-bit (b) forms of types 1, 3, 4, 5, 7, 9: bits 22-16 = 0111111 (PGR 10-5).
const B: (u8, u8, u64) = (22, 16, 0x3F);

/// All forms. Order does not matter: at most one form matches a word in a given space
/// (checked by a test).
pub static FORMS: &[Form] = &[
    // Group I (PGR 10-5..10-12)
    form!(
        T1a,
        1,
        3,
        Both,
        [(47, 45, 1)],
        0,
        [
            (D, 44, 44),
            (I, 43, 41),
            (M, 40, 38),
            (D2, 37, 37),
            (Dreg, 36, 33),
            (I2, 32, 30),
            (M2, 29, 27),
            (Dreg2, 26, 23),
            (Comp, 22, 0)
        ],
        "10-5"
    ),
    form!(
        T1b,
        1,
        2,
        VisaOnly,
        [(47, 45, 1), (B.0, B.1, B.2)],
        0,
        [
            (D, 44, 44),
            (I, 43, 41),
            (M, 40, 38),
            (D2, 37, 37),
            (Dreg, 36, 33),
            (I2, 32, 30),
            (M2, 29, 27),
            (Dreg2, 26, 23)
        ],
        "10-5"
    ),
    form!(
        T2a,
        2,
        3,
        Both,
        [(47, 40, 0x01)],
        fm(39, 39),
        [(Cond, 37, 33), (Comp, 22, 0)],
        "10-6"
    ),
    form!(
        T2b,
        2,
        2,
        VisaOnly,
        [(47, 39, 0x03)],
        0,
        [(Comp, 38, 16)],
        "10-6"
    ),
    form!(
        T2c,
        2,
        1,
        VisaOnly,
        [(47, 44, 0xC)],
        0,
        [(Short, 43, 32)],
        "10-6"
    ),
    form!(
        T3a,
        3,
        3,
        Both,
        [(47, 45, 2)],
        0,
        [
            (U, 44, 44),
            (I, 43, 41),
            (M, 40, 38),
            (Cond, 37, 33),
            (G, 32, 32),
            (D, 31, 31),
            (L, 30, 30),
            (Ureg, 29, 23),
            (Comp, 22, 0)
        ],
        "10-7"
    ),
    form!(
        T3b,
        3,
        2,
        VisaOnly,
        [(47, 45, 2), (B.0, B.1, B.2)],
        0,
        [
            (U, 44, 44),
            (I, 43, 41),
            (M, 40, 38),
            (Cond, 37, 33),
            (G, 32, 32),
            (D, 31, 31),
            (L, 30, 30),
            (Ureg, 29, 23)
        ],
        "10-7",
        ALL,
        [T3bBh]
    ),
    form!(
        T3c,
        3,
        1,
        VisaOnly,
        [(47, 44, 0x9), (36, 36, 1)],
        0,
        [(I, 43, 41), (M, 40, 38), (D, 37, 37), (Dreg, 35, 32)],
        "10-7"
    ),
    form!(
        T4a,
        4,
        3,
        Both,
        [(47, 44, 0x6)],
        0,
        [
            (I, 43, 41),
            (G, 40, 40),
            (D, 39, 39),
            (U, 38, 38),
            (Cond, 37, 33),
            (Data6, 32, 27),
            (Dreg, 26, 23),
            (Comp, 22, 0)
        ],
        "10-8"
    ),
    form!(
        T4b,
        4,
        2,
        VisaOnly,
        [(47, 44, 0x6), (B.0, B.1, B.2)],
        0,
        [
            (I, 43, 41),
            (G, 40, 40),
            (D, 39, 39),
            (U, 38, 38),
            (Cond, 37, 33),
            (Data6, 32, 27),
            (Dreg, 26, 23)
        ],
        "10-8",
        ALL,
        [T4bBh]
    ),
    form!(
        T5a,
        5,
        3,
        Both,
        [(47, 43, 0xE)],
        0,
        [
            (SrcHi, 42, 38),
            (Cond, 37, 33),
            (SrcLo, 32, 31),
            (Dst, 29, 23),
            (Comp, 22, 0)
        ],
        "10-9"
    ),
    form!(
        T5b,
        5,
        2,
        VisaOnly,
        [(47, 43, 0xE), (B.0, B.1, B.2)],
        0,
        [
            (SrcHi, 42, 38),
            (Cond, 37, 33),
            (SrcLo, 32, 31),
            (Dst, 29, 23)
        ],
        "10-10"
    ),
    form!(
        T5SwapA,
        5,
        3,
        Both,
        [(47, 43, 0xF)],
        0,
        [
            (Cdreg, 41, 38),
            (Cond, 37, 33),
            (Dreg, 26, 23),
            (Comp, 22, 0)
        ],
        "10-9"
    ),
    form!(
        T5SwapB,
        5,
        2,
        VisaOnly,
        [(47, 43, 0xF), (B.0, B.1, B.2)],
        0,
        [(Cdreg, 41, 38), (Cond, 37, 33), (Dreg, 26, 23)],
        "10-10"
    ),
    form!(
        T6a,
        6,
        3,
        Both,
        [(47, 44, 0x8)],
        0,
        [
            (I, 43, 41),
            (M, 40, 38),
            (Cond, 37, 33),
            (G, 32, 32),
            (D, 31, 31),
            (Dataex, 30, 27),
            (Dreg, 26, 23),
            (Comp, 22, 0)
        ],
        "10-11"
    ),
    form!(
        T6aNoMove,
        6,
        3,
        Both,
        [(47, 40, 0x02)],
        0,
        [(Cond, 37, 33), (Dataex, 30, 27), (Comp, 22, 0)],
        "10-11"
    ),
    form!(
        T7a,
        7,
        3,
        Both,
        [(47, 40, 0x04)],
        0,
        [
            (G, 38, 38),
            (Cond, 37, 33),
            (Is, 32, 30),
            (Mm, 29, 27),
            (IdIs, 26, 24),
            (Comp, 22, 0)
        ],
        "10-12"
    ),
    form!(
        T7b,
        7,
        2,
        VisaOnly,
        [(47, 40, 0x04), (B.0, B.1, B.2)],
        0,
        [
            (G, 38, 38),
            (Cond, 37, 33),
            (Is, 32, 30),
            (Mm, 29, 27),
            (IdIs, 26, 24)
        ],
        "10-12"
    ),
    // Group II (PGR 10-13..10-19)
    form!(
        T8a,
        8,
        3,
        Both,
        [(47, 40, 0x06)],
        0,
        [
            (B, 39, 39),
            (A, 38, 38),
            (Cond, 37, 33),
            (J, 26, 26),
            (Ci, 24, 24),
            (Addr24, 23, 0)
        ],
        "10-13"
    ),
    form!(
        T8aRel,
        8,
        3,
        Both,
        [(47, 40, 0x07)],
        0,
        [
            (B, 39, 39),
            (A, 38, 38),
            (Cond, 37, 33),
            (J, 26, 26),
            (Ci, 24, 24),
            (Rel24, 23, 0)
        ],
        "10-13"
    ),
    form!(
        T9a,
        9,
        3,
        Both,
        [(47, 40, 0x08)],
        0,
        [
            (B, 39, 39),
            (A, 38, 38),
            (Cond, 37, 33),
            (BrI, 32, 30),
            (BrM, 29, 27),
            (J, 26, 26),
            (E, 25, 25),
            (Ci, 24, 24),
            (Comp, 22, 0)
        ],
        "10-14"
    ),
    form!(
        T9aRel,
        9,
        3,
        Both,
        [(47, 40, 0x09)],
        0,
        [
            (B, 39, 39),
            (A, 38, 38),
            (Cond, 37, 33),
            (Rel6, 32, 27),
            (J, 26, 26),
            (E, 25, 25),
            (Ci, 24, 24),
            (Comp, 22, 0)
        ],
        "10-14"
    ),
    form!(
        T9b,
        9,
        2,
        VisaOnly,
        [(47, 40, 0x08), (B.0, B.1, B.2)],
        0,
        [
            (B, 39, 39),
            (A, 38, 38),
            (Cond, 37, 33),
            (BrI, 32, 30),
            (BrM, 29, 27),
            (J, 26, 26),
            (Ci, 24, 24)
        ],
        "10-15"
    ),
    form!(
        T9bRel,
        9,
        2,
        VisaOnly,
        [(47, 40, 0x09), (B.0, B.1, B.2)],
        0,
        [
            (B, 39, 39),
            (A, 38, 38),
            (Cond, 37, 33),
            (Rel6, 32, 27),
            (J, 26, 26),
            (Ci, 24, 24)
        ],
        "10-15"
    ),
    // Type 10 is not available in VISA space (PGR 4-108).
    form!(
        T10a,
        10,
        3,
        IsaOnly,
        [(47, 45, 6)],
        0,
        [
            (D, 44, 44),
            (I, 43, 41),
            (M, 40, 38),
            (Cond, 37, 33),
            (BrI, 32, 30),
            (BrM, 29, 27),
            (Dreg, 26, 23),
            (Comp, 22, 0)
        ],
        "10-16"
    ),
    form!(
        T10aRel,
        10,
        3,
        IsaOnly,
        [(47, 45, 7)],
        0,
        [
            (D, 44, 44),
            (I, 43, 41),
            (M, 40, 38),
            (Cond, 37, 33),
            (Rel6, 32, 27),
            (Dreg, 26, 23),
            (Comp, 22, 0)
        ],
        "10-16"
    ),
    form!(
        T11aRts,
        11,
        3,
        Both,
        [(47, 40, 0x0A)],
        fm(39, 39),
        [
            (Cond, 37, 33),
            (J, 26, 26),
            (E, 25, 25),
            (Lr, 24, 24),
            (Comp, 22, 0)
        ],
        "10-17"
    ),
    form!(
        T11aRti,
        11,
        3,
        Both,
        [(47, 40, 0x0B)],
        fm(39, 39),
        [(Cond, 37, 33), (J, 26, 26), (E, 25, 25), (Comp, 22, 0)],
        "10-17"
    ),
    form!(
        T11cRts,
        11,
        1,
        VisaOnly,
        [(47, 39, 0x15)],
        0,
        [(J, 38, 38), (Cond, 37, 33), (Lr, 32, 32)],
        "10-18"
    ),
    // PGR 10-18 also draws LR (bit 32) for RTI; RTI has no LR modifier, the bit is kept as reserved.
    form!(
        T11cRti,
        11,
        1,
        VisaOnly,
        [(47, 39, 0x17)],
        0,
        [(J, 38, 38), (Cond, 37, 33)],
        "10-18"
    ),
    form!(
        T12a,
        12,
        3,
        Both,
        [(47, 40, 0x0C)],
        0,
        [(Count16, 39, 24), (Rel24, 23, 0)],
        "10-18"
    ),
    form!(
        T12aUreg,
        12,
        3,
        Both,
        [(47, 39, 0x1A)],
        0,
        [(Ureg, 38, 32), (Rel24, 23, 0)],
        "10-19"
    ),
    form!(
        T13a,
        13,
        3,
        Both,
        [(47, 40, 0x0E)],
        0,
        [(Term, 37, 33), (Rel24, 23, 0)],
        "10-19"
    ),
    // Group III (PGR 10-20..10-23)
    form!(
        T14a,
        14,
        3,
        Both,
        [(47, 42, 0x04)],
        0,
        [
            (G, 41, 41),
            (D, 40, 40),
            (L, 39, 39),
            (Ureg, 38, 32),
            (Addr32, 31, 0)
        ],
        "10-20"
    ),
    form!(
        T15a,
        15,
        3,
        Both,
        [(47, 45, 5)],
        0,
        [
            (G, 44, 44),
            (I, 43, 41),
            (D, 40, 40),
            (L, 39, 39),
            (Ureg, 38, 32),
            (Data32, 31, 0)
        ],
        "10-21"
    ),
    form!(
        T15b,
        15,
        2,
        VisaOnly,
        [(47, 44, 0x9), (36, 34, 2)],
        0,
        [
            (I, 43, 41),
            (D, 40, 40),
            (L, 39, 39),
            (G, 37, 37),
            (Ureg, 29, 23),
            (Data7, 22, 16)
        ],
        "10-21"
    ),
    form!(
        T16a,
        16,
        3,
        Both,
        [(47, 44, 0x9)],
        fm(36, 34),
        [(I, 43, 41), (M, 40, 38), (G, 37, 37), (Data32, 31, 0)],
        "10-22"
    ),
    form!(
        T16b,
        16,
        2,
        VisaOnly,
        [(47, 44, 0x9), (36, 34, 1)],
        0,
        [(I, 43, 41), (M, 40, 38), (G, 37, 37), (Data16, 31, 16)],
        "10-22"
    ),
    form!(
        T17a,
        17,
        3,
        Both,
        [(47, 39, 0x1E)],
        0,
        [(Ureg, 38, 32), (Data32, 31, 0)],
        "10-23"
    ),
    form!(
        T17b,
        17,
        2,
        VisaOnly,
        [(47, 39, 0x1F)],
        0,
        [(Ureg, 38, 32), (Data16, 31, 16)],
        "10-23"
    ),
    // Group IV (PGR 10-24..10-29)
    form!(
        T18a,
        18,
        3,
        Both,
        [(47, 40, 0x14)],
        0,
        [(Bop, 39, 37), (Sreg, 35, 32), (Data32, 31, 0)],
        "10-24"
    ),
    form!(
        T19a,
        19,
        3,
        Both,
        [(47, 40, 0x16)],
        0,
        [
            (Br, 39, 39),
            (G, 38, 38),
            (IdIs, 37, 35),
            (Is, 34, 32),
            (Data32, 31, 0)
        ],
        "10-25"
    ),
    form!(
        T20a,
        20,
        3,
        Both,
        [(47, 40, 0x17)],
        0,
        [(Stack, 39, 33)],
        "10-26"
    ),
    form!(T21a, 21, 3, Both, [(47, 38, 0)], fm(32, 32), [], "10-26"),
    form!(
        T21c,
        21,
        1,
        VisaOnly,
        [(47, 38, 0), (32, 32, 1)],
        0,
        [],
        "10-26"
    ),
    form!(
        T22aIdle,
        22,
        3,
        Both,
        [(47, 39, 1)],
        fm(32, 32),
        [],
        "10-27"
    ),
    // The 48-bit EMUIDLE of the 2146x is SYNC on SHARC+ (PRM 17-20).
    form!(
        T22aEmu,
        22,
        3,
        Both,
        [(47, 38, 1)],
        fm(32, 32),
        [],
        "10-27",
        C214XX,
        []
    ),
    form!(
        T22cIdle,
        22,
        1,
        VisaOnly,
        [(47, 39, 1), (32, 32, 1)],
        0,
        [],
        "10-27"
    ),
    form!(
        T22cEmu,
        22,
        1,
        VisaOnly,
        [(47, 38, 1), (32, 32, 1)],
        0,
        [],
        "10-27"
    ),
    form!(
        T25a,
        25,
        3,
        Both,
        [(47, 24, 0x18_0400)],
        0,
        [(Addr24, 23, 0)],
        "10-28"
    ),
    form!(
        T25aRel,
        25,
        3,
        Both,
        [(47, 24, 0x18_4400)],
        0,
        [(Rel24, 23, 0)],
        "10-28"
    ),
    form!(
        T25aRframe,
        25,
        3,
        Both,
        [(47, 0, 0x1900_0000_0000u64)],
        0,
        [],
        "10-29"
    ),
    form!(
        T25cRframe,
        25,
        1,
        VisaOnly,
        [(47, 32, 0x1901)],
        0,
        [],
        "10-29"
    ),
    // SHARC+ forms (SHARC+ Core Programming Reference rev 1.5, "PRM"). They sit where the
    // 2146x has an undefined compute (bits 22-20 = 011, PGR table 12-1), a reserved bit or an
    // unassigned opcode, so no defined 2146x instruction changes meaning except EMUIDLE (see
    // T26a). Shaded drawing bits are fixed; the yellow all-zero compute bits of 3d, 4d and 26a
    // are taken as fixed zero (docs/open-questions.md #sp-yellow).
    //
    // Type 3b with (BW), (BWSE), (SW), (SWSE): the low two marker bits become x (16) and w
    // (17); (l, x, w) = (0,1,1) is the plain 3b, (1,1,1) (LW) (PRM 14-18..14-20, figure 14-7).
    form!(
        T3bBh,
        3,
        2,
        VisaOnly,
        [(47, 45, 2), (22, 18, 0xF)],
        0,
        [
            (U, 44, 44),
            (I, 43, 41),
            (M, 40, 38),
            (Cond, 37, 33),
            (G, 32, 32),
            (D, 31, 31),
            (L, 30, 30),
            (Ureg, 29, 23),
            (W, 17, 17),
            (X, 16, 16)
        ],
        "PRM 14-18",
        PLUS,
        [T3a]
    ),
    // Type 3d: 3a without compute, with sub-word and exclusive access (PRM 14-22..14-25,
    // figure 14-9).
    form!(
        T3d,
        3,
        3,
        Both,
        [(47, 45, 2), (22, 19, 0x6), (15, 0, 0)],
        0,
        [
            (U, 44, 44),
            (I, 43, 41),
            (M, 40, 38),
            (Cond, 37, 33),
            (G, 32, 32),
            (D, 31, 31),
            (L, 30, 30),
            (Ureg, 29, 23),
            (Ex, 18, 18),
            (W, 17, 17),
            (X, 16, 16)
        ],
        "PRM 14-23",
        PLUS,
        [T3a]
    ),
    // Type 4b with sub-word modifiers: l (18), w (17), x (16); (1,1,1) is the plain 4b (PRM
    // 14-31..14-32, figure 14-11).
    form!(
        T4bBh,
        4,
        2,
        VisaOnly,
        [(47, 44, 0x6), (22, 19, 0x7)],
        0,
        [
            (I, 43, 41),
            (G, 40, 40),
            (D, 39, 39),
            (U, 38, 38),
            (Cond, 37, 33),
            (Data6, 32, 27),
            (Dreg, 26, 23),
            (L, 18, 18),
            (W, 17, 17),
            (X, 16, 16)
        ],
        "PRM 14-31",
        PLUS,
        [T4a]
    ),
    // Type 4d: 4a without compute, sub-word access (PRM 14-32..14-35, figure 14-12).
    form!(
        T4d,
        4,
        3,
        Both,
        [(47, 44, 0x6), (22, 19, 0x6), (15, 0, 0)],
        0,
        [
            (I, 43, 41),
            (G, 40, 40),
            (D, 39, 39),
            (U, 38, 38),
            (Cond, 37, 33),
            (Data6, 32, 27),
            (Dreg, 26, 23),
            (L, 18, 18),
            (W, 17, 17),
            (X, 16, 16)
        ],
        "PRM 14-34",
        PLUS,
        [T4a]
    ),
    // Type 7d: B2W/W2B of an I or B register, with compute (PRM 14-50..14-52, figure 14-21;
    // bits 39 and 23 are reserved in the 2146x type 7a).
    form!(
        T7d,
        7,
        3,
        Both,
        [(47, 39, 0x9), (29, 29, 0), (23, 23, 1)],
        0,
        [
            (G, 38, 38),
            (Cond, 37, 33),
            (Is, 32, 30),
            (Breg, 28, 28),
            (Toby, 27, 27),
            (IdIs, 26, 24),
            (Comp, 22, 0)
        ],
        "PRM 14-52",
        PLUS,
        [T7a]
    ),
    // Type 14d: direct access of a data register with sub-word and exclusive access, DM only
    // (PRM 16-4..16-7, figure 16-2; opcode 0x1A/0x1B in bits 47-40 is unassigned on the 2146x).
    form!(
        T14d,
        14,
        3,
        Both,
        [(47, 41, 0x0D)],
        0,
        [
            (D, 40, 40),
            (Ex, 39, 39),
            (L, 38, 38),
            (W, 37, 37),
            (X, 36, 36),
            (Dreg, 35, 32),
            (Addr32, 31, 0)
        ],
        "PRM 16-5",
        PLUS,
        []
    ),
    // Type 19a MODIFY with scaled address arithmetic: sc (bits 41-40) = 01, w (39) 0 = (SW),
    // 1 = (NW) (PRM 17-4..17-6, figure 17-2; the plain MODIFY has sc = 10).
    form!(
        T19aBh,
        19,
        3,
        Both,
        [(47, 40, 0x15)],
        0,
        [
            (W, 39, 39),
            (G, 38, 38),
            (IdIs, 37, 35),
            (Is, 34, 32),
            (Data32, 31, 0)
        ],
        "PRM 17-5",
        PLUS,
        []
    ),
    // SHARC+ EMUIDLE: bit 39 (IDLE) with emu (bit 38) set (PRM 17-13, figure 17-7).
    form!(
        T22aEmuPlus,
        22,
        3,
        Both,
        [(47, 38, 3)],
        fm(32, 32),
        [],
        "PRM 17-13",
        PLUS,
        [T22aIdle]
    ),
    // SYNC: the 2146x EMUIDLE encoding (PRM 17-19..17-20, figure 17-13).
    form!(
        T26a,
        26,
        3,
        Both,
        [(47, 0, 0x0040_0000_0000u64)],
        0,
        [],
        "PRM 17-20",
        PLUS,
        []
    ),
];

/// Encoding errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeError {
    /// A field value does not fit.
    FieldRange(F),
    /// The instruction's parts are not representable in its form (register group, bus,
    /// compute class, missing part).
    Invalid(&'static str),
}

impl core::fmt::Display for EncodeError {
    // TRLC-LINKS: REQ-TC-011
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            EncodeError::FieldRange(x) => write!(f, "value out of range for field {x:?}"),
            EncodeError::Invalid(s) => f.write_str(s),
        }
    }
}

// ENGMODEL-LINKS: DO-TC-INSTRUCTION
/// A decoded instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Insn {
    pub form: FormId,
    /// IF condition (TRUE when the form has none).
    pub cond: Cond,
    pub op: Op,
    /// Data moves: type 1 uses both (DM, then PM); other forms use `mv[0]`.
    pub mv: [Option<Move>; 2],
    pub kind: Kind,
    /// Reserved bits as found (kept for exact re-encoding).
    pub reserved: u64,
}

/// An undefined opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Undefined {
    pub word: u64,
    pub space: Space,
}

// TRLC-LINKS: REQ-TC-001
/// The table entry of a form.
pub fn form(id: FormId) -> &'static Form {
    FORMS
        .iter()
        .find(|f| f.id == id)
        .expect("every FormId has a table entry")
}

// TRLC-LINKS: REQ-TC-001
const fn sext(v: u32, n: u32) -> i32 {
    ((v << (32 - n)) as i32) >> (32 - n)
}

// TRLC-LINKS: REQ-TC-001
/// Decode the instruction at the top of the 48-bit frame `w` (MSB-aligned for VISA).
// ENGMODEL-LINKS: IF-TC-ISA-API
pub fn decode(w: u64, space: Space) -> Result<Insn, Undefined> {
    let w = w & fm(47, 0);
    FORMS
        .iter()
        .filter(|f| f.cores.has(Cores::C214XX) && f.matches(w, space))
        .find_map(|f| Insn::build(f, &f.extract(w), w & f.reserved_mask()))
        .ok_or(Undefined { word: w, space })
}

// TRLC-LINKS: REQ-TC-001
/// The instruction of a 2146x form from its field values (crate::target decodes the forms
/// both cores share through it).
pub(crate) fn build(f: &Form, v: &Fields, reserved: u64) -> Option<Insn> {
    Insn::build(f, v, reserved)
}

impl Insn {
    // TRLC-LINKS: REQ-TC-001
    pub fn form(&self) -> &'static Form {
        form(self.form)
    }
    // TRLC-LINKS: REQ-TC-001
    /// Size in 16-bit parcels (ISA instructions are always 3).
    pub fn size(&self) -> u8 {
        self.form().size
    }

    // ENGMODEL-LINKS: DO-TC-INSTRUCTION
    // TRLC-LINKS: REQ-TC-001
    fn build(f: &Form, v: &Fields, reserved: u64) -> Option<Insn> {
        let d = Dec { f, v };
        Some(Insn {
            form: f.id,
            cond: d.cond(),
            op: d.op(),
            mv: [d.main_move(), d.pm_move()],
            kind: d.kind()?,
            reserved,
        })
    }

    // TRLC-LINKS: REQ-TC-002
    /// Field values for this instruction's form (inverse of decoding).
    pub fn fields(&self) -> Result<Fields, EncodeError> {
        let f = self.form();
        let mut e = Encoder { f, v: [0u32; NF] };
        e.cond(self.cond)?;
        e.compute(self.op)?;
        e.moves(self.mv)?;
        // keep only fields of the form (moves set G/U/L generically)
        let mut k = Encoder { f, v: [0u32; NF] };
        for &(x, _, _) in f.fields {
            k.v[x as usize] = e.v[x as usize];
        }
        if !k.kind(self.kind)? {
            return bad("instruction kind does not fit the form");
        }
        Ok(k.v)
    }

    // ENGMODEL-LINKS: IF-TC-ISA-API, DO-TC-INSTRUCTION
    // TRLC-LINKS: REQ-TC-002
    /// Encode into the MSB-aligned 48-bit frame.
    pub fn encode(&self) -> Result<u64, EncodeError> {
        let f = self.form();
        let w = f.pack(&self.fields()?)? | (self.reserved & f.reserved_mask());
        Ok(w)
    }

    // TRLC-LINKS: REQ-TC-033, REQ-TC-110
    /// Absolute branch/loop target for an instruction at `pc`, if it has a direct one.
    pub fn branch_target(&self, pc: u32) -> Option<u32> {
        let rel = |r: i32| Some(pc.wrapping_add(r as u32) & 0xFF_FFFF);
        match self.kind {
            Kind::Branch {
                target: Target::Abs(a),
                ..
            }
            | Kind::Cjump(Target::Abs(a)) => Some(a),
            Kind::Branch {
                target: Target::Rel(r),
                ..
            }
            | Kind::Cjump(Target::Rel(r)) => rel(r),
            Kind::Do { rel: r, .. } => rel(r),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-033, REQ-TC-110
    /// The DO UNTIL loop end address of an instruction at `pc`.
    pub fn loop_end(&self, pc: u32) -> Option<u32> {
        match self.kind {
            Kind::Do { rel, .. } => Some(pc.wrapping_add(rel as u32) & 0xFF_FFFF),
            _ => None,
        }
    }
}

/// The kinds of the forms that have no fields besides the condition and compute.
const SIMPLE_KINDS: [(FormId, Kind); 8] = [
    (FormId::T21a, Kind::Nop),
    (FormId::T21c, Kind::Nop),
    (FormId::T22aIdle, Kind::Idle),
    (FormId::T22cIdle, Kind::Idle),
    (FormId::T22aEmu, Kind::EmuIdle),
    (FormId::T22cEmu, Kind::EmuIdle),
    (FormId::T25aRframe, Kind::Rframe),
    (FormId::T25cRframe, Kind::Rframe),
];

// TRLC-LINKS: REQ-TC-002
/// The forms whose instruction is compute and data moves only.
fn plain_form(id: FormId) -> bool {
    use FormId::*;
    matches!(
        id,
        T1a | T1b
            | T2a
            | T2b
            | T2c
            | T3a
            | T3b
            | T3c
            | T4a
            | T4b
            | T6a
            | T6aNoMove
            | T14a
            | T15a
            | T15b
            | T16a
            | T16b
    )
}

// TRLC-LINKS: REQ-TC-002
/// The forms with a data move.
fn move_form(id: FormId) -> bool {
    use FormId::*;
    matches!(
        id,
        T1a | T1b
            | T3a
            | T3b
            | T3c
            | T4a
            | T4b
            | T6a
            | T10a
            | T10aRel
            | T14a
            | T15a
            | T15b
            | T16a
            | T16b
    )
}

// TRLC-LINKS: REQ-TC-002
/// The forms whose (first) data move is a DM move through DAG1 with post-modify by M.
fn dm_post_form(id: FormId) -> bool {
    use FormId::*;
    matches!(id, T1a | T1b | T3c | T10a | T10aRel)
}

/// Decoding: the field values of a form.
struct Dec<'a> {
    f: &'a Form,
    v: &'a Fields,
}

impl Dec<'_> {
    // TRLC-LINKS: REQ-TC-001
    fn g(&self, x: F) -> u32 {
        self.v[x as usize]
    }
    // TRLC-LINKS: REQ-TC-001
    fn has(&self, x: F) -> bool {
        self.f.fields.iter().any(|e| e.0 == x)
    }
    // TRLC-LINKS: REQ-TC-001
    fn flag(&self, x: F) -> bool {
        self.g(x) != 0
    }
    // TRLC-LINKS: REQ-TC-001
    /// The G bit: 0 = DAG1/DM, 1 = DAG2/PM.
    fn gsel(&self) -> u8 {
        self.g(F::G) as u8
    }
    // TRLC-LINKS: REQ-TC-001
    /// An I or M register number of the DAG `G` selects.
    fn dag(&self, x: F) -> u8 {
        self.g(x) as u8 + 8 * self.gsel()
    }
    // TRLC-LINKS: REQ-TC-001
    fn dreg(&self, x: F) -> MoveReg {
        MoveReg::Reg(Ureg::r(self.g(x) as u8))
    }

    // TRLC-LINKS: REQ-TC-001
    fn cond(&self) -> Cond {
        if self.has(F::Cond) {
            Cond(self.g(F::Cond) as u8)
        } else {
            Cond::TRUE
        }
    }

    // TRLC-LINKS: REQ-TC-001
    fn op(&self) -> Op {
        if self.has(F::Short) {
            Op::Short(ShortCompute::decode(self.g(F::Short)))
        } else if self.has(F::Dataex) {
            Op::ShiftImm(ShiftImm::decode(self.g(F::Comp), self.g(F::Dataex) as u8))
        } else if self.has(F::Comp) {
            match Compute::decode(self.g(F::Comp)) {
                Compute::Nop => Op::None,
                c => Op::Compute(c),
            }
        } else {
            Op::None
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// The second (PM) move of type 1.
    fn pm_move(&self) -> Option<Move> {
        matches!(self.f.id, FormId::T1a | FormId::T1b).then(|| Move {
            pm: true,
            write: self.flag(F::D2),
            addr: Addr::Post {
                i: 8 + self.g(F::I2) as u8,
                m: 8 + self.g(F::M2) as u8,
            },
            reg: self.dreg(F::Dreg2),
            lw: false,
        })
    }

    // TRLC-LINKS: REQ-TC-001
    /// The (first) data move.
    fn main_move(&self) -> Option<Move> {
        use FormId::*;
        match self.f.id {
            T1a | T1b | T3c | T10a | T10aRel => Some(Move {
                pm: false,
                write: self.flag(F::D),
                addr: Addr::Post {
                    i: self.g(F::I) as u8,
                    m: self.g(F::M) as u8,
                },
                reg: self.dreg(F::Dreg),
                lw: false,
            }),
            T3a | T3b | T6a | T16a | T16b => Some(self.modify_move()),
            _ => self.imm_move(),
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// A move of a DAG selected by G with an M register (types 3a/3b, 6a, 16).
    fn modify_move(&self) -> Move {
        use FormId::*;
        let (i, m) = (self.dag(F::I), self.dag(F::M));
        let mv = Move {
            pm: self.gsel() != 0,
            write: self.flag(F::D),
            addr: Addr::Post { i, m },
            reg: self.dreg(F::Dreg),
            lw: false,
        };
        match self.f.id {
            T3a | T3b => Move {
                addr: if self.flag(F::U) {
                    Addr::Post { i, m }
                } else {
                    Addr::Pre { i, m }
                },
                reg: MoveReg::Reg(Ureg(self.g(F::Ureg) as u8)),
                lw: self.flag(F::L),
                ..mv
            },
            T16a | T16b => Move {
                write: true,
                reg: MoveReg::Imm(if self.f.id == T16a {
                    self.g(F::Data32)
                } else {
                    sext(self.g(F::Data16), 16) as u32
                }),
                ..mv
            },
            _ => mv,
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// A move with an immediate modifier or an absolute address (types 4, 14, 15).
    fn imm_move(&self) -> Option<Move> {
        use FormId::*;
        let mv = |addr: Addr, reg: MoveReg, lw: bool| Move {
            pm: self.gsel() != 0,
            write: self.flag(F::D),
            addr,
            reg,
            lw,
        };
        let ureg = MoveReg::Reg(Ureg(self.g(F::Ureg) as u8));
        let lw = self.flag(F::L);
        match self.f.id {
            T4a | T4b => {
                let (i, imm) = (self.dag(F::I), sext(self.g(F::Data6), 6));
                let addr = if self.flag(F::U) {
                    Addr::PostImm { i, imm }
                } else {
                    Addr::PreImm { i, imm }
                };
                Some(mv(addr, self.dreg(F::Dreg), false))
            }
            T14a => Some(mv(Addr::Abs(self.g(F::Addr32)), ureg, lw)),
            T15a | T15b => {
                // VISA <data7> extension is not stated (PGR 9-56); sign-extended
                // (docs/open-questions.md #imm-ext).
                let imm = if self.f.id == T15a {
                    self.g(F::Data32) as i32
                } else {
                    sext(self.g(F::Data7), 7)
                };
                let i = self.dag(F::I);
                Some(mv(Addr::PreImm { i, imm }, ureg, lw))
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// What the instruction does besides compute and moves; None for an undefined BIT
    /// operation.
    fn kind(&self) -> Option<Kind> {
        use FormId::*;
        if let Some(&(_, k)) = SIMPLE_KINDS.iter().find(|e| e.0 == self.f.id) {
            return Some(k);
        }
        match self.f.id {
            T5a | T5b | T5SwapA | T5SwapB | T7a | T7b | T19a => Some(self.register_kind()),
            T8a | T8aRel | T9a | T9aRel | T9b | T9bRel | T10a | T10aRel => Some(self.branch_kind()),
            T11aRts | T11aRti | T11cRts | T11cRti | T12a | T12aUreg | T13a | T25a | T25aRel => {
                Some(self.flow_kind())
            }
            _ => self.data_kind(),
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// Types 5, 7 and 19.
    fn register_kind(&self) -> Kind {
        use FormId::*;
        let gsel = self.gsel();
        let is = self.g(F::Is) as u8;
        let id = (is ^ self.g(F::IdIs) as u8) + 8 * gsel;
        match self.f.id {
            T5a | T5b => Kind::UregMove {
                dst: Ureg(self.g(F::Dst) as u8),
                src: Ureg((self.g(F::SrcHi) << 2 | self.g(F::SrcLo)) as u8),
            },
            T5SwapA | T5SwapB => Kind::Swap {
                dreg: self.g(F::Dreg) as u8,
                cdreg: self.g(F::Cdreg) as u8,
            },
            T19a => Kind::Modify {
                is: is + 8 * gsel,
                id,
                m: None,
                imm: self.g(F::Data32) as i32,
                bitrev: self.flag(F::Br),
            },
            _ => Kind::Modify {
                is: is + 8 * gsel,
                id,
                m: Some(self.g(F::Mm) as u8 + 8 * gsel),
                imm: 0,
                bitrev: false,
            },
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// Types 8, 9 and 10.
    fn branch_kind(&self) -> Kind {
        let target = if self.has(F::Addr24) {
            Target::Abs(self.g(F::Addr24))
        } else if self.has(F::Rel24) {
            Target::Rel(sext(self.g(F::Rel24), 24))
        } else if self.has(F::Rel6) {
            Target::Rel(sext(self.g(F::Rel6), 6))
        } else {
            Target::Indirect {
                i: 8 + self.g(F::BrI) as u8,
                m: 8 + self.g(F::BrM) as u8,
            }
        };
        Kind::Branch {
            call: self.flag(F::B),
            la: self.flag(F::A),
            db: self.flag(F::J),
            ci: self.flag(F::Ci),
            els: self.flag(F::E) || matches!(self.f.id, FormId::T10a | FormId::T10aRel),
            target,
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// Types 11, 12, 13 and 25 (CJUMP).
    fn flow_kind(&self) -> Kind {
        use FormId::*;
        let rel24 = sext(self.g(F::Rel24), 24);
        match self.f.id {
            T12a | T12aUreg | T13a => self.loop_kind(),
            T25a => Kind::Cjump(Target::Abs(self.g(F::Addr24))),
            T25aRel => Kind::Cjump(Target::Rel(rel24)),
            _ => Kind::Return {
                rti: matches!(self.f.id, T11aRti | T11cRti),
                db: self.flag(F::J),
                lr: self.flag(F::Lr),
                els: self.flag(F::E),
            },
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// Types 12 and 13.
    fn loop_kind(&self) -> Kind {
        let (count, term) = match self.f.id {
            FormId::T12a => (Some(LoopCount::Imm(self.g(F::Count16) as u16)), Cond::LCE),
            FormId::T12aUreg => (
                Some(LoopCount::Ureg(Ureg(self.g(F::Ureg) as u8))),
                Cond::LCE,
            ),
            _ => (None, Cond(self.g(F::Term) as u8)),
        };
        Kind::Do {
            count,
            term,
            rel: sext(self.g(F::Rel24), 24),
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// Types 17, 18 and 20, and the compute/move forms.
    fn data_kind(&self) -> Option<Kind> {
        use FormId::*;
        Some(match self.f.id {
            T17a => Kind::LoadImm {
                dst: Ureg(self.g(F::Ureg) as u8),
                data: self.g(F::Data32),
            },
            // VISA <data16> extension is not stated (PGR 9-60); sign-extended (#imm-ext).
            T17b => Kind::LoadImm {
                dst: Ureg(self.g(F::Ureg) as u8),
                data: sext(self.g(F::Data16), 16) as u32,
            },
            T18a => Kind::Bit {
                op: BitOp::from_code(self.g(F::Bop))?,
                sreg: Ureg::sreg(self.g(F::Sreg) as u8),
                data: self.g(F::Data32),
            },
            T20a => Kind::Stack(StackOps::from_bits(self.g(F::Stack))),
            _ => Kind::Plain,
        })
    }
}

/// Encoding: the field values of a form being filled.
struct Encoder<'a> {
    f: &'a Form,
    v: Fields,
}

// TRLC-LINKS: REQ-TC-002
fn bad<T>(s: &'static str) -> Result<T, EncodeError> {
    Err(EncodeError::Invalid(s))
}

// TRLC-LINKS: REQ-TC-002
/// A signed value in an `n`-bit field `x` (two's complement), or the range error.
fn signed_field(x: F, n: u32, v: i32) -> Result<u32, EncodeError> {
    if !(-(1 << (n - 1))..(1 << (n - 1))).contains(&v) {
        return Err(EncodeError::FieldRange(x));
    }
    Ok(v as u32 & ((1 << n) - 1))
}

// TRLC-LINKS: REQ-TC-002
/// A word that sign-extends from the 16-bit field `x`, or the range error.
fn data16(x: F, d: u32) -> Result<u32, EncodeError> {
    if sext(d & 0xFFFF, 16) as u32 != d {
        return Err(EncodeError::FieldRange(x));
    }
    Ok(d & 0xFFFF)
}

// TRLC-LINKS: REQ-TC-002
/// The low 3 bits of an I or M register of the DAG of the bus (`pm`: DAG2).
fn dag_split(r: u8, pm: bool) -> Result<u32, EncodeError> {
    if (r >= 8) != pm {
        return bad("I/M register not in the DAG of the bus");
    }
    Ok((r & 7) as u32)
}

// TRLC-LINKS: REQ-TC-002
/// The data register of a move.
fn dreg(r: MoveReg) -> Result<u32, EncodeError> {
    match r {
        MoveReg::Reg(u) if u.is_dreg() => Ok(u.index() as u32),
        _ => bad("this form moves data registers only"),
    }
}

// TRLC-LINKS: REQ-TC-002
/// The universal register of a move.
fn ureg(r: MoveReg) -> Result<u32, EncodeError> {
    match r {
        MoveReg::Reg(u) => Ok(u.0 as u32),
        MoveReg::Imm(_) => bad("immediate not allowed"),
    }
}

impl Encoder<'_> {
    // TRLC-LINKS: REQ-TC-002
    fn set(&mut self, x: F, val: u32) {
        self.v[x as usize] = val;
    }
    // TRLC-LINKS: REQ-TC-002
    fn has(&self, x: F) -> bool {
        self.f.fields.iter().any(|e| e.0 == x)
    }

    // TRLC-LINKS: REQ-TC-002
    fn cond(&mut self, c: Cond) -> Result<(), EncodeError> {
        if self.has(F::Cond) {
            self.set(F::Cond, c.0 as u32);
        } else if !c.is_true() {
            return bad("form has no condition");
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    /// The compute part.
    fn compute(&mut self, op: Op) -> Result<(), EncodeError> {
        match (
            op,
            self.has(F::Short),
            self.has(F::Dataex),
            self.has(F::Comp),
        ) {
            (Op::Short(s), true, _, _) => self.set(F::Short, s.encode()),
            (Op::ShiftImm(s), false, true, true) => {
                let (c, dx) = s.encode();
                self.set(F::Comp, c);
                self.set(F::Dataex, dx as u32);
            }
            (Op::Compute(c), false, false, true) => self.full_compute(c)?,
            (Op::None, false, false, _) => {}
            _ => return bad("compute kind does not fit the form"),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    fn full_compute(&mut self, c: Compute) -> Result<(), EncodeError> {
        if c == Compute::Nop {
            return bad("NOP compute is Op::None");
        }
        let c = c
            .encode()
            .ok_or(EncodeError::Invalid("compute registers out of range"))?;
        self.set(F::Comp, c);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    /// The data moves.
    fn moves(&mut self, mv: [Option<Move>; 2]) -> Result<(), EncodeError> {
        match (move_form(self.f.id), mv[0]) {
            (true, None) => return bad("form needs a data move"),
            (false, Some(_)) => return bad("form has no data move"),
            _ => {}
        }
        if mv[1].is_some() != matches!(self.f.id, FormId::T1a | FormId::T1b) {
            return bad("only type 1 has a second (PM) move");
        }
        if let Some(m) = mv[0] {
            self.main_move(m)?;
        }
        if let Some(p) = mv[1] {
            self.pm_move(p)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    fn main_move(&mut self, m: Move) -> Result<(), EncodeError> {
        self.set(F::D, m.write as u32);
        self.set(F::G, m.pm as u32);
        self.set(F::L, m.lw as u32);
        if m.lw && !self.has(F::L) {
            return bad("(LW) not available in this form");
        }
        if dm_post_form(self.f.id) && m.pm {
            return bad("this form's move is DM only");
        }
        match m.addr {
            Addr::Post { .. } | Addr::Pre { .. } => self.reg_addr(m)?,
            _ => self.imm_addr(m)?,
        }
        self.move_reg(m)?;
        self.fixed_bits();
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    /// The G and U bits of the forms whose move has a fixed bus and update: they are not
    /// fields of the form (types 1, 3c, 10).
    fn fixed_bits(&mut self) {
        if dm_post_form(self.f.id) {
            self.set(F::G, 0);
        }
        if matches!(self.f.id, FormId::T1a | FormId::T1b) {
            self.set(F::U, 0);
        }
    }

    // TRLC-LINKS: REQ-TC-002
    /// `(Ii, Mm)` and `(Mm, Ii)` addressing.
    fn reg_addr(&mut self, m: Move) -> Result<(), EncodeError> {
        use FormId::*;
        let (i, mm, post) = match (self.f.id, m.addr) {
            (
                T1a | T1b | T3a | T3b | T3c | T6a | T10a | T10aRel | T16a | T16b,
                Addr::Post { i, m },
            ) => (i, m, true),
            (T3a | T3b, Addr::Pre { i, m }) => (i, m, false),
            _ => return bad("addressing mode not available in this form"),
        };
        self.set(F::I, dag_split(i, m.pm)?);
        self.set(F::M, dag_split(mm, m.pm)?);
        if post {
            self.set(F::U, 1);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    /// `(Ii, imm)`, `(imm, Ii)` and absolute addressing.
    fn imm_addr(&mut self, m: Move) -> Result<(), EncodeError> {
        use FormId::*;
        match (self.f.id, m.addr) {
            (T4a | T4b, Addr::PostImm { i, imm }) | (T4a | T4b, Addr::PreImm { i, imm }) => {
                self.set(F::I, dag_split(i, m.pm)?);
                self.set(F::U, matches!(m.addr, Addr::PostImm { .. }) as u32);
                self.set(F::Data6, signed_field(F::Data6, 6, imm)?);
            }
            (T15a, Addr::PreImm { i, imm }) => {
                self.set(F::I, dag_split(i, m.pm)?);
                self.set(F::Data32, imm as u32);
            }
            (T15b, Addr::PreImm { i, imm }) => {
                self.set(F::I, dag_split(i, m.pm)?);
                self.set(F::Data7, signed_field(F::Data7, 7, imm)?);
            }
            (T14a, Addr::Abs(a)) => self.set(F::Addr32, a),
            _ => return bad("addressing mode not available in this form"),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    /// The register (or immediate) side of the first move.
    fn move_reg(&mut self, m: Move) -> Result<(), EncodeError> {
        use FormId::*;
        match self.f.id {
            T1a | T1b | T3c | T4a | T4b | T6a | T10a | T10aRel => self.set(F::Dreg, dreg(m.reg)?),
            T3a | T3b | T14a | T15a | T15b => self.set(F::Ureg, ureg(m.reg)?),
            T16a | T16b => self.imm_store(m)?,
            _ => {}
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    /// Type 16: the immediate a store writes.
    fn imm_store(&mut self, m: Move) -> Result<(), EncodeError> {
        let MoveReg::Imm(d) = m.reg else {
            return bad("type 16 stores an immediate");
        };
        if !m.write {
            return bad("type 16 is a store");
        }
        if self.f.id == FormId::T16a {
            self.set(F::Data32, d);
        } else {
            self.set(F::Data16, data16(F::Data16, d)?);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    /// The second (PM) move of type 1.
    fn pm_move(&mut self, p: Move) -> Result<(), EncodeError> {
        let Addr::Post { i, m } = p.addr else {
            return bad("type 1 PM move is post-modify");
        };
        if !p.pm || p.lw {
            return bad("type 1 second move is a PM move without (LW)");
        }
        self.set(F::D2, p.write as u32);
        self.set(F::I2, dag_split(i, true)?);
        self.set(F::M2, dag_split(m, true)?);
        self.set(F::Dreg2, dreg(p.reg)?);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    /// The fields of the instruction kind; false if the kind does not fit the form.
    fn kind(&mut self, k: Kind) -> Result<bool, EncodeError> {
        match k {
            Kind::UregMove { .. } | Kind::Swap { .. } => Ok(self.transfer_kind(k)),
            Kind::Modify { .. } => self.modify_kind(k),
            Kind::Branch { .. } => self.branch_kind(k),
            Kind::Return { .. } => self.return_kind(k),
            Kind::Do { .. } => self.do_kind(k),
            _ => self.data_kind(k),
        }
    }

    // TRLC-LINKS: REQ-TC-002
    /// Type 5.
    fn transfer_kind(&mut self, k: Kind) -> bool {
        use FormId::*;
        match (self.f.id, k) {
            (T5a | T5b, Kind::UregMove { dst, src }) => {
                self.set(F::Dst, dst.0 as u32);
                self.set(F::SrcHi, (src.0 >> 2) as u32);
                self.set(F::SrcLo, (src.0 & 3) as u32);
                true
            }
            (T5SwapA | T5SwapB, Kind::Swap { dreg, cdreg }) => {
                self.set(F::Dreg, dreg as u32);
                self.set(F::Cdreg, cdreg as u32);
                true
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-002
    /// Types 7 and 19.
    fn modify_kind(&mut self, k: Kind) -> Result<bool, EncodeError> {
        use FormId::*;
        let (
            T7a | T7b | T19a,
            Kind::Modify {
                is,
                id,
                m,
                imm,
                bitrev,
            },
        ) = (self.f.id, k)
        else {
            return Ok(false);
        };
        let t7 = self.f.id != T19a;
        let fits = if t7 {
            m.is_some() && imm == 0 && !bitrev
        } else {
            m.is_none()
        };
        if !fits {
            return bad("MODIFY with M register is type 7, with immediate type 19");
        }
        let g = is >> 3;
        let same_dag = |r: u8| r >> 3 == g && r <= 15;
        if ![is, id].into_iter().chain(m).all(same_dag) {
            return bad("MODIFY registers must be in one DAG");
        }
        self.set(F::G, g as u32);
        self.set(F::Is, (is & 7) as u32);
        self.set(F::IdIs, ((is ^ id) & 7) as u32);
        match m {
            Some(m) => self.set(F::Mm, (m & 7) as u32),
            None => {
                self.set(F::Data32, imm as u32);
                self.set(F::Br, bitrev as u32);
            }
        }
        Ok(true)
    }

    // TRLC-LINKS: REQ-TC-002
    /// Types 8, 9 and 10.
    fn branch_kind(&mut self, k: Kind) -> Result<bool, EncodeError> {
        use FormId::*;
        let (
            T8a | T8aRel | T9a | T9aRel | T9b | T9bRel | T10a | T10aRel,
            Kind::Branch {
                call,
                la,
                db,
                ci,
                els,
                target,
            },
        ) = (self.f.id, k)
        else {
            return Ok(false);
        };
        self.check_else(els, [call, la, db, ci])?;
        self.set(F::B, call as u32);
        self.set(F::A, la as u32);
        self.set(F::J, db as u32);
        self.set(F::Ci, ci as u32);
        self.set(F::E, els as u32);
        self.target(target)?;
        Ok(true)
    }

    // TRLC-LINKS: REQ-TC-002
    /// Type 10 is `IF cond JUMP ..., ELSE compute, move` without modifiers (`mods`: CALL,
    /// LA, DB, CI); other forms have ELSE only with an E field.
    fn check_else(&self, els: bool, mods: [bool; 4]) -> Result<(), EncodeError> {
        let t10 = matches!(self.f.id, FormId::T10a | FormId::T10aRel);
        if t10 && (!els || mods.contains(&true)) {
            return bad("type 10 is IF cond JUMP ..., ELSE compute, move");
        }
        if els && !(self.has(F::E) || t10) {
            return bad("ELSE not available in this form");
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    /// The branch target fields.
    fn target(&mut self, target: Target) -> Result<(), EncodeError> {
        match target {
            Target::Abs(a) if self.has(F::Addr24) => self.set(F::Addr24, a),
            Target::Rel(r) if self.has(F::Rel24) => {
                self.set(F::Rel24, signed_field(F::Rel24, 24, r)?)
            }
            Target::Rel(r) if self.has(F::Rel6) => self.set(F::Rel6, signed_field(F::Rel6, 6, r)?),
            Target::Indirect { i, m } if self.has(F::BrI) => {
                if !(8..16).contains(&i) || !(8..16).contains(&m) {
                    return bad("indirect branch uses DAG2 registers (I8-I15, M8-M15)");
                }
                self.set(F::BrI, (i - 8) as u32);
                self.set(F::BrM, (m - 8) as u32);
            }
            _ => return bad("branch target kind does not fit the form"),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-002
    /// Type 11.
    fn return_kind(&mut self, k: Kind) -> Result<bool, EncodeError> {
        use FormId::*;
        let (T11aRts | T11aRti | T11cRts | T11cRti, Kind::Return { rti, db, lr, els }) =
            (self.f.id, k)
        else {
            return Ok(false);
        };
        let available = |on: bool, x: F| !on || self.has(x);
        let fits = rti == matches!(self.f.id, T11aRti | T11cRti)
            && available(lr, F::Lr)
            && available(els, F::E);
        if !fits {
            return bad("return modifiers do not fit the form");
        }
        self.set(F::J, db as u32);
        self.set(F::Lr, lr as u32);
        self.set(F::E, els as u32);
        Ok(true)
    }

    // TRLC-LINKS: REQ-TC-002
    /// Types 12 and 13.
    fn do_kind(&mut self, k: Kind) -> Result<bool, EncodeError> {
        use FormId::*;
        let (T12a | T12aUreg | T13a, Kind::Do { count, term, rel }) = (self.f.id, k) else {
            return Ok(false);
        };
        self.set(F::Rel24, signed_field(F::Rel24, 24, rel)?);
        match (self.f.id, count) {
            (T12a, Some(LoopCount::Imm(n))) if term == Cond::LCE => self.set(F::Count16, n as u32),
            (T12aUreg, Some(LoopCount::Ureg(u))) if term == Cond::LCE => {
                self.set(F::Ureg, u.0 as u32)
            }
            (T13a, None) => self.set(F::Term, term.0 as u32),
            _ => return bad("loop form mismatch"),
        }
        Ok(true)
    }

    // TRLC-LINKS: REQ-TC-002
    /// Types 17, 18, 20-22 and 25, and the compute/move forms.
    fn data_kind(&mut self, k: Kind) -> Result<bool, EncodeError> {
        let id = self.f.id;
        match k {
            Kind::LoadImm { dst, data } => self.load_imm_kind(dst, data),
            Kind::Bit { op, sreg, data } if id == FormId::T18a => {
                if !sreg.is_sreg() {
                    return bad("BIT operates on system registers");
                }
                self.set(F::Bop, op.code());
                self.set(F::Sreg, sreg.index() as u32);
                self.set(F::Data32, data);
                Ok(true)
            }
            Kind::Stack(s) if id == FormId::T20a => {
                self.set(F::Stack, s.bits());
                Ok(true)
            }
            Kind::Cjump(t) => self.cjump_kind(t),
            Kind::Plain => Ok(plain_form(id)),
            _ => Ok(SIMPLE_KINDS.contains(&(id, k))),
        }
    }

    // TRLC-LINKS: REQ-TC-002
    /// Type 17.
    fn load_imm_kind(&mut self, dst: Ureg, data: u32) -> Result<bool, EncodeError> {
        let data = match self.f.id {
            FormId::T17a => data,
            FormId::T17b => {
                let d = data16(F::Data16, data)?;
                self.set(F::Ureg, dst.0 as u32);
                self.set(F::Data16, d);
                return Ok(true);
            }
            _ => return Ok(false),
        };
        self.set(F::Ureg, dst.0 as u32);
        self.set(F::Data32, data);
        Ok(true)
    }

    // TRLC-LINKS: REQ-TC-002
    /// Type 25 CJUMP.
    fn cjump_kind(&mut self, t: Target) -> Result<bool, EncodeError> {
        match (self.f.id, t) {
            (FormId::T25a, Target::Abs(a)) => self.set(F::Addr24, a),
            (FormId::T25aRel, Target::Rel(r)) => self.set(F::Rel24, signed_field(F::Rel24, 24, r)?),
            _ => return Ok(false),
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Small deterministic PRNG (xorshift64*).
    pub(crate) struct Rng(u64);
    impl Rng {
        pub(crate) fn new(s: u64) -> Rng {
            Rng(s | 1)
        }
        pub(crate) fn next(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }
    }

    /// Fixed bits inside the value and the instruction; fields inside the instruction,
    /// disjoint from each other and from the fixed and VISA-zero bits.
    fn check_layout(f: &Form) {
        assert_eq!(f.value & !f.mask, 0, "{:?}", f.id);
        assert_eq!(f.mask & !size_mask(f.size), 0, "{:?}", f.id);
        let mut seen = f.mask | f.visa_zero;
        for &(x, hi, lo) in f.fields {
            assert!(hi >= lo, "{:?} {x:?}", f.id);
            assert_eq!(seen & fm(hi, lo), 0, "{:?} field {x:?} overlaps", f.id);
            assert_eq!(fm(hi, lo) & !size_mask(f.size), 0, "{:?} {x:?}", f.id);
            seen |= fm(hi, lo);
        }
    }

    /// At most one form matches `w` in either space on either core.
    fn check_one_form(w: u64) {
        let cases =
            [Space::Isa, Space::Visa].map(|sp| [Cores::C214XX, Cores::PLUS].map(|c| (sp, c)));
        for (sp, core) in cases.into_iter().flatten() {
            let k: Vec<_> = FORMS
                .iter()
                .filter(|f| f.matches_on(w, sp, core))
                .map(|f| f.id)
                .collect();
            assert!(k.len() <= 1, "{w:012x} {sp:?} {core:?}: {k:?}");
        }
    }

    // TRLC-LINKS: REQ-TC-001
    #[test]
    fn forms_unique_and_consistent() {
        FORMS.iter().for_each(check_layout);
        // at most one form matches any word in either space
        let mut r = Rng::new(7);
        for n in 0..400_000u64 {
            let w = if n < 65536 {
                n << 32 | (r.next() & 0xFFFF_FFFF)
            } else {
                r.next() & fm(47, 0)
            };
            check_one_form(w);
        }
    }

    /// Every decodable instruction of `w` re-encodes to `w` (within its size); counts the forms.
    fn check_round_trip(w: u64, per_form: &mut std::collections::HashMap<FormId, u32>) {
        for sp in [Space::Isa, Space::Visa] {
            let Ok(i) = decode(w, sp) else {
                continue;
            };
            let sm = size_mask(i.size());
            assert_eq!(i.encode(), Ok(w & sm), "{w:012x} {sp:?} {i:?}");
            *per_form.entry(i.form).or_insert(0) += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-002
    #[test]
    fn round_trip_random() {
        let mut r = Rng::new(42);
        let mut per_form = std::collections::HashMap::new();
        for n in 0..2_000_000u64 {
            let mut w = r.next() & fm(47, 0);
            if n % 2 == 0 {
                // steer to a form: take its fixed bits
                let f = &FORMS[(n / 2) as usize % FORMS.len()];
                w = (w & !(f.mask | f.visa_zero)) | f.value;
            }
            check_round_trip(w, &mut per_form);
        }
        for f in FORMS.iter().filter(|f| f.cores.has(Cores::C214XX)) {
            assert!(
                per_form.get(&f.id).copied().unwrap_or(0) > 100,
                "{:?} rarely decoded",
                f.id
            );
        }
    }
}
