// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! The 23-bit COMPUTE field (PGR ch. 12, tables 12-1..12-12), the 12-bit short compute of type 2c
//! (PGR 12-12) and the shift-immediate field of type 6 (PGR 12-9..12-11).
//!
//! Every variant has an exact inverse: `Compute::decode(c).encode() == c` for every 23-bit `c`
//! (undefined opcodes decode to `Compute::Invalid(c)`).

use core::fmt;

/// Operation template of a single-function or multifunction operation. Placeholders: `Rn`, `Rx`,
/// `Ry` (fixed-point view) and `Fn`, `Fx`, `Fy` (float view of the same registers). Templates
/// double as the disassembly syntax (PGR ch. 11 headings) and the assembler's patterns.
pub type Template = &'static str;

/// ALU operations (PGR tables 12-3, 12-4). The discriminant is the 8-bit opcode (bits 19-12).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum AluOp {
    Add = 0x01,
    Sub = 0x02,
    AddCi = 0x05,
    SubCi = 0x06,
    Avg = 0x09,
    Comp = 0x0A,
    CompU = 0x0B,
    PassCi = 0x25,
    PassCiM1 = 0x26,
    Inc = 0x29,
    Dec = 0x2A,
    Neg = 0x22,
    Abs = 0x30,
    Pass = 0x21,
    And = 0x40,
    Or = 0x41,
    Xor = 0x42,
    Not = 0x43,
    Min = 0x61,
    Max = 0x62,
    Clip = 0x63,
    FAdd = 0x81,
    FSub = 0x82,
    FAbsAdd = 0x91,
    FAbsSub = 0x92,
    FAvg = 0x89,
    FComp = 0x8A,
    FNeg = 0xA2,
    FAbs = 0xB0,
    FPass = 0xA1,
    FRnd = 0xA5,
    Scalb = 0xBD,
    Mant = 0xAD,
    Logb = 0xC1,
    FixBy = 0xD9,
    Fix = 0xC9,
    TruncBy = 0xDD,
    Trunc = 0xCD,
    FloatBy = 0xDA,
    Float = 0xCA,
    Recips = 0xC4,
    Rsqrts = 0xC5,
    Copysign = 0xE0,
    FMin = 0xE1,
    FMax = 0xE2,
    FClip = 0xE3,
}

/// (opcode, template) for every ALU operation, PGR tables 12-3 and 12-4.
pub const ALU_OPS: &[(AluOp, Template)] = &[
    (AluOp::Add, "Rn = Rx + Ry"),
    (AluOp::Sub, "Rn = Rx - Ry"),
    (AluOp::AddCi, "Rn = Rx + Ry + CI"),
    (AluOp::SubCi, "Rn = Rx - Ry + CI - 1"),
    (AluOp::Avg, "Rn = (Rx + Ry)/2"),
    (AluOp::Comp, "COMP(Rx, Ry)"),
    (AluOp::CompU, "COMPU(Rx, Ry)"),
    (AluOp::PassCi, "Rn = Rx + CI"),
    (AluOp::PassCiM1, "Rn = Rx + CI - 1"),
    (AluOp::Inc, "Rn = Rx + 1"),
    (AluOp::Dec, "Rn = Rx - 1"),
    (AluOp::Neg, "Rn = -Rx"),
    (AluOp::Abs, "Rn = ABS Rx"),
    (AluOp::Pass, "Rn = PASS Rx"),
    (AluOp::And, "Rn = Rx AND Ry"),
    (AluOp::Or, "Rn = Rx OR Ry"),
    (AluOp::Xor, "Rn = Rx XOR Ry"),
    (AluOp::Not, "Rn = NOT Rx"),
    (AluOp::Min, "Rn = MIN(Rx, Ry)"),
    (AluOp::Max, "Rn = MAX(Rx, Ry)"),
    (AluOp::Clip, "Rn = CLIP Rx BY Ry"),
    (AluOp::FAdd, "Fn = Fx + Fy"),
    (AluOp::FSub, "Fn = Fx - Fy"),
    (AluOp::FAbsAdd, "Fn = ABS (Fx + Fy)"),
    (AluOp::FAbsSub, "Fn = ABS (Fx - Fy)"),
    (AluOp::FAvg, "Fn = (Fx + Fy)/2"),
    (AluOp::FComp, "COMP(Fx, Fy)"),
    (AluOp::FNeg, "Fn = -Fx"),
    (AluOp::FAbs, "Fn = ABS Fx"),
    (AluOp::FPass, "Fn = PASS Fx"),
    (AluOp::FRnd, "Fn = RND Fx"),
    (AluOp::Scalb, "Fn = SCALB Fx BY Ry"),
    (AluOp::Mant, "Rn = MANT Fx"),
    (AluOp::Logb, "Rn = LOGB Fx"),
    (AluOp::FixBy, "Rn = FIX Fx BY Ry"),
    (AluOp::Fix, "Rn = FIX Fx"),
    (AluOp::TruncBy, "Rn = TRUNC Fx BY Ry"),
    (AluOp::Trunc, "Rn = TRUNC Fx"),
    (AluOp::FloatBy, "Fn = FLOAT Rx BY Ry"),
    (AluOp::Float, "Fn = FLOAT Rx"),
    (AluOp::Recips, "Fn = RECIPS Fx"),
    (AluOp::Rsqrts, "Fn = RSQRTS Fx"),
    (AluOp::Copysign, "Fn = Fx COPYSIGN Fy"),
    (AluOp::FMin, "Fn = MIN(Fx, Fy)"),
    (AluOp::FMax, "Fn = MAX(Fx, Fy)"),
    (AluOp::FClip, "Fn = CLIP Fx BY Fy"),
];

impl AluOp {
    // TRLC-LINKS: REQ-TC-001
    pub fn from_code(c: u8) -> Option<AluOp> {
        ALU_OPS.iter().find(|(o, _)| *o as u8 == c).map(|(o, _)| *o)
    }
    // TRLC-LINKS: REQ-TC-001
    pub fn template(self) -> Template {
        ALU_OPS
            .iter()
            .find(|(o, _)| *o == self)
            .map(|(_, t)| *t)
            .unwrap()
    }
    // TRLC-LINKS: REQ-TC-001
    /// Floating-point operation (opcode bit 7, PGR table 12-1).
    pub fn is_float(self) -> bool {
        self as u8 & 0x80 != 0
    }
    // TRLC-LINKS: REQ-TC-001
    /// The operation writes no result register (COMP, COMPU).
    pub fn is_compare(self) -> bool {
        matches!(self, AluOp::Comp | AluOp::CompU | AluOp::FComp)
    }
}

/// Shifter operations (PGR table 12-11). The discriminant is the 8-bit opcode; type 6 uses its
/// upper six bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ShiftOp {
    Lshift = 0x00,
    OrLshift = 0x20,
    Ashift = 0x04,
    OrAshift = 0x24,
    Rot = 0x08,
    Bclr = 0xC4,
    Bset = 0xC0,
    Btgl = 0xC8,
    Btst = 0xCC,
    Fdep = 0x44,
    FdepSe = 0x4C,
    OrFdep = 0x64,
    OrFdepSe = 0x6C,
    Fext = 0x40,
    FextSe = 0x48,
    Exp = 0x80,
    ExpEx = 0x84,
    Leftz = 0x88,
    Lefto = 0x8C,
    Fpack = 0x90,
    Funpack = 0x94,
    Bitdep = 0x74,
    Bitext = 0x50,
    BitextNu = 0x58,
    BffwrpSet = 0x7C,
    BffwrpGet = 0x70,
}

/// How the y operand of a shifter operation is written and what its immediate means.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShiftImmKind {
    /// No y operand.
    None,
    /// Signed 8-bit shift count `<data8>` (LSHIFT, ASHIFT, ROT).
    Signed8,
    /// Unsigned bit number `<data8>` (BSET, BCLR, BTGL, BTST).
    Unsigned8,
    /// `<bit6>:<len6>` (FDEP, FEXT); 12-bit immediate = len6 << 6 | bit6 (PGR 10-2 DATAEX).
    BitLen,
    /// `<bitlen12>` (BITDEP, BITEXT).
    BitLen12,
    /// `<data7>` (BFFWRP =).
    Data7,
}

/// (opcode, register-form template, immediate-form template, immediate kind), PGR table 12-11.
/// In immediate templates `Y` is the immediate.
pub const SHIFT_OPS: &[(ShiftOp, Template, Template, ShiftImmKind)] = &[
    (
        ShiftOp::Lshift,
        "Rn = LSHIFT Rx BY Ry",
        "Rn = LSHIFT Rx BY Y",
        ShiftImmKind::Signed8,
    ),
    (
        ShiftOp::OrLshift,
        "Rn = Rn OR LSHIFT Rx BY Ry",
        "Rn = Rn OR LSHIFT Rx BY Y",
        ShiftImmKind::Signed8,
    ),
    (
        ShiftOp::Ashift,
        "Rn = ASHIFT Rx BY Ry",
        "Rn = ASHIFT Rx BY Y",
        ShiftImmKind::Signed8,
    ),
    (
        ShiftOp::OrAshift,
        "Rn = Rn OR ASHIFT Rx BY Ry",
        "Rn = Rn OR ASHIFT Rx BY Y",
        ShiftImmKind::Signed8,
    ),
    (
        ShiftOp::Rot,
        "Rn = ROT Rx BY Ry",
        "Rn = ROT Rx BY Y",
        ShiftImmKind::Signed8,
    ),
    (
        ShiftOp::Bclr,
        "Rn = BCLR Rx BY Ry",
        "Rn = BCLR Rx BY Y",
        ShiftImmKind::Unsigned8,
    ),
    (
        ShiftOp::Bset,
        "Rn = BSET Rx BY Ry",
        "Rn = BSET Rx BY Y",
        ShiftImmKind::Unsigned8,
    ),
    (
        ShiftOp::Btgl,
        "Rn = BTGL Rx BY Ry",
        "Rn = BTGL Rx BY Y",
        ShiftImmKind::Unsigned8,
    ),
    (
        ShiftOp::Btst,
        "BTST Rx BY Ry",
        "BTST Rx BY Y",
        ShiftImmKind::Unsigned8,
    ),
    (
        ShiftOp::Fdep,
        "Rn = FDEP Rx BY Ry",
        "Rn = FDEP Rx BY Y",
        ShiftImmKind::BitLen,
    ),
    (
        ShiftOp::FdepSe,
        "Rn = FDEP Rx BY Ry (SE)",
        "Rn = FDEP Rx BY Y (SE)",
        ShiftImmKind::BitLen,
    ),
    (
        ShiftOp::OrFdep,
        "Rn = Rn OR FDEP Rx BY Ry",
        "Rn = Rn OR FDEP Rx BY Y",
        ShiftImmKind::BitLen,
    ),
    (
        ShiftOp::OrFdepSe,
        "Rn = Rn OR FDEP Rx BY Ry (SE)",
        "Rn = Rn OR FDEP Rx BY Y (SE)",
        ShiftImmKind::BitLen,
    ),
    (
        ShiftOp::Fext,
        "Rn = FEXT Rx BY Ry",
        "Rn = FEXT Rx BY Y",
        ShiftImmKind::BitLen,
    ),
    (
        ShiftOp::FextSe,
        "Rn = FEXT Rx BY Ry (SE)",
        "Rn = FEXT Rx BY Y (SE)",
        ShiftImmKind::BitLen,
    ),
    (ShiftOp::Exp, "Rn = EXP Rx", "", ShiftImmKind::None),
    (ShiftOp::ExpEx, "Rn = EXP Rx (EX)", "", ShiftImmKind::None),
    (ShiftOp::Leftz, "Rn = LEFTZ Rx", "", ShiftImmKind::None),
    (ShiftOp::Lefto, "Rn = LEFTO Rx", "", ShiftImmKind::None),
    (ShiftOp::Fpack, "Rn = FPACK Fx", "", ShiftImmKind::None),
    (ShiftOp::Funpack, "Fn = FUNPACK Rx", "", ShiftImmKind::None),
    (
        ShiftOp::Bitdep,
        "BITDEP Rx BY Ry",
        "BITDEP Rx BY Y",
        ShiftImmKind::BitLen12,
    ),
    (
        ShiftOp::Bitext,
        "Rn = BITEXT Rx",
        "Rn = BITEXT Y",
        ShiftImmKind::BitLen12,
    ),
    (
        ShiftOp::BitextNu,
        "Rn = BITEXT Rx (NU)",
        "Rn = BITEXT Y (NU)",
        ShiftImmKind::BitLen12,
    ),
    // PGR 11-89 does not say which register field holds Rn of "BFFWRP = Rn"; the x-input field
    // is used (docs/open-questions.md #bffwrp-field).
    (
        ShiftOp::BffwrpSet,
        "BFFWRP = Rx",
        "BFFWRP = Y",
        ShiftImmKind::Data7,
    ),
    (ShiftOp::BffwrpGet, "Rn = BFFWRP", "", ShiftImmKind::None),
];

impl ShiftOp {
    // TRLC-LINKS: REQ-TC-001
    pub fn from_code(c: u8) -> Option<ShiftOp> {
        SHIFT_OPS.iter().find(|e| e.0 as u8 == c).map(|e| e.0)
    }
    // TRLC-LINKS: REQ-TC-001
    fn entry(self) -> &'static (ShiftOp, Template, Template, ShiftImmKind) {
        SHIFT_OPS.iter().find(|e| e.0 == self).unwrap()
    }
    // TRLC-LINKS: REQ-TC-001
    pub fn template(self) -> Template {
        self.entry().1
    }
    // TRLC-LINKS: REQ-TC-001
    pub fn imm_template(self) -> Template {
        self.entry().2
    }
    // TRLC-LINKS: REQ-TC-001
    pub fn imm_kind(self) -> ShiftImmKind {
        self.entry().3
    }
    // TRLC-LINKS: REQ-TC-001
    /// The operation has a shift-immediate (type 6) form.
    pub fn has_imm_form(self) -> bool {
        !self.entry().2.is_empty()
    }
}

/// Multiplier fixed-point operand modifiers (PGR tables 12-7..12-9).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct MulMod {
    /// x input signed.
    pub xs: bool,
    /// y input signed.
    pub ys: bool,
    /// Fractional (else integer).
    pub frac: bool,
    /// Round the result (only with fractional, PGR table 12-7).
    pub rnd: bool,
}

impl fmt::Display for MulMod {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = |b| if b { 'S' } else { 'U' };
        write!(
            f,
            "({}{}{}{})",
            s(self.xs),
            s(self.ys),
            if self.frac { 'F' } else { 'I' },
            if self.rnd { "R" } else { "" }
        )
    }
}

/// Multiply result register.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mr {
    Mrf,
    Mrb,
}
impl Mr {
    // TRLC-LINKS: REQ-TC-001
    fn from_bit(b: u32) -> Mr {
        if b & 1 != 0 {
            Mr::Mrb
        } else {
            Mr::Mrf
        }
    }
    // TRLC-LINKS: REQ-TC-002
    fn bit(self) -> u32 {
        (self == Mr::Mrb) as u32
    }
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    pub fn name(self) -> &'static str {
        match self {
            Mr::Mrf => "MRF",
            Mr::Mrb => "MRB",
        }
    }
}

/// Destination of a multiplier operation: a data register or an MR register.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MulDst {
    Rn,
    Mr(Mr),
}

/// Multiplier operations (PGR tables 12-5, 12-6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MulOp {
    /// `Rn|MRx = Rx * Ry mod1`: opcode 01yx f d d r.
    Mul { dst: MulDst, m: MulMod },
    /// `Rn|MRx = MRx +/- Rx * Ry mod1`: opcode 1s yx f d d r (s = 1 subtract). For `Rn =` the
    /// accumulator is `acc`; for `MRx =` it is the destination.
    Mac {
        sub: bool,
        acc: Mr,
        to_rn: bool,
        m: MulMod,
    },
    /// `Rn|MRx = SAT MRx mod2`: 0000 f d d x.
    Sat {
        src: Mr,
        to_rn: bool,
        signed: bool,
        frac: bool,
    },
    /// `Rn|MRx = RND MRx mod3`: 0001 1 d d x.
    Rnd { src: Mr, to_rn: bool, signed: bool },
    /// `MRx = 0`: 0001 0 1 d 0.
    Clear(Mr),
    /// `Fn = Fx * Fy`: 0011 0000.
    FMul,
}

impl MulOp {
    // TRLC-LINKS: REQ-TC-001
    pub fn decode(op: u8) -> Option<MulOp> {
        let o = op as u32;
        let m = MulMod {
            ys: o & 0x20 != 0,
            xs: o & 0x10 != 0,
            frac: o & 8 != 0,
            rnd: o & 1 != 0,
        };
        let dd = (o >> 1) & 3;
        match o >> 6 {
            1 => MulOp::decode_mul(m, dd),
            2 | 3 => (!m.rnd || m.frac).then_some(MulOp::Mac {
                sub: o >> 6 == 3,
                acc: Mr::from_bit(dd),
                to_rn: dd < 2,
                m,
            }),
            _ => MulOp::decode_mr(o, dd),
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// Opcodes 01yx f d d r: `Rn|MRx = Rx * Ry mod1`.
    fn decode_mul(m: MulMod, dd: u32) -> Option<MulOp> {
        if m.rnd && !m.frac {
            return None;
        }
        let dst = match dd {
            0 => MulDst::Rn,
            2 => MulDst::Mr(Mr::Mrf),
            3 => MulDst::Mr(Mr::Mrb),
            _ => return None,
        };
        Some(MulOp::Mul { dst, m })
    }

    // TRLC-LINKS: REQ-TC-001
    /// Opcodes 00xx xxxx: SAT, RND, MR clear and the float multiply.
    fn decode_mr(o: u32, dd: u32) -> Option<MulOp> {
        let (src, to_rn, signed) = (Mr::from_bit(dd), dd < 2, o & 1 != 0);
        match o >> 4 {
            _ if o == 0x30 => Some(MulOp::FMul),
            0 => Some(MulOp::Sat {
                src,
                to_rn,
                signed,
                frac: o & 8 != 0,
            }),
            1 if o & 8 != 0 => Some(MulOp::Rnd { src, to_rn, signed }),
            1 if o & !2 == 0x14 => Some(MulOp::Clear(Mr::from_bit(dd))),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-002
    pub fn encode(self) -> u8 {
        let v = match self {
            MulOp::Mul { dst, m } => 0x40 | mod_bits(m) | mul_dd(dst) << 1,
            MulOp::Mac { sub, acc, to_rn, m } => {
                0x80 | (sub as u32) << 6 | mod_bits(m) | dd_bits(to_rn, acc) << 1
            }
            MulOp::Sat {
                src,
                to_rn,
                signed,
                frac,
            } => (frac as u32) << 3 | dd_bits(to_rn, src) << 1 | signed as u32,
            MulOp::Rnd { src, to_rn, signed } => 0x18 | dd_bits(to_rn, src) << 1 | signed as u32,
            MulOp::Clear(r) => 0x14 | r.bit() << 1,
            MulOp::FMul => 0x30,
        };
        v as u8
    }

    // TRLC-LINKS: REQ-TC-001
    /// Writes a data register (rather than an MR register).
    pub fn writes_rn(self) -> bool {
        match self {
            MulOp::Mul { dst, .. } => dst == MulDst::Rn,
            MulOp::Mac { to_rn, .. } | MulOp::Sat { to_rn, .. } | MulOp::Rnd { to_rn, .. } => to_rn,
            MulOp::Clear(_) => false,
            MulOp::FMul => true,
        }
    }

    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn text(self, rn: u8, rx: u8, ry: u8) -> String {
        let dst = |to_rn: bool, r: Mr| {
            if to_rn {
                format!("R{rn}")
            } else {
                r.name().to_string()
            }
        };
        let su = |s: bool| if s { 'S' } else { 'U' };
        match self {
            MulOp::Mul { dst: d, m } => {
                let t = match d {
                    MulDst::Rn => format!("R{rn}"),
                    MulDst::Mr(r) => r.name().to_string(),
                };
                format!("{t} = R{rx} * R{ry} {m}")
            }
            MulOp::Mac { sub, acc, to_rn, m } => format!(
                "{} = {} {} R{rx} * R{ry} {m}",
                dst(to_rn, acc),
                acc.name(),
                if sub { '-' } else { '+' }
            ),
            MulOp::Sat {
                src,
                to_rn,
                signed,
                frac,
            } => format!(
                "{} = SAT {} ({}{})",
                dst(to_rn, src),
                src.name(),
                su(signed),
                if frac { 'F' } else { 'I' }
            ),
            MulOp::Rnd { src, to_rn, signed } => {
                format!("{} = RND {} ({}F)", dst(to_rn, src), src.name(), su(signed))
            }
            MulOp::Clear(r) => format!("{} = 0", r.name()),
            MulOp::FMul => format!("F{rn} = F{rx} * F{ry}"),
        }
    }
}

// TRLC-LINKS: REQ-TC-002
/// The modifier bits of a multiplier opcode (y and x signed, fractional, rounding).
fn mod_bits(m: MulMod) -> u32 {
    (m.ys as u32) << 5 | (m.xs as u32) << 4 | (m.frac as u32) << 3 | m.rnd as u32
}

// TRLC-LINKS: REQ-TC-002
/// The `d d` bits of a MAC, SAT or RND opcode: the MR register, and whether the result goes to it
/// or to Rn.
fn dd_bits(to_rn: bool, r: Mr) -> u32 {
    if to_rn {
        r.bit()
    } else {
        2 | r.bit()
    }
}

// TRLC-LINKS: REQ-TC-002
/// The `d d` bits of a multiply opcode.
fn mul_dd(dst: MulDst) -> u32 {
    match dst {
        MulDst::Rn => 0,
        MulDst::Mr(r) => 2 | r.bit(),
    }
}

/// MR register parts for MR data moves (PGR table 12-10).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MrPart {
    pub mr: Mr,
    /// 0 = MR0 (bits 31-0), 1 = MR1 (63-32), 2 = MR2 (79-64).
    pub part: u8,
}
impl MrPart {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    pub fn name(self) -> String {
        format!(
            "MR{}{}",
            self.part,
            if self.mr == Mr::Mrb { 'B' } else { 'F' }
        )
    }
}

/// The ALU half of a multiplier/ALU multifunction (PGR table 12-12, bits 17-16 / 18-16).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MfAlu {
    Add,
    Sub,
    Avg,
    FAdd,
    FSub,
    FloatBy,
    FixBy,
    FAvg,
    FAbs,
    FMax,
    FMin,
}

/// The multiplier half of a fixed-point multiplier/ALU multifunction (table 12-12, bits 21-18).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MfMul {
    /// `Rm = R3-0 * R7-4 (SSFR)`
    Mul,
    /// `MRF = MRF + R3-0 * R7-4 (SSF)`
    MrfAdd,
    /// `Rm = MRF + R3-0 * R7-4 (SSFR)`
    RmAdd,
    /// `MRF = MRF - R3-0 * R7-4 (SSF)`
    MrfSub,
    /// `Rm = MRF - R3-0 * R7-4 (SSFR)`
    RmSub,
    /// `Fm = F3-0 * F7-4`
    FMul,
}

/// A decoded COMPUTE field.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Compute {
    /// All-zero field: no operation.
    Nop,
    Alu {
        op: AluOp,
        rn: u8,
        rx: u8,
        ry: u8,
    },
    Mul {
        op: MulOp,
        rn: u8,
        rx: u8,
        ry: u8,
    },
    Shift {
        op: ShiftOp,
        rn: u8,
        rx: u8,
        ry: u8,
    },
    /// `Ra = Rx + Ry, Rs = Rx - Ry` (float when `float`), PGR 12-13.
    DualAddSub {
        float: bool,
        ra: u8,
        rs: u8,
        rx: u8,
        ry: u8,
    },
    /// `Rn = MRxx` (`to_mr` false) or `MRxx = Rn`, PGR 12-9.
    MrMove {
        to_mr: bool,
        part: MrPart,
        dreg: u8,
    },
    /// Multiplier and ALU, PGR 12-15. Register fields are absolute numbers (xm 0-3, ym 4-7,
    /// xa 8-11, ya 12-15).
    MulAlu {
        mul: MfMul,
        alu: MfAlu,
        rm: u8,
        ra: u8,
        xm: u8,
        ym: u8,
        xa: u8,
        ya: u8,
    },
    /// Multiplier and dual add/subtract, PGR 12-14.
    MulDualAddSub {
        float: bool,
        rm: u8,
        ra: u8,
        rs: u8,
        xm: u8,
        ym: u8,
        xa: u8,
        ya: u8,
    },
    /// Undefined opcode (raw 23-bit field).
    Invalid(u32),
}

/// Table 12-12: (opcode bits 21-16, multiplier half, ALU half).
pub const MULALU_OPS: &[(u8, MfMul, MfAlu)] = &[
    (0x04, MfMul::Mul, MfAlu::Add),
    (0x05, MfMul::Mul, MfAlu::Sub),
    (0x06, MfMul::Mul, MfAlu::Avg),
    (0x08, MfMul::MrfAdd, MfAlu::Add),
    (0x09, MfMul::MrfAdd, MfAlu::Sub),
    (0x0A, MfMul::MrfAdd, MfAlu::Avg),
    (0x0C, MfMul::RmAdd, MfAlu::Add),
    (0x0D, MfMul::RmAdd, MfAlu::Sub),
    (0x0E, MfMul::RmAdd, MfAlu::Avg),
    (0x10, MfMul::MrfSub, MfAlu::Add),
    (0x11, MfMul::MrfSub, MfAlu::Sub),
    (0x12, MfMul::MrfSub, MfAlu::Avg),
    (0x14, MfMul::RmSub, MfAlu::Add),
    (0x15, MfMul::RmSub, MfAlu::Sub),
    (0x16, MfMul::RmSub, MfAlu::Avg),
    (0x18, MfMul::FMul, MfAlu::FAdd),
    (0x19, MfMul::FMul, MfAlu::FSub),
    (0x1A, MfMul::FMul, MfAlu::FloatBy),
    (0x1B, MfMul::FMul, MfAlu::FixBy),
    (0x1C, MfMul::FMul, MfAlu::FAvg),
    (0x1D, MfMul::FMul, MfAlu::FAbs),
    (0x1E, MfMul::FMul, MfAlu::FMax),
    (0x1F, MfMul::FMul, MfAlu::FMin),
];

// TRLC-LINKS: REQ-TC-001
const fn bits(w: u32, hi: u32, lo: u32) -> u32 {
    (w >> lo) & ((1 << (hi - lo + 1)) - 1)
}

impl Compute {
    // TRLC-LINKS: REQ-TC-001
    /// Decode a 23-bit COMPUTE field (PGR table 12-1).
    pub fn decode(c: u32) -> Compute {
        let c = c & 0x7F_FFFF;
        if c == 0 {
            Compute::Nop
        } else if c >> 22 == 0 {
            Compute::decode_single(c)
        } else {
            Compute::decode_multi(c)
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// A single-function compute (bit 22 = 0): ALU, multiplier, shifter, dual add/subtract.
    fn decode_single(c: u32) -> Compute {
        let rn = bits(c, 11, 8) as u8;
        let rx = bits(c, 7, 4) as u8;
        let ry = bits(c, 3, 0) as u8;
        let op = bits(c, 19, 12) as u8;
        let d = match bits(c, 21, 20) {
            0 if op & 0x70 == 0x70 => Some(Compute::DualAddSub {
                float: op & 0x80 != 0,
                ra: rn,
                rs: op & 15,
                rx,
                ry,
            }),
            0 => AluOp::from_code(op).map(|op| Compute::Alu { op, rn, rx, ry }),
            1 => MulOp::decode(op).map(|op| Compute::Mul { op, rn, rx, ry }),
            2 => ShiftOp::from_code(op).map(|op| Compute::Shift { op, rn, rx, ry }),
            _ => None,
        };
        d.unwrap_or(Compute::Invalid(c))
    }

    // TRLC-LINKS: REQ-TC-001
    /// A multifunction compute (bit 22 = 1): MR data moves, multiplier with ALU or with dual
    /// add/subtract.
    fn decode_multi(c: u32) -> Compute {
        let xm = bits(c, 7, 6) as u8;
        let ym = 4 + bits(c, 5, 4) as u8;
        let xa = 8 + bits(c, 3, 2) as u8;
        let ya = 12 + bits(c, 1, 0) as u8;
        let rm = bits(c, 15, 12) as u8;
        let ra = bits(c, 11, 8) as u8;
        if bits(c, 21, 21) == 1 {
            return Compute::MulDualAddSub {
                float: bits(c, 20, 20) == 1,
                rm,
                ra,
                rs: bits(c, 19, 16) as u8,
                xm,
                ym,
                xa,
                ya,
            };
        }
        let op6 = bits(c, 21, 16) as u8;
        if op6 >> 1 == 0 {
            return Compute::decode_mr_move(c, op6);
        }
        match MULALU_OPS.iter().find(|e| e.0 == op6) {
            Some(&(_, mul, alu)) => Compute::MulAlu {
                mul,
                alu,
                rm,
                ra,
                xm,
                ym,
                xa,
                ya,
            },
            None => Compute::Invalid(c),
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// MR data move: 100000 D OPCODE DREG, bits 7-0 unused (PGR 12-9).
    fn decode_mr_move(c: u32, op6: u8) -> Compute {
        let o = bits(c, 15, 12);
        if o & 3 == 3 || o > 7 || c & 0xFF != 0 {
            return Compute::Invalid(c);
        }
        let part = MrPart {
            mr: if o & 4 != 0 { Mr::Mrb } else { Mr::Mrf },
            part: (o & 3) as u8,
        };
        Compute::MrMove {
            to_mr: op6 & 1 != 0,
            part,
            dreg: bits(c, 11, 8) as u8,
        }
    }

    // TRLC-LINKS: REQ-TC-002
    /// Encode to the 23-bit field. Returns `None` when register numbers are out of the ranges the
    /// encoding allows (multifunction operand groups, PGR 12-14).
    pub fn encode(self) -> Option<u32> {
        match self {
            Compute::Nop => Some(0),
            Compute::Invalid(c) => Some(c & 0x7F_FFFF),
            Compute::MrMove { .. } | Compute::MulAlu { .. } | Compute::MulDualAddSub { .. } => {
                self.encode_multi()
            }
            _ => self.encode_single(),
        }
    }

    // TRLC-LINKS: REQ-TC-002
    /// [`Compute::encode`] of a single-function compute.
    fn encode_single(self) -> Option<u32> {
        match self {
            Compute::Alu { op, rn, rx, ry } => Some((op as u32) << 12 | regs([rn, rx, ry])?),
            Compute::Mul { op, rn, rx, ry } => {
                Some(1 << 20 | (op.encode() as u32) << 12 | regs([rn, rx, ry])?)
            }
            Compute::Shift { op, rn, rx, ry } => {
                Some(2 << 20 | (op as u32) << 12 | regs([rn, rx, ry])?)
            }
            Compute::DualAddSub {
                float,
                ra,
                rs,
                rx,
                ry,
            } => Some((if float { 0xF0 } else { 0x70 } | r4(rs)?) << 12 | regs([ra, rx, ry])?),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-002
    /// [`Compute::encode`] of a multifunction compute.
    fn encode_multi(self) -> Option<u32> {
        match self {
            Compute::MrMove { to_mr, part, dreg } => {
                if part.part > 2 {
                    return None;
                }
                let o = (part.mr == Mr::Mrb) as u32 * 4 + part.part as u32;
                Some(1 << 22 | (to_mr as u32) << 16 | o << 12 | r4(dreg)? << 8)
            }
            Compute::MulAlu {
                mul,
                alu,
                rm,
                ra,
                xm,
                ym,
                xa,
                ya,
            } => {
                let op6 = MULALU_OPS.iter().find(|e| e.1 == mul && e.2 == alu)?.0 as u32;
                Some(1 << 22 | op6 << 16 | regs([rm, ra, 0])? << 4 | mf_operands([xm, ym, xa, ya])?)
            }
            Compute::MulDualAddSub {
                float,
                rm,
                ra,
                rs,
                xm,
                ym,
                xa,
                ya,
            } => Some(
                1 << 22
                    | 1 << 21
                    | (float as u32) << 20
                    | regs([rs, rm, ra])? << 8
                    | mf_operands([xm, ym, xa, ya])?,
            ),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-001
    /// Writes nothing (NOP).
    pub fn is_nop(self) -> bool {
        self == Compute::Nop
    }
}

// TRLC-LINKS: REQ-TC-002
/// A register number of a 4-bit field.
fn r4(r: u8) -> Option<u32> {
    (r < 16).then_some(r as u32)
}

// TRLC-LINKS: REQ-TC-002
/// Three 4-bit register fields at bits 11-8, 7-4 and 3-0.
fn regs([a, b, c]: [u8; 3]) -> Option<u32> {
    Some(r4(a)? << 8 | r4(b)? << 4 | r4(c)?)
}

// TRLC-LINKS: REQ-TC-002
/// The multifunction operand fields (bits 7-0): x and y of the multiplier (R0-R3, R4-R7) and
/// of the ALU (R8-R11, R12-R15).
fn mf_operands([xm, ym, xa, ya]: [u8; 4]) -> Option<u32> {
    let grp = |r: u8, base: u8| (r >= base && r < base + 4).then_some((r - base) as u32);
    Some(grp(xm, 0)? << 6 | grp(ym, 4)? << 4 | grp(xa, 8)? << 2 | grp(ya, 12)?)
}

// TRLC-LINKS: REQ-TC-040, REQ-TC-010
/// Substitute register numbers into a template (`regs`: n, x, y).
pub fn fill(t: Template, regs: [u8; 3]) -> String {
    let mut out = String::with_capacity(t.len() + 8);
    let b = t.as_bytes();
    let mut i = 0;
    while i < b.len() {
        out.push(b[i] as char);
        match placeholder(b, i) {
            Some(k) => {
                out.push_str(&regs[k].to_string());
                i += 2;
            }
            None => i += 1,
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-040, REQ-TC-010
/// The register (0 = n, 1 = x, 2 = y) of a placeholder `Rn`, `Fx`, ... standing alone at `i`.
fn placeholder(b: &[u8], i: usize) -> Option<usize> {
    let k = match b.get(i..i + 2)? {
        [b'R' | b'F', c] => b"nxy".iter().position(|x| x == c)?,
        _ => return None,
    };
    let prev_ok = i == 0 || !b[i - 1].is_ascii_alphanumeric();
    let next_ok = b.get(i + 2).is_none_or(|c| !c.is_ascii_alphanumeric());
    (prev_ok && next_ok).then_some(k)
}

// TRLC-LINKS: REQ-TC-040, REQ-TC-003
/// The ALU half of a multiplier/ALU multifunction (`[ra, xa, ya]`).
fn mf_alu_text(alu: MfAlu, regs: [u8; 3]) -> String {
    let t = MF_ALU_TEXT.iter().find(|e| e.0 == alu).map_or("", |e| e.1);
    fill(t, regs)
}

/// The syntax of the ALU halves (PGR table 12-12).
const MF_ALU_TEXT: [(MfAlu, Template); 11] = [
    (MfAlu::Add, "Rn = Rx + Ry"),
    (MfAlu::Sub, "Rn = Rx - Ry"),
    (MfAlu::Avg, "Rn = (Rx + Ry)/2"),
    (MfAlu::FAdd, "Fn = Fx + Fy"),
    (MfAlu::FSub, "Fn = Fx - Fy"),
    (MfAlu::FloatBy, "Fn = FLOAT Rx BY Ry"),
    (MfAlu::FixBy, "Rn = FIX Fx BY Ry"),
    (MfAlu::FAvg, "Fn = (Fx + Fy)/2"),
    (MfAlu::FAbs, "Fn = ABS Fx"),
    (MfAlu::FMax, "Fn = MAX(Fx, Fy)"),
    (MfAlu::FMin, "Fn = MIN(Fx, Fy)"),
];

// TRLC-LINKS: REQ-TC-040, REQ-TC-003
/// The multiplier half of a multiplier/ALU multifunction (`[rm, xm, ym]`).
fn mf_mul_text(mul: MfMul, [rm, xm, ym]: [u8; 3]) -> String {
    match mul {
        MfMul::Mul => format!("R{rm} = R{xm} * R{ym} (SSFR)"),
        MfMul::MrfAdd => format!("MRF = MRF + R{xm} * R{ym} (SSF)"),
        MfMul::RmAdd => format!("R{rm} = MRF + R{xm} * R{ym} (SSFR)"),
        MfMul::MrfSub => format!("MRF = MRF - R{xm} * R{ym} (SSF)"),
        MfMul::RmSub => format!("R{rm} = MRF - R{xm} * R{ym} (SSFR)"),
        MfMul::FMul => format!("F{rm} = F{xm} * F{ym}"),
    }
}

impl fmt::Display for Compute {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Compute::Nop => f.write_str("NOP"),
            Compute::Invalid(c) => write!(f, ".COMPUTE {c:#08X}"),
            Compute::MrMove {
                to_mr: true,
                part,
                dreg,
            } => write!(f, "{} = R{dreg}", part.name()),
            Compute::MrMove { part, dreg, .. } => write!(f, "R{dreg} = {}", part.name()),
            Compute::MulAlu { .. } | Compute::MulDualAddSub { .. } => self.multi_text(f),
            _ => self.single_text(f),
        }
    }
}

impl Compute {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// The text of a single-function compute.
    fn single_text(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Compute::Alu { op, rn, rx, ry } => f.write_str(&fill(op.template(), [rn, rx, ry])),
            Compute::Mul { op, rn, rx, ry } => f.write_str(&op.text(rn, rx, ry)),
            Compute::Shift { op, rn, rx, ry } => f.write_str(&fill(op.template(), [rn, rx, ry])),
            Compute::DualAddSub {
                float,
                ra,
                rs,
                rx,
                ry,
            } => {
                let p = if float { 'F' } else { 'R' };
                write!(
                    f,
                    "{p}{ra} = {p}{rx} + {p}{ry}, {p}{rs} = {p}{rx} - {p}{ry}"
                )
            }
            _ => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// The text of a multifunction compute.
    fn multi_text(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Compute::MulAlu {
                mul,
                alu,
                rm,
                ra,
                xm,
                ym,
                xa,
                ya,
            } => {
                write!(
                    f,
                    "{}, {}",
                    mf_mul_text(mul, [rm, xm, ym]),
                    mf_alu_text(alu, [ra, xa, ya])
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
            } => write!(
                f,
                "F{rm} = F{xm} * F{ym}, F{ra} = F{xa} + F{ya}, F{rs} = F{xa} - F{ya}"
            ),
            Compute::MulDualAddSub {
                rm,
                ra,
                rs,
                xm,
                ym,
                xa,
                ya,
                ..
            } => write!(
                f,
                "R{rm} = R{xm} * R{ym} (SSFR), R{ra} = R{xa} + R{ya}, R{rs} = R{xa} - R{ya}"
            ),
            _ => Ok(()),
        }
    }
}

/// Type 2c short compute operations (PGR 12-12): (OP, template). In VISA space only.
pub const SHORT_OPS: [Template; 16] = [
    "Rn = Rn + Rx",
    "Rn = Rn - Rx",
    "Rn = PASS Rx",
    "COMP(Rn, Rx)",
    "Rn = NOT Rx",
    "Rn = Rx + 1",
    "Rn = Rx - 1",
    "Rn = Rn * Rx (SSI)",
    "Fn = Fn + Fx",
    "Fn = Fn - Fx",
    "Fn = FLOAT Rx",
    "COMP(Fn, Fx)",
    "Rn = Rn AND Rx",
    "Rn = Rn OR Rx",
    "Rn = Rn XOR Rx",
    "Fn = Fn * Fx",
];

/// A type 2c short compute: 12-bit field OP(11-8) Rn(7-4) Rx(3-0).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ShortCompute {
    pub op: u8,
    pub rn: u8,
    pub rx: u8,
}

impl ShortCompute {
    // TRLC-LINKS: REQ-TC-001
    pub fn decode(sc: u32) -> ShortCompute {
        ShortCompute {
            op: bits(sc, 11, 8) as u8,
            rn: bits(sc, 7, 4) as u8,
            rx: bits(sc, 3, 0) as u8,
        }
    }
    // TRLC-LINKS: REQ-TC-002
    pub fn encode(self) -> u32 {
        ((self.op & 15) as u32) << 8 | ((self.rn & 15) as u32) << 4 | (self.rx & 15) as u32
    }
    // TRLC-LINKS: REQ-TC-001
    /// The equivalent full compute operation (same semantics, PGR 11-94).
    pub fn to_compute(self) -> Compute {
        let (n, x) = (self.rn, self.rx);
        let Some((op, order)) = SHORT_ALU.get(self.op as usize).copied().flatten() else {
            let op = if self.op == 7 {
                MulOp::Mul {
                    dst: MulDst::Rn,
                    m: MulMod {
                        xs: true,
                        ys: true,
                        frac: false,
                        rnd: false,
                    },
                }
            } else {
                MulOp::FMul
            };
            return Compute::Mul {
                op,
                rn: n,
                rx: n,
                ry: x,
            };
        };
        let [rn, rx, ry] = match order {
            Operands::Nnx => [n, n, x],
            Operands::Nx => [n, x, 0],
            Operands::Nx2 => [0, n, x],
        };
        Compute::Alu { op, rn, rx, ry }
    }
}

/// How a short compute's Rn and Rx become the full compute's Rn, Rx, Ry.
#[derive(Clone, Copy)]
enum Operands {
    /// `Rn = Rn op Rx`
    Nnx,
    /// `Rn = op Rx`
    Nx,
    /// `COMP(Rn, Rx)`: no result register.
    Nx2,
}

/// The ALU operation of each type 2c short compute (PGR 12-12); `None` for the multiplies
/// (OP 7 and 15).
const SHORT_ALU: [Option<(AluOp, Operands)>; 16] = [
    Some((AluOp::Add, Operands::Nnx)),
    Some((AluOp::Sub, Operands::Nnx)),
    Some((AluOp::Pass, Operands::Nx)),
    Some((AluOp::Comp, Operands::Nx2)),
    Some((AluOp::Not, Operands::Nx)),
    Some((AluOp::Inc, Operands::Nx)),
    Some((AluOp::Dec, Operands::Nx)),
    None,
    Some((AluOp::FAdd, Operands::Nnx)),
    Some((AluOp::FSub, Operands::Nnx)),
    Some((AluOp::Float, Operands::Nx)),
    Some((AluOp::FComp, Operands::Nx2)),
    Some((AluOp::And, Operands::Nnx)),
    Some((AluOp::Or, Operands::Nnx)),
    Some((AluOp::Xor, Operands::Nnx)),
    None,
];

impl fmt::Display for ShortCompute {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&fill(
            SHORT_OPS[self.op as usize & 15],
            [self.rn, self.rx, 0],
        ))
    }
}

/// A type 6 shift-immediate operation: compute bits 21-16 = opcode bits 7-2, 15-8 = DATA,
/// 7-4 = Rn, 3-0 = Rx, plus the 4-bit DATAEX field of the instruction (PGR 12-10, 10-2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ShiftImm {
    Op {
        op: ShiftOp,
        rn: u8,
        rx: u8,
        data12: u16,
    },
    /// Undefined opcode or bit 22 set: raw compute field and DATAEX.
    Invalid { comp: u32, dataex: u8 },
}

impl ShiftImm {
    // TRLC-LINKS: REQ-TC-001
    pub fn decode(comp: u32, dataex: u8) -> ShiftImm {
        let comp = comp & 0x7F_FFFF;
        let op = ShiftOp::from_code((bits(comp, 21, 16) << 2) as u8).filter(|o| o.has_imm_form());
        match op {
            Some(op) if comp >> 22 == 0 => ShiftImm::Op {
                op,
                rn: bits(comp, 7, 4) as u8,
                rx: bits(comp, 3, 0) as u8,
                data12: ((dataex as u16 & 15) << 8) | bits(comp, 15, 8) as u16,
            },
            _ => ShiftImm::Invalid {
                comp,
                dataex: dataex & 15,
            },
        }
    }
    // TRLC-LINKS: REQ-TC-002
    /// (compute field, DATAEX).
    pub fn encode(self) -> (u32, u8) {
        match self {
            ShiftImm::Op { op, rn, rx, data12 } => (
                ((op as u32) >> 2) << 16
                    | (data12 as u32 & 0xFF) << 8
                    | ((rn & 15) as u32) << 4
                    | (rx & 15) as u32,
                ((data12 >> 8) & 15) as u8,
            ),
            ShiftImm::Invalid { comp, dataex } => (comp, dataex),
        }
    }
    // TRLC-LINKS: REQ-TC-010
    /// The canonical 12-bit immediate an assembler writes for operand value `v` (signed 8-bit
    /// shift counts are sign-extended into DATAEX).
    pub fn canonical_data12(kind: ShiftImmKind, v: i32) -> Option<u16> {
        match kind {
            ShiftImmKind::Signed8 => (-128..=127).contains(&v).then_some((v as u16) & 0xFFF),
            ShiftImmKind::Unsigned8 => (0..=255).contains(&v).then_some(v as u16),
            ShiftImmKind::Data7 => (0..=127).contains(&v).then_some(v as u16),
            ShiftImmKind::BitLen12 => (0..=0xFFF).contains(&v).then_some(v as u16),
            ShiftImmKind::BitLen | ShiftImmKind::None => None,
        }
    }
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// The immediate operand as written in assembly.
    pub fn operand_text(op: ShiftOp, data12: u16) -> String {
        match op.imm_kind() {
            ShiftImmKind::Signed8 => format!("{}", data12 as u8 as i8),
            ShiftImmKind::Unsigned8 => format!("{}", data12 & 0xFF),
            ShiftImmKind::BitLen => format!("{}:{}", data12 & 0x3F, (data12 >> 6) & 0x3F),
            ShiftImmKind::BitLen12 => format!("{}", data12 & 0xFFF),
            ShiftImmKind::Data7 => format!("{}", data12 & 0x7F),
            ShiftImmKind::None => String::new(),
        }
    }
}

impl fmt::Display for ShiftImm {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ShiftImm::Op { op, rn, rx, data12 } => {
                let t = fill(op.imm_template(), [rn, rx, 0]);
                f.write_str(&t.replace(" Y", &format!(" {}", ShiftImm::operand_text(op, data12))))
            }
            ShiftImm::Invalid { comp, dataex } => write!(f, ".SHIFTIMM {comp:#08X}, {dataex:#X}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-002
    #[test]
    fn compute_round_trip_exhaustive() {
        for c in 0..(1u32 << 23) {
            let d = Compute::decode(c);
            assert_eq!(d.encode(), Some(c), "{c:#08x} {d:?}");
        }
    }

    // TRLC-LINKS: REQ-TC-002
    #[test]
    fn short_round_trip() {
        for c in 0..4096 {
            assert_eq!(ShortCompute::decode(c).encode(), c);
        }
    }

    // TRLC-LINKS: REQ-TC-002
    #[test]
    fn shiftimm_round_trip() {
        for c in (0..(1u32 << 23)).step_by(7) {
            for dx in [0u8, 5, 15] {
                assert_eq!(ShiftImm::decode(c, dx).encode(), (c, dx));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-040
    #[test]
    fn texts() {
        assert_eq!(Compute::decode(0x002000).to_string(), "R0 = R0 - R0");
        // 0100 1110: y=0 x=0 f=1 dd=11 r=0 (PGR table 12-5)
        assert_eq!(
            Compute::decode(0x1 << 20 | 0x4E << 12 | 0x123).to_string(),
            "MRB = R2 * R3 (UUF)"
        );
        // 0111 1001: y=1 x=1 f=1 dd=00 r=1
        assert_eq!(
            Compute::decode(0x1 << 20 | 0x79 << 12 | 0x123).to_string(),
            "R1 = R2 * R3 (SSFR)"
        );
        assert_eq!(
            Compute::decode(0x77 << 12 | 0x312).to_string(),
            "R3 = R1 + R2, R7 = R1 - R2"
        );
    }
}
