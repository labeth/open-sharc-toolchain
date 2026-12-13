// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! Field values of the SHARC+-only forms: decoding ([`build`]) and its inverse ([`fields`]).
//! The SHARC+-only forms are those PRM Table 1-5..1-7 (pp. 1-10..1-12) add to the 214xx set
//! (SHARC+ Core Programming Reference rev 1.5); bit meanings from the PRM encode tables cited
//! at each form in `crate::insn::FORMS`.

use super::{Ext, MemMod, PlusOp, Scale, SubWord, TInsn};
use crate::insn::{form, Addr, EncodeError, Form, FormId, Insn, Kind, Move, MoveReg, Op, F, NF};
use crate::{Compute, Cond, Ureg};

type Fields = [u32; NF];
type R<T> = Result<T, EncodeError>;

// TRLC-LINKS: REQ-TC-091
fn bad<T>(s: &'static str) -> R<T> {
    Err(EncodeError::Invalid(s))
}

// TRLC-LINKS: REQ-TC-091
fn g(v: &Fields, x: F) -> u32 {
    v[x as usize]
}

// TRLC-LINKS: REQ-TC-091
/// A field of at most 8 bits (register numbers, conditions, the G/I/M/Is selectors).
fn g8(v: &Fields, x: F) -> u8 {
    u8::try_from(g(v, x)).expect("decoded field wider than 8 bits")
}

// TRLC-LINKS: REQ-TC-091
fn has(f: &Form, x: F) -> bool {
    f.fields.iter().any(|e| e.0 == x)
}

// TRLC-LINKS: REQ-TC-091
const fn sext(v: u32, n: u32) -> i32 {
    ((v << (32 - n)) as i32) >> (32 - n)
}

/// The l, x, w and ex bits of a move form.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Bits {
    l: u32,
    x: u32,
    w: u32,
    ex: u32,
}

/// `(LW)` and the SHARC+ modifiers of a move.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Mods {
    lw: bool,
    mm: MemMod,
}

/// How a move form encodes its modifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Family {
    /// 3b, 4b, 4d: sub-word only, `(l, x, w)`: bw 0,0,0; bwse 0,1,0; sw 1,0,0; swse 1,1,0
    /// (PRM 14-19, 14-32, 14-35).
    Sub,
    /// 3d: exclusive only; w = 1 `(EX)`, `(LW, EX)`, w = 0 sub-word with ex (PRM 14-24..14-25).
    Ex3d,
    /// 14d: w = 1 `(EX)`, `(LW, EX)`; w = 0 sub-word with or without ex (PRM 16-4..16-7).
    Ex14d,
}

// TRLC-LINKS: REQ-TC-091
fn family(id: FormId) -> Option<Family> {
    match id {
        FormId::T3bBh | FormId::T4bBh | FormId::T4d => Some(Family::Sub),
        FormId::T3d => Some(Family::Ex3d),
        FormId::T14d => Some(Family::Ex14d),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-091
/// A sub-word access from `(l, x, w)`; sign extension only on loads.
fn sub_mod(b: Bits, write: bool) -> Option<MemMod> {
    let se = b.x != 0;
    if b.w != 0 || (se && write) {
        return None;
    }
    let sub = if b.l != 0 {
        SubWord::Short
    } else {
        SubWord::Byte
    };
    Some(MemMod {
        sub: Some(sub),
        se,
        ex: b.ex != 0,
    })
}

// TRLC-LINKS: REQ-TC-091
/// The modifiers the bits of a form of `fam` encode, if defined.
fn mods_of(fam: Family, b: Bits, write: bool) -> Option<Mods> {
    let word = b.w != 0;
    match fam {
        Family::Sub => sub_mod(b, write).map(|mm| Mods { lw: false, mm }),
        Family::Ex3d if b.ex == 0 => None,
        _ if word => (b.ex != 0 && b.x == 0).then_some(Mods {
            lw: b.l != 0,
            mm: MemMod {
                sub: None,
                se: false,
                ex: true,
            },
        }),
        _ => sub_mod(b, write).map(|mm| Mods { lw: false, mm }),
    }
}

// TRLC-LINKS: REQ-TC-091
/// The bits of a sub-word access.
fn sub_bits(fam: Family, m: Mods, write: bool) -> R<Bits> {
    let short = m.mm.sub == Some(SubWord::Short);
    if m.lw {
        return bad("(LW) and a sub-word access");
    }
    if m.mm.se && write {
        return bad("(BWSE)/(SWSE) are loads only");
    }
    if (fam == Family::Sub) == m.mm.ex && fam != Family::Ex14d {
        return bad("(EX) is type 3d/14d; type 3d is always exclusive");
    }
    Ok(Bits {
        l: short as u32,
        x: m.mm.se as u32,
        w: 0,
        ex: m.mm.ex as u32,
    })
}

// TRLC-LINKS: REQ-TC-091
/// The bits that encode `m` in a form of `fam` (inverse of [`mods_of`]).
fn bits_of(fam: Family, m: Mods, write: bool) -> R<Bits> {
    match (fam, m.mm.sub) {
        (_, Some(_)) => sub_bits(fam, m, write),
        (Family::Sub, None) => bad("this form is a sub-word access"),
        (_, None) if !m.mm.ex => bad("a word access of this form is exclusive"),
        _ => Ok(Bits {
            l: m.lw as u32,
            x: 0,
            w: 1,
            ex: 1,
        }),
    }
}

// TRLC-LINKS: REQ-TC-091
/// DAG register numbers 0-15 of a move's G, I and M fields.
fn dag(v: &Fields, x: F) -> u8 {
    g8(v, x) + 8 * g8(v, F::G)
}

// TRLC-LINKS: REQ-TC-091
/// The move of a SHARC+ move form, without its modifiers.
fn move_of(f: &Form, v: &Fields) -> Move {
    let post = g(v, F::U) != 0;
    let (i, dreg) = (dag(v, F::I), Ureg::r(g8(v, F::Dreg)));
    let (addr, reg) = match f.id {
        FormId::T3bBh | FormId::T3d => {
            let m = dag(v, F::M);
            let a = if post {
                Addr::Post { i, m }
            } else {
                Addr::Pre { i, m }
            };
            (a, Ureg(g8(v, F::Ureg)))
        }
        FormId::T14d => (Addr::Abs(g(v, F::Addr32)), dreg),
        _ => {
            let imm = sext(g(v, F::Data6), 6);
            let a = if post {
                Addr::PostImm { i, imm }
            } else {
                Addr::PreImm { i, imm }
            };
            (a, dreg)
        }
    };
    Move {
        pm: g(v, F::G) != 0,
        write: g(v, F::D) != 0,
        addr,
        reg: MoveReg::Reg(reg),
        lw: false,
    }
}

// TRLC-LINKS: REQ-TC-091
/// The instruction and SHARC+ parts of a SHARC+-only form, if the fields are defined.
pub(super) fn build(f: &Form, v: &Fields, reserved: u64) -> Option<(Insn, Ext)> {
    let cond = if has(f, F::Cond) {
        Cond(g8(v, F::Cond))
    } else {
        Cond::TRUE
    };
    let mut insn = Insn {
        form: f.id,
        cond,
        op: Op::None,
        mv: [None, None],
        kind: Kind::Plain,
        reserved,
    };
    let mut ext = Ext::default();
    match family(f.id) {
        Some(fam) => {
            let b = Bits {
                l: g(v, F::L),
                x: g(v, F::X),
                w: g(v, F::W),
                ex: g(v, F::Ex),
            };
            let mut m = move_of(f, v);
            let mods = mods_of(fam, b, m.write)?;
            m.lw = mods.lw;
            insn.mv[0] = Some(m);
            ext.mem = mods.mm;
        }
        None => ext.op = other_of(f.id, v, &mut insn)?,
    }
    Some((insn, ext))
}

// TRLC-LINKS: REQ-TC-091
/// The SHARC+ operation of a form without a move (7d, 19a, 22a, 26a).
fn other_of(id: FormId, v: &Fields, insn: &mut Insn) -> Option<PlusOp> {
    let gs = 8 * g8(v, F::G);
    let is = g8(v, F::Is);
    let (src, dst) = (is + gs, (is ^ g8(v, F::IdIs)) + gs);
    match id {
        FormId::T7d => {
            insn.op = match Compute::decode(g(v, F::Comp)) {
                Compute::Nop => Op::None,
                c => Op::Compute(c),
            };
            Some(PlusOp::Conv {
                breg: g(v, F::Breg) != 0,
                to_byte: g(v, F::Toby) != 0,
                src,
                dst,
            })
        }
        FormId::T19aBh => {
            insn.kind = Kind::Modify {
                is: src,
                id: dst,
                m: None,
                imm: g(v, F::Data32) as i32,
                bitrev: false,
            };
            let s = [Scale::Short, Scale::Normal][g(v, F::W) as usize];
            Some(PlusOp::Scale(s))
        }
        FormId::T22aEmuPlus => {
            insn.kind = Kind::EmuIdle;
            Some(PlusOp::None)
        }
        FormId::T26a => Some(PlusOp::Sync),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-091
/// The field values of `t`, whose form is SHARC+-only (inverse of [`build`]).
pub(super) fn fields(t: &TInsn) -> R<Fields> {
    let i = &t.insn;
    let f = form(i.form);
    let mut v = [0u32; NF];
    if has(f, F::Cond) {
        v[F::Cond as usize] = i.cond.0 as u32;
    } else if !i.cond.is_true() {
        return bad("form has no condition");
    }
    if i.mv[1].is_some() {
        return bad("only type 1 has a second (PM) move");
    }
    match (family(f.id), i.mv[0]) {
        (Some(fam), Some(_)) => move_fields(t, fam, &mut v)?,
        (None, None) if t.ext.mem == MemMod::default() => other_fields(t, &mut v)?,
        _ => return bad("move does not fit the form"),
    }
    Ok(v)
}

// TRLC-LINKS: REQ-TC-091
/// An I or M register of the bus's DAG, as its 3-bit field.
fn dag_field(r: u8, pm: bool) -> R<u32> {
    if (r >= 8) != pm || r > 15 {
        return bad("I/M register not in the DAG of the bus");
    }
    Ok((r & 7) as u32)
}

// TRLC-LINKS: REQ-TC-091
fn move_fields(t: &TInsn, fam: Family, v: &mut Fields) -> R<()> {
    let (f, mm) = (form(t.insn.form), t.ext.mem);
    let Some(m) = &t.insn.mv[0] else {
        return bad("form needs a data move");
    };
    if !matches!(m.reg, MoveReg::Reg(_)) {
        return bad("immediate not allowed");
    }
    let b = bits_of(fam, Mods { lw: m.lw, mm }, m.write)?;
    for (x, val) in [(F::L, b.l), (F::X, b.x), (F::W, b.w), (F::Ex, b.ex)] {
        if has(f, x) {
            v[x as usize] = val;
        } else if val != 0 {
            return bad("modifier not available in this form");
        }
    }
    v[F::D as usize] = m.write as u32;
    v[F::G as usize] = m.pm as u32;
    match f.id {
        FormId::T3bBh | FormId::T3d => reg_addr_fields(m, v),
        FormId::T14d => abs_fields(m, v),
        _ => imm_addr_fields(m, v),
    }
}

// TRLC-LINKS: REQ-TC-091
/// `Ureg = DM(Ia, Mb)` and `(Mb, Ia)` (3b, 3d).
fn reg_addr_fields(m: &Move, v: &mut Fields) -> R<()> {
    let (i, mr, post) = match m.addr {
        Addr::Post { i, m } => (i, m, 1),
        Addr::Pre { i, m } => (i, m, 0),
        _ => return bad("addressing mode not available in this form"),
    };
    let MoveReg::Reg(u) = m.reg else {
        return bad("immediate not allowed");
    };
    v[F::U as usize] = post;
    v[F::I as usize] = dag_field(i, m.pm)?;
    v[F::M as usize] = dag_field(mr, m.pm)?;
    v[F::Ureg as usize] = u.0 as u32;
    Ok(())
}

// TRLC-LINKS: REQ-TC-091
/// The data register of a type 4/14 move.
fn dreg_field(m: &Move) -> R<u32> {
    match m.reg {
        MoveReg::Reg(u) if u.is_dreg() => Ok(u.index() as u32),
        _ => bad("this form moves data registers only"),
    }
}

// TRLC-LINKS: REQ-TC-091
/// `Dreg = DM(Ia, <data6>)` and `(<data6>, Ia)` (4b, 4d).
fn imm_addr_fields(m: &Move, v: &mut Fields) -> R<()> {
    let (i, imm, post) = match m.addr {
        Addr::PostImm { i, imm } => (i, imm, 1),
        Addr::PreImm { i, imm } => (i, imm, 0),
        _ => return bad("addressing mode not available in this form"),
    };
    if !(-32..32).contains(&imm) {
        return Err(EncodeError::FieldRange(F::Data6));
    }
    v[F::U as usize] = post;
    v[F::I as usize] = dag_field(i, m.pm)?;
    v[F::Data6 as usize] = imm.cast_unsigned() & 0x3F;
    v[F::Dreg as usize] = dreg_field(m)?;
    Ok(())
}

// TRLC-LINKS: REQ-TC-091
/// `Dreg = DM(<addr32>)` (14d, DM only).
fn abs_fields(m: &Move, v: &mut Fields) -> R<()> {
    let Addr::Abs(a) = m.addr else {
        return bad("type 14 is direct addressing");
    };
    if m.pm {
        return bad("type 14d is a DM access");
    }
    v[F::Addr32 as usize] = a;
    v[F::Dreg as usize] = dreg_field(m)?;
    v[F::G as usize] = 0;
    Ok(())
}

// TRLC-LINKS: REQ-TC-091
/// Fields of the forms without a move (inverse of [`other_of`]).
fn other_fields(t: &TInsn, v: &mut Fields) -> R<()> {
    let i = &t.insn;
    match (i.form, i.kind, t.ext.op) {
        (FormId::T7d, Kind::Plain, PlusOp::Conv { .. }) => conv_fields(t, v),
        (FormId::T19aBh, Kind::Modify { .. }, PlusOp::Scale(_)) => scale_fields(t, v),
        (FormId::T22aEmuPlus, Kind::EmuIdle, PlusOp::None)
        | (FormId::T26a, Kind::Plain, PlusOp::Sync)
            if i.op == Op::None =>
        {
            Ok(())
        }
        _ => bad("instruction kind does not fit the form"),
    }
}

// TRLC-LINKS: REQ-TC-091
/// G, Is and IdIs of a source and destination register in one DAG.
fn dag_pair(src: u8, dst: u8, v: &mut Fields) -> R<()> {
    if src > 15 || dst > 15 || dst >> 3 != src >> 3 {
        return bad("the registers must be in one DAG");
    }
    v[F::G as usize] = (src >> 3) as u32;
    v[F::Is as usize] = (src & 7) as u32;
    v[F::IdIs as usize] = ((src ^ dst) & 7) as u32;
    Ok(())
}

// TRLC-LINKS: REQ-TC-091
fn conv_fields(t: &TInsn, v: &mut Fields) -> R<()> {
    let PlusOp::Conv {
        breg,
        to_byte,
        src,
        dst,
    } = t.ext.op
    else {
        return bad("not a conversion");
    };
    dag_pair(src, dst, v)?;
    v[F::Breg as usize] = breg as u32;
    v[F::Toby as usize] = to_byte as u32;
    v[F::Comp as usize] = match t.insn.op {
        Op::None => 0,
        Op::Compute(c) if c != Compute::Nop => c
            .encode()
            .ok_or(EncodeError::Invalid("compute registers out of range"))?,
        _ => return bad("compute kind does not fit the form"),
    };
    Ok(())
}

// TRLC-LINKS: REQ-TC-091
fn scale_fields(t: &TInsn, v: &mut Fields) -> R<()> {
    let (
        Kind::Modify {
            is,
            id,
            m,
            imm,
            bitrev,
        },
        PlusOp::Scale(s),
    ) = (t.insn.kind, t.ext.op)
    else {
        return bad("not a scaled MODIFY");
    };
    if m.is_some() || bitrev || t.insn.op != Op::None {
        return bad("MODIFY (SW)/(NW) takes an immediate");
    }
    dag_pair(is, id, v)?;
    v[F::Data32 as usize] = imm.cast_unsigned();
    v[F::W as usize] = (s == Scale::Normal) as u32;
    Ok(())
}
