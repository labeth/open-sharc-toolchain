// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! SHARC+ syntax (`-mcpu=adsp-2156x`, sharc_isa::target) around the 2146x parser.
//!
//! Each top-level part of an instruction that is SHARC+ syntax is rewritten to 2146x syntax the
//! parser ([`crate::parse::parse`]) knows, and the SHARC+ meaning is put back into the parsed
//! instruction afterwards:
//! - move modifiers `(BW)`, `(BWSE)`, `(SW)`, `(SWSE)`, `(EX)`, `(LW, EX)` (PRM 13-3) are taken
//!   off the move,
//! - `Id = B2W(Is)` / `W2B`, of I or B registers (type 7d, PRM 14-50), becomes
//!   `Id = MODIFY(Is, 0)`,
//! - `MODIFY(...) (SW)` / `(NW)` (PRM 17-5) loses its modifier,
//! - a 64-bit compute (sharc_isa::dp) becomes `R0 = R0 + R0`,
//! - `MODE1STK` (code 0x7D, PRM 27-14) is spelled `LIRPTL`, which SHARC+ does not have,
//! - `DO .. UNTIL .. (F)` (F1-active loop, PRM 15-23) loses its `(F)`.
//!
//! `SYNC` (type 26a) is a whole instruction. The 2146x parser is used unchanged.

use crate::lex::{split_commas, Tok};
use crate::parse::{parse as parse_2146x, Ctx, Fixup};
use sharc_isa::dp::DpOp;
use sharc_isa::target::{Ext, MemMod, PlusOp, Scale, SubWord, TInsn};
use sharc_isa::{Compute, Kind, Op};

type R<T> = Result<T, String>;

/// What was taken out of the instruction text.
#[derive(Default)]
struct Taken {
    lw: bool,
    ext: Ext,
    dp: Option<DpOp>,
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-131
/// Parse one instruction for the target of `cx`.
pub fn parse(toks: &[Tok], cx: &Ctx) -> R<(TInsn, Option<Fixup>)> {
    if !cx.cpu.has_dp() {
        let (i, fix) = parse_2146x(toks, cx)?;
        return Ok((TInsn::new(cx.cpu, i), fix));
    }
    let toks = names(toks)?;
    if let [t] = toks.as_slice() {
        if t.is_kw("SYNC") {
            return Ok((sync(cx), None));
        }
    }
    let mut taken = Taken::default();
    let mut parts = Vec::new();
    for p in split_commas(&toks) {
        parts.push(rewrite(p, &mut taken)?);
    }
    let (insn, fix) = parse_2146x(&join(&parts), cx)?;
    let mut t = TInsn::new(cx.cpu, insn);
    if taken.ext.op == PlusOp::F1Loop && !matches!(t.insn.kind, Kind::Do { .. }) {
        return Err("(F) belongs to DO UNTIL".into());
    }
    put_back(&mut t, &taken)?;
    Ok((t, fix))
}

// TRLC-LINKS: REQ-TC-091
fn sync(cx: &Ctx) -> TInsn {
    let (i, _) = parse_2146x(&[Tok::Id("NOP".into())], cx).expect("NOP parses");
    let mut t = TInsn::new(cx.cpu, i);
    t.insn.kind = Kind::Plain;
    t.ext.op = PlusOp::Sync;
    t
}

// TRLC-LINKS: REQ-TC-091
/// MODE1STK has the code the 2146x calls LIRPTL (PRM 27-14); SHARC+ has no LIRPTL (4-73).
fn names(toks: &[Tok]) -> R<Vec<Tok>> {
    toks.iter()
        .map(|t| match t.id() {
            Some(n) if n.eq_ignore_ascii_case("LIRPTL") => {
                Err("SHARC+ has no LIRPTL register (PRM 4-73)".to_string())
            }
            Some(n) if n.eq_ignore_ascii_case("MODE1STK") => Ok(Tok::Id("LIRPTL".into())),
            _ => Ok(t.clone()),
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-091
fn join(parts: &[Vec<Tok>]) -> Vec<Tok> {
    let mut v = Vec::new();
    for (k, p) in parts.iter().enumerate() {
        if k > 0 {
            v.push(Tok::P(","));
        }
        v.extend(p.iter().cloned());
    }
    v
}

// TRLC-LINKS: REQ-TC-091
fn text(t: &[Tok]) -> String {
    t.iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

// TRLC-LINKS: REQ-TC-091
/// One part in 2146x syntax, with its SHARC+ meaning recorded in `taken`.
fn rewrite(p: Vec<Tok>, taken: &mut Taken) -> R<Vec<Tok>> {
    if let Some(p) = f1_loop(&p, taken)? {
        return Ok(p);
    }
    if let Some(p) = conv(&p, taken)? {
        return Ok(p);
    }
    if let Some(p) = dp(&p, taken)? {
        return Ok(p);
    }
    modifiers(p, taken)
}

// TRLC-LINKS: REQ-TC-091
/// A part with a trailing modifier group: MODIFY scaling or move modifiers (a lone `(LW)` is
/// 2146x syntax).
fn modifiers(p: Vec<Tok>, taken: &mut Taken) -> R<Vec<Tok>> {
    let (body, mods) = trailing_group(&p);
    let modify = p.iter().any(|x| x.is_kw("MODIFY"));
    // `(EX)` also follows the 2146x `Rn = EXP Rx (EX)`: modifiers belong to a DM/PM move
    let mem = p.iter().any(|x| x.is_kw("DM") || x.is_kw("PM"));
    match (mods.as_slice(), modify) {
        ([m], true) => scale(body, m, taken),
        ([m], false) if m == "LW" => Ok(p),
        (ms, _) if ms.is_empty() || !mem => Ok(p),
        _ => move_mods(body, &mods, taken),
    }
}

// TRLC-LINKS: REQ-TC-091
/// The trailing `( KW [, KW]* )` group of a part: (the part before it, its upper-case words).
fn trailing_group(p: &[Tok]) -> (Vec<Tok>, Vec<String>) {
    let none = (p.to_vec(), Vec::new());
    let Some(open) = p.iter().rposition(|x| x.is_p("(")) else {
        return none;
    };
    if !p.last().is_some_and(|x| x.is_p(")")) {
        return none;
    }
    let inner = &p[open + 1..p.len() - 1];
    let words: Option<Vec<String>> = inner
        .iter()
        .filter(|x| !x.is_p(","))
        .map(|x| x.id().map(str::to_ascii_uppercase))
        .collect();
    const MODS: [&str; 7] = ["LW", "BW", "BWSE", "SW", "SWSE", "EX", "NW"];
    match words {
        Some(w) if !w.is_empty() && w.iter().all(|x| MODS.contains(&x.as_str())) => {
            (p[..open].to_vec(), w)
        }
        _ => none,
    }
}

// TRLC-LINKS: REQ-TC-091
fn scale(body: Vec<Tok>, m: &str, taken: &mut Taken) -> R<Vec<Tok>> {
    let s = match m {
        "SW" => Scale::Short,
        "NW" => Scale::Normal,
        _ => return Err(format!("MODIFY takes (SW) or (NW), not ({m})")),
    };
    set_op(taken, PlusOp::Scale(s))?;
    Ok(body)
}

// TRLC-LINKS: REQ-TC-091
fn set_op(taken: &mut Taken, op: PlusOp) -> R<()> {
    if taken.ext.op != PlusOp::None {
        return Err("one SHARC+ operation per instruction".into());
    }
    taken.ext.op = op;
    Ok(())
}

// TRLC-LINKS: REQ-TC-091
/// The move modifiers of a part (PRM 14-16, 14-22, 16-4).
fn move_mods(body: Vec<Tok>, mods: &[String], taken: &mut Taken) -> R<Vec<Tok>> {
    if taken.ext.mem != MemMod::default() || taken.lw {
        return Err("only one move may have (BW), (SW) or (EX) modifiers".into());
    }
    for m in mods {
        add_mod(m, taken)?;
    }
    if taken.lw && taken.ext.mem.sub.is_some() {
        return Err("(LW) and a sub-word access exclude each other (PRM 14-22)".into());
    }
    Ok(body)
}

// TRLC-LINKS: REQ-TC-091
fn add_mod(m: &str, taken: &mut Taken) -> R<()> {
    const SUB: [(&str, SubWord, bool); 4] = [
        ("BW", SubWord::Byte, false),
        ("BWSE", SubWord::Byte, true),
        ("SW", SubWord::Short, false),
        ("SWSE", SubWord::Short, true),
    ];
    let mm = &mut taken.ext.mem;
    match (m, SUB.iter().find(|e| e.0 == m)) {
        ("LW", _) => taken.lw = true,
        ("EX", _) => mm.ex = true,
        (_, Some(_)) if mm.sub.is_some() => {
            return Err("one of (BW), (BWSE), (SW), (SWSE) per move".into())
        }
        (_, Some(&(_, w, se))) => {
            mm.sub = Some(w);
            mm.se = se;
        }
        _ => return Err(format!("unknown modifier ({m})")),
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-131
/// `DO .. UNTIL term (F)`: the F1-active mode bit of types 12a/13a (PRM 15-23..15-25).
fn f1_loop(p: &[Tok], taken: &mut Taken) -> R<Option<Vec<Tok>>> {
    let Some(body) = without_f(p) else {
        return Ok(None);
    };
    if !body.iter().any(|x| x.is_kw("UNTIL")) {
        return Ok(None);
    }
    set_op(taken, PlusOp::F1Loop)?;
    Ok(Some(body.to_vec()))
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-131
/// The part before a trailing `(F)`.
fn without_f(p: &[Tok]) -> Option<&[Tok]> {
    match p {
        [body @ .., a, f, b] if f.is_kw("F") => (a.is_p("(") && b.is_p(")")).then_some(body),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-091
/// `Id = B2W(Is)`, `Bd = W2B(Bs)` (with an `IF cond` before it in the first part).
fn conv(p: &[Tok], taken: &mut Taken) -> R<Option<Vec<Tok>>> {
    let n = p.len();
    let Some(tail) = p.get(n.saturating_sub(6)..).filter(|_| n >= 6) else {
        return Ok(None);
    };
    let to_byte = tail[2].is_kw("W2B");
    let fun = to_byte || tail[2].is_kw("B2W");
    let parens = tail[3].is_p("(") && tail[5].is_p(")");
    if !(fun && parens && tail[1].is_p("=")) {
        return Ok(None);
    }
    let (Some((bd, d)), Some((bs, s))) = (dag_reg(&tail[0]), dag_reg(&tail[4])) else {
        return Err(format!("'{}': I = B2W(I) or B = B2W(B)", text(tail)));
    };
    if bd != bs {
        return Err(format!("'{}': I = B2W(I) or B = B2W(B)", text(tail)));
    }
    set_op(
        taken,
        PlusOp::Conv {
            breg: bd,
            to_byte,
            src: s,
            dst: d,
        },
    )?;
    let i = |r: u8| Tok::Id(format!("I{r}"));
    let mut out = p[..n - 6].to_vec();
    out.extend([i(d), Tok::P("="), Tok::Id("MODIFY".into()), Tok::P("(")]);
    out.extend([i(s), Tok::P(","), Tok::Num(0), Tok::P(")")]);
    Ok(Some(out))
}

// TRLC-LINKS: REQ-TC-091
/// An I register (false, n) or a B register (true, n).
fn dag_reg(t: &Tok) -> Option<(bool, u8)> {
    let u = sharc_isa::Ureg::parse(t.id()?)?;
    match u.group() {
        1 => Some((false, u.index())),
        4 => Some((true, u.index())),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-091
/// A 64-bit compute part, after an `IF cond` or `ELSE` (at most four tokens).
fn dp(p: &[Tok], taken: &mut Taken) -> R<Option<Vec<Tok>>> {
    if !p.iter().any(|x| x.is_p(":")) {
        return Ok(None);
    }
    let found = (0..p.len().min(5)).find_map(|k| DpOp::parse(&text(&p[k..])).map(|d| (k, d)));
    let Some((k, d)) = found else {
        return Ok(None);
    };
    if taken.dp.replace(d).is_some() {
        return Err("one compute per instruction".into());
    }
    let mut out = p[..k].to_vec();
    let r0 = || Tok::Id("R0".into());
    out.extend([r0(), Tok::P("="), r0(), Tok::P("+"), r0()]);
    Ok(Some(out))
}

// TRLC-LINKS: REQ-TC-091
/// Put the SHARC+ parts into the parsed instruction.
fn put_back(t: &mut TInsn, taken: &Taken) -> R<()> {
    if let Some(d) = taken.dp {
        t.insn.op = Op::Compute(Compute::Invalid(d.encode()));
    }
    match (taken.ext.op, t.insn.kind) {
        (PlusOp::Conv { .. }, Kind::Modify { .. }) => t.insn.kind = Kind::Plain,
        (PlusOp::Scale(_), Kind::Modify { m: Some(_), .. }) => {
            // the 7a/7b drawings of the PRM do not show the (SW)/(NW) bits
            return Err("MODIFY (SW)/(NW) with an M register is not supported yet (type 7a/7b bits not in the PRM drawings; docs/open-questions.md #sp-modify-7a)".into());
        }
        _ => {}
    }
    t.ext.op = taken.ext.op;
    if taken.ext.mem == MemMod::default() && !taken.lw {
        return Ok(());
    }
    match (&mut t.insn.mv, taken.lw) {
        ([Some(m), None], lw) => m.lw |= lw,
        _ => return Err("move modifiers need exactly one data move".into()),
    }
    t.ext.mem = taken.ext.mem;
    Ok(())
}
