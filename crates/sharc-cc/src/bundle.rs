// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Multifunction instructions: which computations and data moves may share one instruction
//! (instruction types 1, 3, 4 and 5, PGR 9-4..9-22; multiplier/ALU multifunction
//! computations, PGR 3-33..3-35 and 11-92), the register-file restrictions of the
//! multifunction computations (PGR figure 3-9), and the final legalisation of the
//! [`MI::Multi`] bundles built by the scheduler and the packer.
//!
//! A bundle's parts are listed in an order that is also a valid sequential reading (no part
//! reads what an earlier part writes), so a bundle that turns out not to be encodable once
//! registers are known is split into its parts in that order.

use crate::mir::{Addr, Class, Comp, MFunc, Op2, Reg, MI};
use sir::arith::MulFmt;
use std::collections::{BTreeMap, BTreeSet};

/// What a data move can be in a multifunction instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MoveKind {
    /// DM or PM access of a data register post-modified by an M register of the same DAG,
    /// or by an immediate 0, 1 or -1 that one of the ABI constant M registers holds
    /// (types 1 and 3).
    Post { pm: bool },
    /// Other DM/PM access of a data register usable by types 3/4: pre-modify by an M
    /// register, or a 6-bit immediate (pre or post).
    Single,
    /// `ureg = ureg` or `Rx <-> Sy` (type 5, PGR 9-22).
    Reg,
    /// DM or PM access of PX or one of its halves, post- or pre-modified by an M register of
    /// the same DAG (type 3, PGR 9-10: any universal register, one move).
    Px,
}

/// The multiplier half of a multiplier/ALU multifunction computation (PGR 11-92).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Mul {
    /// `Fm = F3-0 * F7-4`.
    F,
    /// `MRF = MRF +/- R3-0 * R7-4 (SSF)` or `Rm = R3-0 * R7-4 (SSFR)`.
    Fix,
}

/// The ALU half.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Alu {
    /// `Fa = F11-8 +/- F15-12`, `MIN`/`MAX`; `comm` if the operands may be swapped.
    F { comm: bool },
    /// `Ra = R11-8 +/- R15-12`.
    Fix { comm: bool },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Unit {
    Mul(Mul),
    Alu(Alu),
    Other,
}

// TRLC-LINKS: REQ-TC-221
fn class(mf: &MFunc, r: Reg) -> Option<Class> {
    mf.class_of(r)
}

// TRLC-LINKS: REQ-TC-221
fn dreg(mf: &MFunc, r: Reg) -> bool {
    class(mf, r) == Some(Class::R)
}

// TRLC-LINKS: REQ-TC-221
/// The DAG (false = DAG1, true = DAG2) of an index register.
fn dag2(mf: &MFunc, r: Reg) -> Option<bool> {
    match class(mf, r) {
        Some(Class::I1) => Some(false),
        Some(Class::I2) => Some(true),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-221
/// The DAG (false = DAG1, true = DAG2) of a modify register, physical or virtual.
fn m_reg_of(mf: &MFunc, r: Reg) -> Option<bool> {
    match (r, class(mf, r)) {
        (Reg::M(n), _) => Some(n >= 8),
        (_, Some(Class::M1)) => Some(false),
        (_, Some(Class::M2)) => Some(true),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-221
/// The constant M register that holds `c` for a DAG (docs/abi.md: M5/M13 = 0, M6/M14 = 1,
/// M7/M15 = -1).
pub fn const_m(pm_dag: bool, c: i32) -> Option<Reg> {
    let base = if pm_dag { 13 } else { 5 };
    match c {
        0 => Some(Reg::M(base)),
        1 => Some(Reg::M(base + 1)),
        -1 => Some(Reg::M(base + 2)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-221
/// Classifies a data move. DM accesses go through DAG1 and PM accesses through DAG2
/// (PGR 9-4: `DM(Ia, Mb)`, `PM(Ic, Md)`).
pub fn move_kind(mf: &MFunc, mi: &MI) -> Option<MoveKind> {
    match mi {
        MI::Ld(r, pm, a) | MI::St(r, pm, a) if dreg(mf, *r) => mem_move_kind(mf, *pm, a),
        // `Sd = DM(Ia, Mb)` names a ureg: type 3 only (one move, PGR 9-10).
        MI::LdC(r, pm, Addr::Post(i, m)) | MI::StC(r, pm, Addr::Post(i, m))
            if dreg(mf, *r) && post_regs_ok(mf, *pm, (*i, *m)) =>
        {
            Some(MoveKind::Single)
        }
        MI::Ld(r, pm, a) | MI::St(r, pm, a) if is_px(*r) => px_move_kind(mf, *pm, a),
        MI::Swap(..) | MI::Mov(..) => reg_move_kind(mf, mi),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1522
/// PX or one of its halves: the register a 40-bit float moves through (PGR 2-10).
pub(crate) fn is_px(r: Reg) -> bool {
    use crate::mir::Sys;
    matches!(r, Reg::Sys(Sys::Px | Sys::Px1 | Sys::Px2))
}

// TRLC-LINKS: REQ-TC-1522
/// A DM or PM access of PX or a half of it beside a computation: type 3 only, so the address
/// is modified by an M register of the access's DAG (no 6-bit immediate form, PGR 9-17).
fn px_move_kind(mf: &MFunc, pm: bool, a: &Addr) -> Option<MoveKind> {
    match a {
        Addr::Post(i, m) | Addr::PreM(i, m) if post_regs_ok(mf, pm, (*i, *m)) => Some(MoveKind::Px),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-221
/// `Ix` is of the DAG of the space and `Mx` (physical or virtual) of the same DAG.
fn post_regs_ok(mf: &MFunc, pm: bool, (i, m): (Reg, Reg)) -> bool {
    dag2(mf, i) == Some(pm) && m_reg_of(mf, m) == Some(pm)
}

// TRLC-LINKS: REQ-TC-221
/// The index register of a data-register access, if the address form has one.
fn access_ireg(a: &Addr) -> Option<Reg> {
    match a {
        Addr::Post(i, _) | Addr::PreM(i, _) | Addr::PostImm(i, _) | Addr::Off(i, _) => Some(*i),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-221
/// A DM or PM access of a data register: type 1/3 post-modify, or type 3/4 single.
fn mem_move_kind(mf: &MFunc, pm: bool, a: &Addr) -> Option<MoveKind> {
    let i = access_ireg(a)?;
    if dag2(mf, i) != Some(pm) {
        return None;
    }
    let m_ok = |m: &Reg| m_reg_of(mf, *m) == Some(pm);
    let imm6 = |o: &i32| (-32..=31).contains(o);
    match a {
        Addr::Post(_, m) if m_ok(m) => Some(MoveKind::Post { pm }),
        Addr::PostImm(_, o) if const_m(pm, *o).is_some() => Some(MoveKind::Post { pm }),
        Addr::PreM(_, m) if m_ok(m) => Some(MoveKind::Single),
        Addr::PostImm(_, o) | Addr::Off(_, o) if imm6(o) => Some(MoveKind::Single),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-221
/// Register transfers of type 5 (PGR 9-22): `ureg = ureg` between data, index and modify
/// registers, and the swap `Rx <-> Sy` of two data registers.
fn reg_move_kind(mf: &MFunc, mi: &MI) -> Option<MoveKind> {
    // PX with a data register only (a 40-bit float on its way to or from memory).
    let px = |a: &Reg, b: &Reg| is_px(*a) && dreg(mf, *b);
    let u = |r: &Reg| {
        matches!(class(mf, *r), Some(Class::R | Class::I1 | Class::I2))
            || m_reg_of(mf, *r).is_some()
    };
    match mi {
        MI::Swap(x, y) if dreg(mf, *x) && dreg(mf, *y) => Some(MoveKind::Reg),
        MI::Mov(None, d, s) if px(d, s) || px(s, d) => Some(MoveKind::Reg),
        MI::Mov(None, d, s) if u(d) && u(s) => Some(MoveKind::Reg),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-170
/// A computation that fits the compute field of a multifunction instruction: one ALU,
/// multiplier or shifter operation with register operands (shift-immediate and bit-field
/// forms use other instruction types and are left alone), and its unit for pairing.
fn comp_unit(mi: &MI) -> Option<Unit> {
    let MI::Comp(None, c) = mi else {
        return None;
    };
    if !compute_field(c) {
        return None;
    }
    Some(mul_unit(c).or_else(|| alu_unit(c)).unwrap_or(Unit::Other))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-340
/// Whether a computation has the register form of a multifunction compute field (the
/// shift-immediate, bit-field, bit-test and double forms use other instruction types).
fn compute_field(c: &Comp) -> bool {
    use crate::mir::Op1;
    let other_type = matches!(
        c,
        Comp::Op1(
            Op1::LshiftI(_)
                | Op1::AshiftI(_)
                | Op1::RotI(_)
                | Op1::Fext(..)
                | Op1::Fdep(..)
                | Op1::BsetI(_)
                | Op1::BclrI(_),
            _,
            _,
        ) | Comp::Btst(..)
            | Comp::Dp(..)
    );
    !other_type
}

// TRLC-LINKS: REQ-TC-340
/// The multiplier unit of a computation: a float multiplication or a signed fractional
/// fixed-point one (with or without the MR accumulation).
fn mul_unit(c: &Comp) -> Option<Unit> {
    match c {
        Comp::Op2(Op2::FMul, ..) => Some(Unit::Mul(Mul::F)),
        Comp::Op2(Op2::Mul(f, true), ..) if *f == MulFmt::SSF => Some(Unit::Mul(Mul::Fix)),
        Comp::MrMac(_, _, _, f, _, false) if *f == MulFmt::SSF => Some(Unit::Mul(Mul::Fix)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-340, REQ-TC-242
/// The ALU unit of a computation that can be the ALU half of a multifunction computation.
fn alu_unit(c: &Comp) -> Option<Unit> {
    use crate::mir::Op1;
    match c {
        Comp::Op2(Op2::FAdd, ..) => Some(Unit::Alu(Alu::F { comm: true })),
        // `FLOAT Rx BY Ry` and `FIX Fx BY Ry` are float-side ALU halves too (PGR 11-93).
        Comp::Op2(Op2::FSub | Op2::FMin | Op2::FMax | Op2::FloatBy | Op2::FixBy, ..) => {
            Some(Unit::Alu(Alu::F { comm: false }))
        }
        Comp::Op1(Op1::FAbs, ..) => Some(Unit::Alu(Alu::F { comm: false })),
        Comp::Op2(Op2::Add, ..) => Some(Unit::Alu(Alu::Fix { comm: true })),
        Comp::Op2(Op2::Sub, ..) => Some(Unit::Alu(Alu::Fix { comm: false })),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-221
/// True if the computation can be part of a bundle.
pub fn packable_comp(mi: &MI) -> bool {
    comp_unit(mi).is_some()
}

// TRLC-LINKS: REQ-TC-340
/// The unit of a computation that can be one half of a multiplier/ALU multifunction
/// computation: `Some(false)` the multiplier, `Some(true)` the ALU.
pub fn pair_unit(mi: &MI) -> Option<bool> {
    match comp_unit(mi)? {
        Unit::Mul(_) => Some(false),
        Unit::Alu(_) => Some(true),
        Unit::Other => None,
    }
}

// TRLC-LINKS: REQ-TC-340
pub(crate) fn pairs(m: Mul, a: Alu) -> bool {
    matches!(
        (m, a),
        (Mul::F, Alu::F { .. }) | (Mul::Fix, Alu::Fix { .. })
    )
}

// TRLC-LINKS: REQ-TC-242
/// The operation and operands of an ALU addition or subtraction.
fn add_sub(m: &MI) -> Option<(Op2, Reg, Reg)> {
    match m {
        MI::Comp(None, Comp::Op2(op @ (Op2::FAdd | Op2::FSub | Op2::Add | Op2::Sub), _, x, y)) => {
            Some((*op, *x, *y))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-242
/// `add` and `sub` are an addition and a subtraction of the same operands (the addition's
/// in either order), both float or both fixed.
pub(crate) fn add_then_sub((add, ax, ay): (Op2, Reg, Reg), (sub, sx, sy): (Op2, Reg, Reg)) -> bool {
    let kinds = matches!((add, sub), (Op2::FAdd, Op2::FSub) | (Op2::Add, Op2::Sub));
    kinds && ((ax, ay) == (sx, sy) || (ay, ax) == (sx, sy))
}

// TRLC-LINKS: REQ-TC-242
/// True if two computations form one dual add/subtract, `Ra = Rx + Ry, Rs = Rx - Ry`
/// (PGR 12-13): any registers, one computation field.
pub fn dual_add_sub(a: &MI, b: &MI) -> bool {
    match (add_sub(a), add_sub(b)) {
        (Some(p), Some(q)) => add_then_sub(p, q) || add_then_sub(q, p),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-242
// TRLC-LINKS: REQ-TC-242
/// Whether two of `parts` form a dual add/subtract.
pub fn has_dual(parts: &[MI]) -> bool {
    let comps: Vec<&MI> = parts.iter().filter(|p| packable_comp(p)).collect();
    matches!(comps[..], [a, b] if dual_add_sub(a, b))
}

// TRLC-LINKS: REQ-TC-340, REQ-TC-242
/// True if two computations may form one multifunction computation: a multiplier/ALU pair
/// or a dual add/subtract.
pub fn comps_pair(a: &MI, b: &MI) -> bool {
    if dual_add_sub(a, b) {
        return true;
    }
    match (comp_unit(a), comp_unit(b)) {
        (Some(Unit::Mul(m)), Some(Unit::Alu(x))) | (Some(Unit::Alu(x)), Some(Unit::Mul(m))) => {
            pairs(m, x)
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-221
/// Instruction-type shape check, independent of the register numbers: at most one
/// computation (or a multiplier/ALU pair), plus either one move of any kind or a DM and a
/// PM post-modify access (type 1).
// TRLC-LINKS: REQ-TC-053, REQ-TC-242
pub fn shape_ok(mf: &MFunc, parts: &[&MI]) -> bool {
    match sort_parts(mf, parts) {
        Some((comps, moves)) => comps_ok(&comps) && moves_ok(&moves),
        None => false,
    }
}

// TRLC-LINKS: REQ-TC-053
/// The computations and the move kinds of a bundle's parts; `None` if a part is neither.
fn sort_parts<'m>(mf: &MFunc, parts: &[&'m MI]) -> Option<(Vec<&'m MI>, Vec<MoveKind>)> {
    let mut comps: Vec<&MI> = Vec::new();
    let mut moves: Vec<MoveKind> = Vec::new();
    for p in parts {
        if packable_comp(p) {
            comps.push(p);
        } else {
            moves.push(move_kind(mf, p)?);
        }
    }
    Some((comps, moves))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-242
/// At most one computation, or two that form one multifunction computation.
fn comps_ok(comps: &[&MI]) -> bool {
    match comps {
        [] | [_] => true,
        [a, b] => comps_pair(a, b),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-053
/// At most one move, or a DM and a PM post-modify access (type 1).
pub(crate) fn moves_ok(moves: &[MoveKind]) -> bool {
    match moves {
        [] | [_] => true,
        [MoveKind::Post { pm: a }, MoveKind::Post { pm: b }] => a != b,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-242
/// Whether the operands of a multiplier/ALU pair can get registers at all: the multiplier
/// reads R0-3 and R4-7, the ALU R8-11 and R12-15 (PGR figure 3-9), so no register can be an
/// operand of both halves, nor both operands of one half. (The scheduler would otherwise
/// put, for example, `F3 = F1 * F4` and `F1 = F1 + F12` in one kernel instruction, which
/// the packer has to split again after allocation.)
pub fn groups_possible(a: &MI, b: &MI) -> bool {
    if dual_add_sub(a, b) {
        return true;
    }
    let mut acc = Vec::new();
    match (comp_pair(a, &mut acc), comp_pair(b, &mut acc)) {
        (Some(x), Some(y)) => {
            let (xs, ys) = (x.regs(), y.regs());
            x.apart() && y.apart() && !xs.iter().any(|r| ys.contains(r))
        }
        _ => true,
    }
}

/// An operand pair of a multiplier/ALU bundle: the two registers go to different groups of
/// one unit (multiplier R0-3 / R4-7, ALU R8-11 / R12-15, PGR figure 3-9); `fixed`: the
/// first must be in the low group (a non-commutative ALU operation). A one-operand ALU half
/// (`Fa = ABS Fx`) has no `b`: its operand is fixed to the low group.
struct OperandPair {
    a: Reg,
    b: Option<Reg>,
    alu: bool,
    fixed: bool,
}

impl OperandPair {
    // TRLC-LINKS: REQ-TC-340
    /// The operand registers.
    fn regs(&self) -> Vec<Reg> {
        std::iter::once(self.a).chain(self.b).collect()
    }

    // TRLC-LINKS: REQ-TC-340
    /// The operands can go to different groups (not one value twice).
    fn apart(&self) -> bool {
        self.b != Some(self.a)
    }
}

// TRLC-LINKS: REQ-TC-342
/// The operand pair of a multiplier or ALU half of a bundle (an `MrMac` also asks for MRF).
fn comp_pair(c: &MI, acc: &mut Vec<(Reg, u16)>) -> Option<OperandPair> {
    let (unit, MI::Comp(_, comp)) = (comp_unit(c), c) else {
        return None;
    };
    let (a, b, alu, fixed) = match (unit, comp) {
        (Some(Unit::Mul(_)), Comp::Op2(_, _, x, y)) => (*x, Some(*y), false, false),
        (Some(Unit::Mul(_)), Comp::MrMac(m, x, y, ..)) => {
            acc.push((*m, 0x0001));
            (*x, Some(*y), false, false)
        }
        (Some(Unit::Alu(Alu::F { comm } | Alu::Fix { comm })), Comp::Op2(_, _, x, y)) => {
            (*x, Some(*y), true, !comm)
        }
        (Some(Unit::Alu(_)), Comp::Op1(_, _, x)) => (*x, None, true, true),
        _ => return None,
    };
    Some(OperandPair { a, b, alu, fixed })
}

// TRLC-LINKS: REQ-TC-242
/// The operand pairs of one bundle, if it is a multiplier/ALU pair.
fn bundle_pairs(parts: &[&MI], acc: &mut Vec<(Reg, u16)>, pairs: &mut Vec<OperandPair>) {
    let comps: Vec<&&MI> = parts.iter().filter(|p| packable_comp(p)).collect();
    if comps.len() != 2 || !comps_pair(comps[0], comps[1]) || dual_add_sub(comps[0], comps[1]) {
        return;
    }
    for c in comps {
        pairs.extend(comp_pair(c, acc));
    }
}

// TRLC-LINKS: REQ-TC-342
fn operand_pairs(bundles: &[Vec<&MI>], acc: &mut Vec<(Reg, u16)>) -> Vec<OperandPair> {
    let mut pairs = Vec::new();
    for parts in bundles {
        bundle_pairs(parts, acc, &mut pairs);
    }
    pairs
}

// TRLC-LINKS: REQ-TC-342
/// Two-colours the operand pairs of one unit: each connected component gets the side its
/// fixed pairs demand, or, when free (commutative operations only), the orientation that
/// keeps the two groups balanced, larger components first. `None` for a component that
/// cannot be two-coloured (a value paired with itself, an odd cycle, contradicting fixed
/// pairs); its pairs keep the positional preference.
fn colour(pairs: &[&OperandPair]) -> BTreeMap<Reg, bool> {
    let mut sides = Sides::default();
    let mut free = Vec::new();
    // Orientation: fixed pairs first, then free components by size, balancing the groups.
    for c in components(&adjacency(pairs)) {
        match fixed_side(pairs, &c) {
            None => {}
            Some(Some(flip)) => sides.place(&c, flip),
            Some(None) => free.push(c),
        }
    }
    free.sort_by_key(|c| std::cmp::Reverse(c.len()));
    for c in free {
        sides.balance(&c);
    }
    sides.out
}

// TRLC-LINKS: REQ-TC-342
fn adjacency(pairs: &[&OperandPair]) -> BTreeMap<Reg, Vec<Reg>> {
    let mut adj: BTreeMap<Reg, Vec<Reg>> = BTreeMap::new();
    for p in pairs {
        adj.entry(p.a).or_default().extend(p.b);
        if let Some(b) = p.b {
            adj.entry(b).or_default().push(p.a);
        }
    }
    adj
}

// TRLC-LINKS: REQ-TC-342
/// The two-colourable connected components.
fn components(adj: &BTreeMap<Reg, Vec<Reg>>) -> Vec<BTreeMap<Reg, bool>> {
    let mut comps = Vec::new();
    let mut seen: BTreeSet<Reg> = BTreeSet::new();
    for start in adj.keys() {
        if !seen.contains(start) {
            comps.extend(component(adj, *start, &mut seen));
        }
    }
    comps
}

// TRLC-LINKS: REQ-TC-342
/// The side a component's fixed pairs demand (`Some(None)`: none), or `None` if they
/// contradict each other.
fn fixed_side(pairs: &[&OperandPair], c: &BTreeMap<Reg, bool>) -> Option<Option<bool>> {
    let mut want: Option<bool> = None;
    for p in pairs.iter().filter(|p| p.fixed && c.contains_key(&p.a)) {
        let flip = c[&p.a];
        if want.is_some_and(|w| w != flip) {
            return None;
        }
        want = Some(flip);
    }
    Some(want)
}

// TRLC-LINKS: REQ-TC-342
/// One connected component's relative colours (false = same side as `start`), or `None` if
/// it is not two-colourable.
fn component(
    adj: &BTreeMap<Reg, Vec<Reg>>,
    start: Reg,
    seen: &mut BTreeSet<Reg>,
) -> Option<BTreeMap<Reg, bool>> {
    let mut col: BTreeMap<Reg, bool> = BTreeMap::from([(start, false)]);
    let mut work = vec![start];
    let mut ok = true;
    while let Some(r) = work.pop() {
        seen.insert(r);
        let want = !col[&r];
        for n in &adj[&r] {
            ok &= visit(&mut col, &mut work, (*n, want));
        }
    }
    ok.then_some(col)
}

// TRLC-LINKS: REQ-TC-342
/// Gives `n` colour `want` if it has none yet (and queues it); false if it has the other.
fn visit(col: &mut BTreeMap<Reg, bool>, work: &mut Vec<Reg>, (n, want): (Reg, bool)) -> bool {
    match col.get(&n) {
        Some(c) => *c == want,
        None => {
            col.insert(n, want);
            work.push(n);
            true
        }
    }
}

/// The chosen sides (true = high group) and how many values each group has.
#[derive(Default)]
struct Sides {
    out: BTreeMap<Reg, bool>,
    load: [usize; 2],
}

impl Sides {
    // TRLC-LINKS: REQ-TC-342
    /// Records a component's sides (`flip`: true puts its `false` nodes in the high group).
    fn place(&mut self, c: &BTreeMap<Reg, bool>, flip: bool) {
        for (r, x) in c {
            let high = *x != flip;
            self.out.insert(*r, high);
            self.load[usize::from(high)] += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-342
    /// Places a free component the way that keeps the groups balanced.
    fn balance(&mut self, c: &BTreeMap<Reg, bool>) {
        let ones = c.values().filter(|x| **x).count();
        let zeros = c.len() - ones;
        // Without flipping: zeros go low, ones high.
        let keep = (self.load[0] + zeros).max(self.load[1] + ones);
        let flip = (self.load[0] + ones).max(self.load[1] + zeros);
        self.place(c, flip < keep);
    }
}

// TRLC-LINKS: REQ-TC-342
/// Register-group preferences for the multiplier/ALU bundles of one loop: (register, mask
/// of allowed R registers, or bit 0 for MRF in the Mr class). The two operands of a
/// multiplication (and of a commutative ALU operation) may be in either order, since
/// `realize` swaps them, so the groups are chosen per loop by two-colouring the operand
/// pairs ([`colour`]) rather than by operand position: a value multiplied by several
/// coefficients goes to one group and all of them to the other. Only where the positional
/// groups do not fit ([`positional_fits`]); operands of pairs that cannot be coloured keep
/// the positional preference (first operand low group, second high).
pub fn loop_prefs(bundles: &[Vec<&MI>]) -> Vec<(Reg, u16)> {
    let mut out = Vec::new();
    let pairs = operand_pairs(bundles, &mut out);
    for alu in [false, true] {
        let unit: Vec<&OperandPair> = pairs.iter().filter(|p| p.alu == alu).collect();
        let side = if positional_fits(&unit) {
            BTreeMap::new()
        } else {
            colour(&unit)
        };
        let groups = if alu {
            (0x0F00, 0xF000)
        } else {
            (0x000F, 0x00F0)
        };
        out.extend(unit.iter().flat_map(|p| pair_masks(p, &side, groups)));
    }
    out
}

// TRLC-LINKS: REQ-TC-053
/// Whether `b` may share one instruction with the `a` before it: it reads nothing `a`
/// writes, and they write different registers.
fn independent(a: &MI, b: &MI) -> bool {
    let (da, _) = a.defs_uses();
    let (db, ub) = b.defs_uses();
    !da.iter().any(|r| ub.contains(r) || db.contains(r))
}

thread_local! {
    pub(crate) static PAIR_PREFS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-053
/// Runs `f` with [`straight_prefs`] on or off (off by default: crate::lib can allocate a
/// function both ways when [`straight_pairs`] finds pairs, and keep the faster result).
pub fn with_pair_prefs<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = PAIR_PREFS.with(|c| c.replace(on));
    let r = f();
    PAIR_PREFS.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-053
/// Whether [`with_pair_prefs`] is on.
pub fn pair_prefs_on() -> bool {
    PAIR_PREFS.with(|c| c.get())
}

// TRLC-LINKS: REQ-TC-053
/// The straight-line multiplier/ALU pairs of `mf` (see [`straight_prefs`]).
pub fn straight_pairs(mf: &MFunc) -> Vec<Vec<&MI>> {
    let idx: Vec<usize> = (0..mf.insts.len())
        .filter(|k| !matches!(mf.insts[*k], MI::Loc(..) | MI::Use(_) | MI::Def(_)))
        .collect();
    idx.windows(2)
        .map(|w| (&mf.insts[w[0]], &mf.insts[w[1]]))
        .filter(|(a, b)| comps_pair(a, b) && independent(a, b))
        .map(|(a, b)| vec![a, b])
        .collect()
}

// TRLC-LINKS: REQ-TC-053
/// Register-group preferences for the multiplier/ALU pairs of straight-line code (the
/// pipelined loops set theirs in crate::sched): two adjacent independent computations that
/// [`comps_pair`] accepts are what the packer (crate::peep::pack) merges after
/// allocation when their registers fit the groups of PGR figure 3-9. Groups as
/// [`loop_prefs`] chooses them over all such pairs of the function; an existing preference
/// is narrowed only where the two agree.
pub fn straight_prefs(mf: &mut MFunc) {
    let bundles = straight_pairs(mf);
    if bundles.is_empty() {
        return;
    }
    let prefs = loop_prefs(&bundles);
    for (r, mask) in prefs {
        let Reg::V(v) = r else { continue };
        let p = mf.prefs.entry(v).or_insert(0xFFFF);
        if *p & mask != 0 {
            *p &= mask;
        }
    }
}

// TRLC-LINKS: REQ-TC-342
/// The operand group (the base register number 0, 4, 8 or 12) a register-preference mask
/// confines a value to, if it confines it to one.
pub fn mask_group(mask: u16) -> Option<u8> {
    (0..4u8)
        .map(|g| g * 4)
        .find(|g| mask != 0 && mask & !(0xF << g) == 0)
}

// TRLC-LINKS: REQ-TC-342
/// Whether the operands of the multiplier/ALU pair `parts` get registers in their groups when
/// each value takes a register of its preference mask (`mask`): the multiplier's operands in
/// R0-3 and R4-7 (either order), the ALU's in R8-11 and R12-15 (either order only for a
/// commutative operation; a one-operand ALU half in R8-11).
pub fn masks_fit(parts: &[&MI], mask: &dyn Fn(Reg) -> u16) -> bool {
    let mut acc = Vec::new();
    parts.iter().filter_map(|p| comp_pair(p, &mut acc)).all(|p| {
        let (lo, hi) = if p.alu { (8, 12) } else { (0, 4) };
        let ga = mask_group(mask(p.a));
        match p.b.map(|b| mask_group(mask(b))) {
            None => ga == Some(lo),
            Some(gb) if p.fixed => (ga, gb) == (Some(lo), Some(hi)),
            Some(gb) => matches!((ga, gb), (Some(x), Some(y)) if x != y && [lo, hi].contains(&x) && [lo, hi].contains(&y)),
        }
    })
}

// TRLC-LINKS: REQ-TC-342
/// The positional groups (first operand low, second high) ask for at most the four
/// registers of each group, and no value for both: then they are kept as they are.
fn positional_fits(unit: &[&OperandPair]) -> bool {
    let lo: BTreeSet<Reg> = unit.iter().map(|p| p.a).collect();
    let hi: BTreeSet<Reg> = unit.iter().filter_map(|p| p.b).collect();
    lo.len() <= 4 && hi.len() <= 4 && lo.is_disjoint(&hi)
}

// TRLC-LINKS: REQ-TC-342
/// The masks of one operand pair: the coloured sides, or by position if the pair could
/// not be coloured.
fn pair_masks(
    p: &OperandPair,
    side: &BTreeMap<Reg, bool>,
    (lo, hi): (u16, u16),
) -> Vec<(Reg, u16)> {
    let m = |high: bool| if high { hi } else { lo };
    let Some(b) = p.b else {
        return vec![(p.a, lo)];
    };
    match (side.get(&p.a), side.get(&b)) {
        (Some(x), Some(y)) if x != y => vec![(p.a, m(*x)), (b, m(*y))],
        _ => vec![(p.a, lo), (b, hi)],
    }
}

// TRLC-LINKS: REQ-TC-342
fn rnum(r: Reg) -> Option<u8> {
    match r {
        Reg::R(n) => Some(n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-342
fn in_group(r: Reg, lo: u8) -> bool {
    rnum(r).is_some_and(|n| n >= lo && n < lo + 4)
}

/// The register groups of a multiplier/ALU half: the first operand's from `lo_x`, the
/// second's from `lo_y`, and whether the operands may be swapped.
#[derive(Clone, Copy)]
pub(crate) struct Groups {
    pub(crate) lo_x: u8,
    pub(crate) lo_y: u8,
    pub(crate) comm: bool,
}

impl Groups {
    // TRLC-LINKS: REQ-TC-342
    /// The groups of a unit (`None` for a unit that is no multifunction half).
    pub(crate) fn of(unit: Unit) -> Option<Groups> {
        let (lo_x, lo_y, comm) = match unit {
            Unit::Mul(_) => (0, 4, true),
            Unit::Alu(Alu::F { comm } | Alu::Fix { comm }) => (8, 12, comm),
            Unit::Other => return None,
        };
        Some(Groups { lo_x, lo_y, comm })
    }

    // TRLC-LINKS: REQ-TC-342
    pub(crate) fn fits(self, x: Reg, y: Reg) -> bool {
        in_group(x, self.lo_x) && in_group(y, self.lo_y)
    }
}

// TRLC-LINKS: REQ-TC-342
/// Puts two operands in their groups, swapping them where `g` allows it; `None` if they do
/// not fit.
pub(crate) fn order_operands(x: &mut Reg, y: &mut Reg, g: Groups) -> Option<()> {
    if g.fits(*x, *y) {
        return Some(());
    }
    if g.comm && g.fits(*y, *x) {
        std::mem::swap(x, y);
        return Some(());
    }
    None
}

// TRLC-LINKS: REQ-TC-342
/// Puts the operands of a multifunction half in their groups (MR0 only for an
/// accumulation); `None` if they do not fit.
fn fit_operands(comp: &mut Comp, g: Groups) -> Option<()> {
    match comp {
        Comp::Op2(_, _, x, y) => order_operands(x, y, g),
        Comp::Op1(_, _, x) => in_group(*x, g.lo_x).then_some(()),
        Comp::MrMac(acc, x, y, ..) if *acc == Reg::Mr(false) => {
            order_operands(x, y, Groups { comm: true, ..g })
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-342
/// Makes a multiplier/ALU computation pair encodable after allocation, swapping the operands
/// of commutative operations where that helps; `None` if the registers do not fit
/// (PGR figure 3-9; MRB is not available in multifunction computations, PGR 11-92).
fn fit_pair(c: &MI) -> Option<MI> {
    let unit = comp_unit(c)?;
    let MI::Comp(None, comp) = c else {
        return None;
    };
    let g = Groups::of(unit)?;
    let mut out = comp.clone();
    fit_operands(&mut out, g)?;
    Some(MI::Comp(None, out))
}

// TRLC-LINKS: REQ-TC-242
/// The encodable form of a bundle after register allocation, or `None` if it has to be
/// split. Rewrites post-modify immediates 0/1/-1 to the constant M registers when a type 1
/// pair of moves needs them and swaps commutative multifunction operands.
pub fn realize(mf: &MFunc, parts: &[MI]) -> Option<Vec<MI>> {
    let refs: Vec<&MI> = parts.iter().collect();
    if !allocated(parts) || !shape_ok(mf, &refs) || !single_defs(parts) {
        return None;
    }
    let comps: Vec<&MI> = parts.iter().filter(|p| packable_comp(p)).collect();
    let (ncomp, nmove) = (comps.len(), parts.len() - comps.len());
    if ncomp == 2 && dual_add_sub(comps[0], comps[1]) {
        // (one ALU operation in any registers; its moves are those of a single computation)
        let ordered = dual_order(parts);
        return ordered.iter().map(|p| encode_part(p, 1, nmove)).collect();
    }
    parts.iter().map(|p| encode_part(p, ncomp, nmove)).collect()
}

// TRLC-LINKS: REQ-TC-052
/// No part of a bundle names a virtual register.
fn allocated(parts: &[MI]) -> bool {
    !parts.iter().any(|p| {
        let (d, u) = p.defs_uses();
        d.iter().chain(&u).any(|r| r.is_virtual())
    })
}

// TRLC-LINKS: REQ-TC-052
/// No register is written twice by the parts of a bundle.
fn single_defs(parts: &[MI]) -> bool {
    let mut defs: Vec<Reg> = Vec::new();
    for d in parts.iter().flat_map(|p| p.defs_uses().0) {
        if defs.contains(&d) {
            return false;
        }
        defs.push(d);
    }
    true
}

// TRLC-LINKS: REQ-TC-242, REQ-TC-342
/// The encodable form of one part of a bundle of `ncomp` computations and `nmove` moves.
fn encode_part(p: &MI, ncomp: usize, nmove: usize) -> Option<MI> {
    if ncomp == 2 && packable_comp(p) {
        fit_pair(p)
    } else if nmove == 2 {
        post_by_const_m(p)
    } else {
        Some(p.clone())
    }
}

// TRLC-LINKS: REQ-TC-053
/// A move of a type 1 pair with its post-modify immediate 0/1/-1 replaced by the constant M
/// register that holds it (`None` if there is none).
fn post_by_const_m(p: &MI) -> Option<MI> {
    Some(match p {
        MI::Ld(r, pm, Addr::PostImm(i, o)) => MI::Ld(*r, *pm, Addr::Post(*i, const_m(*pm, *o)?)),
        MI::St(r, pm, Addr::PostImm(i, o)) => MI::St(*r, *pm, Addr::Post(*i, const_m(*pm, *o)?)),
        other => other.clone(),
    })
}

// TRLC-LINKS: REQ-TC-242
/// A dual add/subtract bundle in its encodable form: the addition's operands in the
/// subtraction's order (`Ra = Rx + Ry, Rs = Rx - Ry`; the listing puts the addition first).
fn dual_order(parts: &[MI]) -> Vec<MI> {
    let sub = parts
        .iter()
        .find_map(|p| add_sub(p).filter(|o| matches!(o.0, Op2::FSub | Op2::Sub)));
    let mut out = parts.to_vec();
    for p in &mut out {
        if let (Some((_, x, y)), MI::Comp(None, Comp::Op2(Op2::FAdd | Op2::Add, _, a, b))) =
            (sub, p)
        {
            (*a, *b) = (x, y);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-1622
/// The one memory move of a volatile access, with its number.
fn is_volatile(mi: &MI) -> bool {
    matches!(mi, MI::Multi(p) if matches!(p[..], [MI::Ld(..) | MI::St(..), MI::Vol(_)]))
}

// TRLC-LINKS: REQ-TC-221
/// After allocation: every bundle becomes encodable or is split into its parts (in their
/// listed order, which is a valid sequential reading).
// TRLC-LINKS: REQ-TC-053, REQ-TC-342
pub fn finalize(mf: &mut MFunc) {
    let old = std::mem::take(&mut mf.insts);
    let mut out = Vec::with_capacity(old.len());
    for mi in old {
        match mi {
            MI::Multi(parts) if parts.len() == 1 => out.extend(parts),
            mi if is_volatile(&mi) => out.push(mi),
            MI::Multi(parts) => finalize_bundle(mf, parts, &mut out),
            other => out.push(other),
        }
    }
    mf.insts = out;
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-342
/// Appends a bundle of two or more parts to `out` in its encodable form, or its parts.
fn finalize_bundle(mf: &MFunc, parts: Vec<MI>, out: &mut Vec<MI>) {
    match realize(mf, &parts) {
        Some(v) => out.push(MI::Multi(v)),
        None => {
            trace_split(mf, &parts);
            out.extend(parts)
        }
    }
}

// TRLC-LINKS: REQ-TC-342
/// `SHARC_CC_MFPAIR_TRACE`: lists a bundle [`finalize`] splits.
fn trace_split(mf: &MFunc, parts: &[MI]) {
    if std::env::var_os("SHARC_CC_MFPAIR_TRACE").is_some() {
        let t: Vec<String> = parts.iter().map(|p| p.asm(&mf.name)).collect();
        eprintln!("split {}: {}", mf.name, t.join(" | "));
    }
}

// TRLC-LINKS: REQ-TC-222
/// Checks that every bundle of a finished function is encodable (used by tests and the
/// pipeline as a guard).
// TRLC-LINKS: REQ-TC-052, REQ-TC-053
pub fn check(mf: &MFunc) -> Result<(), String> {
    for mi in &mf.insts {
        let MI::Multi(parts) = mi else {
            continue;
        };
        if !is_volatile(mi) && realize(mf, parts).as_ref() != Some(parts) {
            return Err(format!(
                "{}: bundle not encodable: {}",
                mf.name,
                mi.asm(&mf.name)
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::Op2;

    fn fmul(d: u32, a: u32, b: u32) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FMul, Reg::V(d), Reg::V(a), Reg::V(b)))
    }
    fn falu(op: Op2, (d, a, b): (u32, u32, u32)) -> MI {
        MI::Comp(None, Comp::Op2(op, Reg::V(d), Reg::V(a), Reg::V(b)))
    }
    fn mask_of(p: &[(Reg, u16)], v: u32) -> u16 {
        p.iter()
            .filter(|x| x.0 == Reg::V(v))
            .fold(0xFFFF, |m, x| m & x.1)
    }

    // TRLC-LINKS: REQ-TC-342
    /// A TDF-II biquad's multiplies, each with the coefficient (10..14) first and the input
    /// x (1) or output y (2) second: by position all five coefficients would want R0-R3,
    /// which hold four. Coloured, x and y are apart from their coefficients and neither
    /// group gets more than four of the seven values.
    #[test]
    fn biquad_operand_groups_fit() {
        let b = [
            vec![fmul(20, 10, 1), falu(Op2::FAdd, (30, 40, 41))],
            vec![fmul(21, 11, 1), falu(Op2::FSub, (31, 42, 43))],
            vec![fmul(22, 12, 1), falu(Op2::FAdd, (32, 44, 45))],
            vec![fmul(23, 13, 2), falu(Op2::FSub, (33, 46, 47))],
            vec![fmul(24, 14, 2), falu(Op2::FAdd, (34, 48, 49))],
        ];
        let refs: Vec<Vec<&MI>> = b.iter().map(|v| v.iter().collect()).collect();
        let p = loop_prefs(&refs);
        let lo = |v: u32| mask_of(&p, v) == 0x000F;
        for (x, cs) in [(1, [10, 11, 12].as_slice()), (2, [13, 14].as_slice())] {
            for c in cs {
                assert_ne!(lo(x), lo(*c), "x {} and coefficient {} in one group", x, c);
            }
        }
        let low = [1, 2, 10, 11, 12, 13, 14]
            .iter()
            .filter(|v| lo(**v))
            .count();
        assert!((3..=4).contains(&low), "unbalanced: {} of 7 low", low);
        // Subtractions keep their order: first operand R8-R11, second R12-R15.
        assert_eq!(mask_of(&p, 42), 0x0F00);
        assert_eq!(mask_of(&p, 43), 0xF000);
    }

    // TRLC-LINKS: REQ-TC-1622
    /// Nothing gets into the instruction of a volatile access, and no run that a scheduler
    /// orders has one; the same access without the mark is free.
    #[test]
    fn the_mark_of_a_volatile_access_is_a_wall() {
        let mf = MFunc::default();
        let load = MI::Ld(Reg::R(1), false, Addr::Off(Reg::I(4), 1));
        let add = MI::Comp(None, Comp::Op2(Op2::Add, Reg::R(2), Reg::R(3), Reg::R(5)));
        let marked = [load.clone(), MI::Vol(0)];
        assert!(realize(&mf, &[add.clone(), load.clone()]).is_some());
        assert!(realize(&mf, &marked).is_none());
        assert!(realize(&mf, &[add, load.clone(), MI::Vol(0)]).is_none());
        let marked = MI::Multi(marked.to_vec());
        let ordered = [&load, &marked].map(crate::sched::straight_op);
        assert_eq!(ordered, [true, false]);
        assert!(!crate::peep::slot_ok(&marked, false));
    }

    // TRLC-LINKS: REQ-TC-242
    /// An addition and a subtraction of the same operands pair as a dual add/subtract (the
    /// addition's operands in either order), without register-group preferences; other
    /// ALU pairs do not.
    #[test]
    fn dual_add_sub_pairs() {
        let add = falu(Op2::FAdd, (3, 2, 1));
        let sub = falu(Op2::FSub, (4, 1, 2));
        assert!(dual_add_sub(&add, &sub) && comps_pair(&sub, &add) && groups_possible(&add, &sub));
        let other = [
            (falu(Op2::FSub, (4, 2, 1)), falu(Op2::FSub, (5, 2, 1))),
            (falu(Op2::FAdd, (4, 2, 1)), falu(Op2::Sub, (5, 2, 1))),
            (falu(Op2::FAdd, (4, 2, 7)), falu(Op2::FSub, (5, 2, 1))),
        ];
        assert!(other.iter().all(|(a, b)| !comps_pair(a, b)));
        let b = [vec![add, sub]];
        let refs: Vec<Vec<&MI>> = b.iter().map(|v| v.iter().collect()).collect();
        assert!(loop_prefs(&refs).is_empty());
    }

    // TRLC-LINKS: REQ-TC-242
    /// After allocation the addition takes the subtraction's operand order; the listing
    /// puts the addition first.
    #[test]
    fn dual_add_sub_realized() {
        let r = |n: u8| Reg::R(n);
        let parts = [
            MI::Comp(None, Comp::Op2(Op2::FAdd, r(3), r(2), r(1))),
            MI::Comp(None, Comp::Op2(Op2::FSub, r(4), r(1), r(2))),
        ];
        let out = realize(&MFunc::default(), &parts).unwrap();
        assert_eq!(
            out[0],
            MI::Comp(None, Comp::Op2(Op2::FAdd, r(3), r(1), r(2)))
        );
        assert_eq!(out[1], parts[1]);
        assert!(MI::Multi(out)
            .asm("f")
            .starts_with("F3 = F1 + F2, F4 = F1 - F2"));
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-242
    /// A dual add/subtract beside a DM and a PM move: the moves' steps become the constant M
    /// registers as beside any computation, and a step no M register holds splits the bundle.
    #[test]
    fn dual_add_sub_with_two_moves() {
        let r = |n: u8| Reg::R(n);
        let ld = |d, (pm, i), step| MI::Ld(r(d), pm, Addr::PostImm(Reg::I(i), step));
        let parts = |step| {
            [
                MI::Comp(None, Comp::Op2(Op2::FAdd, r(7), r(10), r(0))),
                MI::Comp(None, Comp::Op2(Op2::FSub, r(9), r(10), r(0))),
                ld(13, (false, 0), step),
                ld(5, (true, 12), 1),
            ]
        };
        let out = realize(&MFunc::default(), &parts(1)).unwrap();
        let by_register = |m: &MI| matches!(m, MI::Ld(_, _, Addr::Post(..)));
        assert!(by_register(&out[2]) && by_register(&out[3]), "{out:?}");
        assert!(realize(&MFunc::default(), &parts(3)).is_none());
    }

    // TRLC-LINKS: REQ-TC-340
    /// `ABS`, `FLOAT .. BY` and `FIX .. BY` are ALU halves: an absolute value pairs with a
    /// multiplication when its operand is in R8-R11 (and only then), `FLOAT BY` keeps its
    /// operand order; the one-operand half asks for the low ALU group.
    #[test]
    fn abs_and_scaled_conversions_pair() {
        let r = |n: u8| Reg::R(n);
        let mul = MI::Comp(None, Comp::Op2(Op2::FMul, r(4), r(0), r(5)));
        let abs = |x: u8| MI::Comp(None, Comp::Op1(crate::mir::Op1::FAbs, r(9), r(x)));
        assert!(comps_pair(&mul, &abs(8)));
        let out = realize(&MFunc::default(), &[mul.clone(), abs(8)]).unwrap();
        assert!(MI::Multi(out)
            .asm("f")
            .starts_with("F4 = F0 * F5, F9 = ABS F8"));
        assert!(realize(&MFunc::default(), &[mul.clone(), abs(12)]).is_none());
        let fl = MI::Comp(None, Comp::Op2(Op2::FloatBy, r(9), r(12), r(8)));
        assert!(comps_pair(&mul, &fl) && realize(&MFunc::default(), &[mul, fl]).is_none());
        let b = [vec![
            fmul(20, 10, 1),
            MI::Comp(
                None,
                Comp::Op1(crate::mir::Op1::FAbs, Reg::V(30), Reg::V(31)),
            ),
        ]];
        let refs: Vec<Vec<&MI>> = b.iter().map(|v| v.iter().collect()).collect();
        assert_eq!(mask_of(&loop_prefs(&refs), 31), 0x0F00);
    }

    // TRLC-LINKS: REQ-TC-342
    /// A value multiplied by itself cannot be coloured: positional preferences.
    #[test]
    fn square_keeps_positional_preference() {
        let b = [vec![fmul(20, 1, 1), falu(Op2::FAdd, (30, 40, 41))]];
        let refs: Vec<Vec<&MI>> = b.iter().map(|v| v.iter().collect()).collect();
        let p = loop_prefs(&refs);
        assert!(p.contains(&(Reg::V(1), 0x000F)) && p.contains(&(Reg::V(1), 0x00F0)));
    }

    // TRLC-LINKS: REQ-TC-053
    /// Straight-line pairs: a subtraction next to an independent multiply (on either side)
    /// is one, with its operands in their groups; a dependent add or a label between is not.
    #[test]
    fn straight_pairs_get_group_preferences() {
        let mut mf = MFunc {
            name: "f".into(),
            insts: vec![
                fmul(20, 10, 1),
                falu(Op2::FSub, (30, 40, 41)),
                fmul(21, 11, 2),
                falu(Op2::FAdd, (31, 21, 42)),
                MI::Label(1),
                fmul(22, 12, 3),
            ],
            ..Default::default()
        };
        assert_eq!(straight_pairs(&mf).len(), 2);
        straight_prefs(&mut mf);
        assert_eq!(mf.prefs.get(&40), Some(&0x0F00));
        assert_eq!(mf.prefs.get(&41), Some(&0xF000));
        assert!(!mf.prefs.contains_key(&42) && !mf.prefs.contains_key(&12));
    }
}
