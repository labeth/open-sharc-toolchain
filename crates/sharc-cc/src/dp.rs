// ENGMODEL-OWNER-UNIT: FU-TC-CC
// SPDX-License-Identifier: GPL-3.0-or-later
//! SHARC+ 64-bit floating point in the MIR (`-mcpu=adsp-2156x -fdouble64`): the operations
//! [`Comp::Dp`] stands for, their operand registers, their text, their semantics (for
//! crate::mirsim) and the register-pair rule the allocator keeps (crate::regalloc).
//!
//! SHARC+ Core Programming Reference rev 1.5 ("PRM"): Table 3-13 pp. 3-23..3-25, instruction
//! pages 20-22..20-36 and 23-2. A 64-bit operand is a pair `Fx:y` of an even register y (low
//! word) and x = y + 1 (high word, PRM 3-25). The MIR keeps such an operand as two registers
//! (low, high) so the 32-bit code around it (loads, stores, moves, calls) is unchanged; the
//! allocator gives every pair an even/odd register pair ([`Pairs`]), and where it cannot,
//! [`precolor`] moves the operands through free physical pairs and allocation runs again.
//!
//! Semantics are those of sir::dpplus (flushed denormals, all-ones NaN, round to nearest),
//! which the interpreter and constant folding use for this target (REQ-TC-094).

use crate::mir::{Comp, MFunc, Reg, MI};
use crate::regs::Regs;
use sharc_isa::dp::{DpOp, DP_OPS};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

/// A 64-bit operation the compiler selects.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DpKind {
    Add,
    Sub,
    Mul,
    /// `COMP(Fx:y, Fz:w)`: AZ equal, AN less, both clear when unordered (PRM 20-24).
    Comp,
    /// `Fm:n = CVT Fx`: single to double, exact.
    FromF32,
    /// `Fn = CVT Fx:y`: double to single, to nearest.
    ToF32,
    /// `Fm:n = FLOAT Rx`: `int` to double, exact.
    FromI32,
    /// `Rn = TRUNC Fx:y`: double to `int`, toward zero.
    TruncI32,
}

/// The shape of one operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    /// A register pair: two registers (low, high).
    Pair,
    /// One 32-bit register.
    One,
    /// The template has no such operand.
    Absent,
}

impl Shape {
    // TRLC-LINKS: REQ-TC-170
    fn regs(self) -> usize {
        match self {
            Shape::Pair => 2,
            Shape::One => 1,
            Shape::Absent => 0,
        }
    }
}

/// The sharc_isa::dp template of each operation.
const TEMPLATES: [(DpKind, &str); 8] = [
    (DpKind::Add, "Dn = Dx + Dy"),
    (DpKind::Sub, "Dn = Dx - Dy"),
    (DpKind::Mul, "Dn = Dx * Dy"),
    (DpKind::Comp, "COMP(Dx, Dy)"),
    (DpKind::FromF32, "Dn = CVT Fx"),
    (DpKind::ToF32, "Fn = CVT Dx"),
    (DpKind::FromI32, "Dn = FLOAT Rx"),
    (DpKind::TruncI32, "Rn = TRUNC Dx"),
];

impl DpKind {
    // TRLC-LINKS: REQ-TC-170
    /// The sharc_isa::dp template of the operation.
    pub fn template(self) -> &'static str {
        TEMPLATES.iter().find(|t| t.0 == self).map_or("", |t| t.1)
    }

    // TRLC-LINKS: REQ-TC-170
    /// Shapes of the n (result), x and y operands, from the template's placeholders.
    fn shapes(self) -> [Shape; 3] {
        let t = self.template();
        ['n', 'x', 'y'].map(|slot| {
            if t.contains(&format!("D{slot}")) {
                Shape::Pair
            } else if t.contains(&format!("F{slot}")) || t.contains(&format!("R{slot}")) {
                Shape::One
            } else {
                Shape::Absent
            }
        })
    }

    // TRLC-LINKS: REQ-TC-170, REQ-TC-095
    /// Whether the operation runs in the multiplier (its result and flags; MRF/MRB scratch).
    pub fn is_mul(self) -> bool {
        self == DpKind::Mul
    }
}

// TRLC-LINKS: REQ-TC-170
/// The (start, end) of operand `slot` (0 n, 1 x, 2 y) in an operand list of `k`.
fn span(k: DpKind, slot: usize) -> (usize, usize) {
    let s = k.shapes();
    let start: usize = s[..slot].iter().map(|x| x.regs()).sum();
    (start, start + s[slot].regs())
}

// TRLC-LINKS: REQ-TC-170
/// The pair operands of an operand list: (low, high, is the result).
pub fn pairs(k: DpKind, regs: &[Reg]) -> Vec<(Reg, Reg, bool)> {
    (0..3)
        .filter(|&slot| k.shapes()[slot] == Shape::Pair)
        .map(|slot| {
            let (a, _) = span(k, slot);
            (regs[a], regs[a + 1], slot == 0)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-170, REQ-TC-056
/// Registers read and written (crate::mir `defs_uses`): the result's, plus MRF and MRB for
/// a multiply (64-bit multiplies leave the MR register invalid, PRM 3-25).
pub fn defs_uses(k: DpKind, regs: &[Reg], (d, u): (&mut Regs, &mut Regs)) {
    let (_, n) = span(k, 0);
    d.extend(regs[..n].iter().copied());
    u.extend(regs[n..].iter().copied());
    if k.is_mul() {
        d.extend([Reg::Mr(false), Reg::Mr(true)]);
    }
}

// TRLC-LINKS: REQ-TC-170
/// Renames the operands (crate::mir `map_regs`): uses first, then the result.
pub fn map_regs(k: DpKind, regs: &mut [Reg], f: &mut dyn FnMut(Reg, bool) -> Reg) {
    let (_, n) = span(k, 0);
    for r in regs[n..].iter_mut() {
        *r = f(*r, false);
    }
    for r in regs[..n].iter_mut() {
        *r = f(*r, true);
    }
}

// TRLC-LINKS: REQ-TC-170
/// The field of one operand: the register number, the even one of a pair; None unless
/// physical and, for a pair, even/odd.
fn field(shape: Shape, regs: &[Reg]) -> Option<u8> {
    match (shape, regs) {
        (Shape::Absent, _) => Some(0),
        (Shape::One, [Reg::R(n)]) => Some(*n),
        (Shape::Pair, [Reg::R(lo), Reg::R(hi)]) if lo % 2 == 0 && *hi == lo + 1 => Some(*lo),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-170
/// The instruction of an allocated operation (sharc_isa::dp), None while an operand is
/// virtual or a pair is not an even/odd register pair.
pub fn encode(k: DpKind, regs: &[Reg]) -> Option<DpOp> {
    let op = DP_OPS.iter().position(|e| e.2 == k.template())?;
    let f: Vec<u8> = (0..3)
        .map(|slot| {
            let (a, b) = span(k, slot);
            field(k.shapes()[slot], &regs[a..b])
        })
        .collect::<Option<_>>()?;
    Some(DpOp {
        op: u8::try_from(op).ok()?,
        rn: f[0],
        rx: f[1],
        ry: f[2],
    })
}

// TRLC-LINKS: REQ-TC-170
/// The assembly text (PRM syntax, `F1:0 = F5:4 + F9:8`); before allocation the template
/// with each operand's register names.
pub fn text(k: DpKind, regs: &[Reg]) -> String {
    if let Some(op) = encode(k, regs) {
        return op.to_string();
    }
    let mut t = k.template().to_string();
    for (slot, c) in ['n', 'x', 'y'].into_iter().enumerate() {
        let (a, b) = span(k, slot);
        let names: Vec<String> = regs[a..b]
            .iter()
            .map(|r| crate::mir::reg_name(*r))
            .collect();
        for p in ['D', 'F', 'R'] {
            t = t.replace(&format!("{p}{c}"), &format!("{p}[{}]", names.join(":")));
        }
    }
    t
}

// TRLC-LINKS: REQ-TC-170, REQ-TC-094
/// `COMP(Fx:y, Fz:w)` on the bit patterns: sir::dpplus::cmp (denormals as zeros, NaN
/// unordered).
pub fn compare(a: u64, b: u64) -> Option<Ordering> {
    sir::dpplus::cmp(a, b)
}

/// The result of one operation on its input words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Eval {
    /// Result words: a pair's low and high word, or one word.
    pub words: Vec<u32>,
    /// ALU flags (AZ, AN) a compare sets.
    pub flags: Option<(bool, bool)>,
}

// TRLC-LINKS: REQ-TC-170, REQ-TC-094
/// Runs `k` on its input words (the x then y operand; a pair as low, high), with the
/// SHARC+ rules of sir::dpplus.
pub fn eval(k: DpKind, ins: &[u32]) -> Eval {
    let w = |i: usize| ins[i] as u64 | (ins.get(i + 1).copied().unwrap_or(0) as u64) << 32;
    if k == DpKind::Comp {
        let o = compare(w(0), w(2));
        return Eval {
            words: Vec::new(),
            flags: Some((o == Some(Ordering::Equal), o == Some(Ordering::Less))),
        };
    }
    let r = match k {
        DpKind::Add => sir::dpplus::add(w(0), w(2)),
        DpKind::Sub => sir::dpplus::sub(w(0), w(2)),
        DpKind::Mul => sir::dpplus::mul(w(0), w(2)),
        _ => return convert(k, ins),
    };
    Eval {
        words: vec![r as u32, (r >> 32) as u32],
        flags: None,
    }
}

// TRLC-LINKS: REQ-TC-170, REQ-TC-094
/// [`eval`] of a conversion.
fn convert(k: DpKind, ins: &[u32]) -> Eval {
    use sir::dpplus as d;
    let w = || ins[0] as u64 | (ins.get(1).copied().unwrap_or(0) as u64) << 32;
    let words = match k {
        DpKind::FromF32 => split(d::from_f32(ins[0])),
        DpKind::FromI32 => split((ins[0] as i32 as f64).to_bits()),
        DpKind::ToF32 => vec![d::to_f32(w())],
        _ => vec![d::to_i32(w())],
    };
    Eval { words, flags: None }
}

// TRLC-LINKS: REQ-TC-170
/// A 64-bit value as its low and high word.
fn split(v: u64) -> Vec<u32> {
    vec![v as u32, (v >> 32) as u32]
}

/// The register-pair constraints of a function: for each virtual register of a pair
/// operand, its partner and whether it is the low half. A register named in two different
/// pairs (copies coalesced across them) has no entry: [`pairs_ok`] then finds the pair and
/// [`precolor`] handles it.
#[derive(Debug, Default)]
pub struct Pairs {
    partner: BTreeMap<u32, (u32, bool)>,
}

impl Pairs {
    // TRLC-LINKS: REQ-TC-170
    /// The pair constraints of the 64-bit operations of `mf`.
    pub fn of(mf: &MFunc) -> Pairs {
        let mut seen: BTreeMap<u32, BTreeSet<(u32, bool)>> = BTreeMap::new();
        for (lo, hi) in vreg_pairs(mf) {
            seen.entry(lo).or_default().insert((hi, true));
            seen.entry(hi).or_default().insert((lo, false));
        }
        let partner = seen
            .into_iter()
            .filter(|(_, s)| s.len() == 1)
            .filter_map(|(v, s)| s.first().map(|p| (v, *p)))
            .collect();
        Pairs { partner }
    }

    // TRLC-LINKS: REQ-TC-170
    /// Whether `v` belongs to a pair.
    pub fn has(&self, v: u32) -> bool {
        self.partner.contains_key(&v)
    }

    // TRLC-LINKS: REQ-TC-170
    /// A register pair for `v` and its partner, in the order of `cands` (the registers `v`
    /// may take): `ok(w, r)` says whether register `r` is free for `w` (`v` itself, or the
    /// partner over its whole lifetime). Returns (register of v, partner, register of the
    /// partner).
    pub fn pick(
        &self,
        v: u32,
        cands: &[Reg],
        ok: &dyn Fn(u32, Reg) -> bool,
    ) -> Option<(Reg, u32, Reg)> {
        let &(p, low) = self.partner.get(&v)?;
        cands.iter().find_map(|&r| {
            let other = partner_reg(r, low)?;
            (ok(v, r) && ok(p, other)).then_some((r, p, other))
        })
    }
}

// TRLC-LINKS: REQ-TC-170
/// The other half of the pair register `r` is in: the odd one if `r` must be the even (low)
/// half, the even one if it must be the odd (high) half; None if `r` cannot be that half.
fn partner_reg(r: Reg, low: bool) -> Option<Reg> {
    match (r, low) {
        (Reg::R(n), true) if n % 2 == 0 => Some(Reg::R(n + 1)),
        (Reg::R(n), false) if n % 2 == 1 => Some(Reg::R(n - 1)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-170
/// (low, high) of every pair operand whose halves are both virtual.
fn vreg_pairs(mf: &MFunc) -> Vec<(u32, u32)> {
    mf.insts
        .iter()
        .filter_map(|mi| match mi {
            MI::Comp(_, Comp::Dp(k, regs)) => Some(pairs(*k, regs)),
            _ => None,
        })
        .flatten()
        .filter_map(|(lo, hi, _)| match (lo, hi) {
            (Reg::V(a), Reg::V(b)) => Some((a, b)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-170
/// Whether every pair operand of `mf` is an even/odd register pair once each virtual
/// register takes its register in `assign`.
pub fn pairs_ok(mf: &MFunc, assign: &BTreeMap<u32, Reg>) -> bool {
    let phys = |r: Reg| match r {
        Reg::V(n) => assign.get(&n).copied(),
        p => Some(p),
    };
    mf.insts.iter().all(|mi| match mi {
        MI::Comp(_, Comp::Dp(k, regs)) => pairs(*k, regs).into_iter().all(|(lo, hi, _)| {
            matches!((phys(lo), phys(hi)), (Some(Reg::R(a)), Some(Reg::R(b))) if a % 2 == 0 && b == a + 1)
        }),
        _ => true,
    })
}

/// The error [`crate::regalloc::allocate`] gives when an allocation broke a pair;
/// [`crate::regalloc::allocate_dp`] then runs [`precolor`] and allocates again.
pub const PAIR_BROKEN: &str = "64-bit register pair not allocated";

// TRLC-LINKS: REQ-TC-170
/// Whether the function has 64-bit operations.
pub fn any(mf: &MFunc) -> bool {
    mf.insts
        .iter()
        .any(|mi| matches!(mi, MI::Comp(_, Comp::Dp(..))))
}

/// Register pairs to move operands through, by their even register: R1:0 (both halves
/// caller-saved) first.
const PAIR_ORDER: [u8; 8] = [0, 2, 4, 8, 12, 6, 10, 14];

// TRLC-LINKS: REQ-TC-170
/// Rewrites every 64-bit operation whose pair operands are virtual to read its operands from,
/// and write its result to, physical register pairs that hold nothing else there, with
/// copies before and after (the allocator's move hints remove most of them). Always
/// allocatable: the pairs are live only across the operation itself.
pub fn precolor(mf: &mut MFunc) {
    let g = crate::regalloc::cfg(mf);
    let seg = crate::regalloc::segments(mf, &g);
    let busy = |r: Reg, i: usize| {
        seg.get(&r)
            .is_some_and(|s| s.iter().any(|&(a, b)| a <= 2 * i + 1 && b >= 2 * i))
    };
    let mut out = Vec::with_capacity(mf.insts.len());
    for (i, mi) in std::mem::take(&mut mf.insts).into_iter().enumerate() {
        let MI::Comp(c, Comp::Dp(k, regs)) = mi else {
            out.push(mi);
            continue;
        };
        let free: Vec<u8> = PAIR_ORDER
            .into_iter()
            .filter(|&n| !busy(Reg::R(n), i) && !busy(Reg::R(n + 1), i))
            .collect();
        let (before, regs, after) = through_pairs(k, regs, &free);
        out.extend(before);
        out.push(MI::Comp(c, Comp::Dp(k, regs)));
        out.extend(after);
    }
    mf.insts = out;
}

/// Copies into (`before`) and out of (`after`) a 64-bit operation.
type Copies = (Vec<MI>, Vec<Reg>, Vec<MI>);

// TRLC-LINKS: REQ-TC-170
/// The operand list of `k` with each pair operand in a physical pair of `free` (the same
/// pair for equal operands; the result in the first operand's pair), and the copies.
fn through_pairs(k: DpKind, mut regs: Vec<Reg>, free: &[u8]) -> Copies {
    let (mut before, mut after) = (Vec::new(), Vec::new());
    let mut used: Vec<((Reg, Reg), u8)> = Vec::new();
    let mut next = free.iter().copied();
    let mut result_pair = None;
    for slot in [1, 2, 0] {
        if k.shapes()[slot] != Shape::Pair {
            continue;
        }
        let (a, _) = span(k, slot);
        let key = (regs[a], regs[a + 1]);
        let n = match (slot, used.iter().find(|u| u.0 == key), result_pair) {
            (0, _, Some(n)) => n,
            (_, Some(u), _) => u.1,
            _ => next
                .next()
                .expect("a free register pair at a 64-bit operation"),
        };
        result_pair.get_or_insert(n);
        used.push((key, n));
        let (lo, hi) = (Reg::R(n), Reg::R(n + 1));
        let copies = [MI::Mov(None, lo, key.0), MI::Mov(None, hi, key.1)];
        if slot == 0 {
            after.extend([MI::Mov(None, key.0, lo), MI::Mov(None, key.1, hi)]);
        } else if !before.contains(&copies[0]) {
            before.extend(copies);
        }
        regs[a] = lo;
        regs[a + 1] = hi;
    }
    (before, regs, after)
}

#[cfg(test)]
mod tests;
