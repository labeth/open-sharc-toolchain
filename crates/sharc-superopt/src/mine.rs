// ENGMODEL-OWNER-UNIT: FU-TC-SUPEROPT
//! Window mining over machine IR.

use sharc_cc::mir::{Comp, MFunc, Reg, MI};
use std::collections::BTreeMap;

// TRLC-LINKS: REQ-TC-106
/// Whether `mi` can be part of a rewritable window: a plain (possibly conditional) ALU,
/// shifter or multiplier-to-register computation on data registers, a data-register move,
/// or an immediate load into a data register.
pub fn simple(mi: &MI) -> bool {
    match mi {
        MI::Comp(c, comp) => simple_comp(c.is_none(), comp),
        MI::Mov(_, d, s) => data_regs(&[d, s]),
        MI::Li(d, sharc_cc::mir::Imm::Num(_)) => data_regs(&[d]),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-106
fn data_regs(rs: &[&Reg]) -> bool {
    rs.iter().all(|x| matches!(x, Reg::R(_)))
}

// TRLC-LINKS: REQ-TC-106
/// A computation on data registers (a compare only unconditionally).
fn simple_comp(unconditional: bool, comp: &Comp) -> bool {
    match comp {
        Comp::Op2(_, d, a, b) => data_regs(&[d, a, b]),
        Comp::Op1(_, d, a) => data_regs(&[d, a]),
        Comp::Comp(a, b) | Comp::CompU(a, b) => unconditional && data_regs(&[a, b]),
        _ => false,
    }
}

/// A window shape: instructions with data registers renamed `R0, R1, ...` in order of
/// appearance, and for each renamed register whether it is read after the window before
/// being written (`L`), overwritten first (`d`), or unknown at the end of the run (`?`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Shape {
    pub text: String,
    pub live: String,
}

// TRLC-LINKS: REQ-TC-106
fn rename(insts: &[MI]) -> (Vec<MI>, Vec<Reg>) {
    let mut map: BTreeMap<Reg, u8> = BTreeMap::new();
    let mut order = Vec::new();
    let mut out = Vec::new();
    for mi in insts {
        let (d, u) = mi.defs_uses();
        for r in u.iter().chain(d.iter()) {
            number(&mut map, &mut order, *r);
        }
        let mut m = mi.clone();
        m.map_regs(&mut |r, _| match map.get(&r) {
            Some(n) => Reg::R(*n),
            None => r,
        });
        out.push(m);
    }
    (out, order)
}

// TRLC-LINKS: REQ-TC-106
/// Gives data register `r` the next number when it has none.
fn number(map: &mut BTreeMap<Reg, u8>, order: &mut Vec<Reg>, r: Reg) {
    if !matches!(r, Reg::R(_)) || map.contains_key(&r) {
        return;
    }
    map.insert(r, map.len() as u8);
    order.push(r);
}

/// Liveness of `r` after position `end` in `insts` (scan within the straight-line run).
fn live_after(insts: &[MI], end: usize, r: Reg) -> char {
    for mi in &insts[end..] {
        let (d, u) = mi.defs_uses();
        if u.contains(&r) {
            return 'L';
        }
        if d.contains(&r) {
            return 'd';
        }
        if !simple(mi) && !matches!(mi, MI::Ld(..) | MI::St(..)) {
            return '?';
        }
    }
    '?'
}

/// A mined window: renamed instructions and what is dead after it (bits as in
/// `sharc_cc::peep_proven`: R0.. of the renamed registers, then the flags).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Window {
    pub insts: Vec<String>,
    pub dead: u32,
}

/// Window counts per shape, and one instance of each shape (renamed MI, dead bits).
pub type Counts = BTreeMap<Shape, u64>;
pub type Examples = BTreeMap<Shape, (Vec<MI>, u32)>;

// TRLC-LINKS: REQ-TC-106
/// Counts windows of `k` consecutive simple instructions in every function, with their
/// dead registers and flags from `peep_proven::liveness`. Also records one instance of
/// each window (as renamed MI) for the search.
pub fn windows(funcs: &[MFunc], k: usize, out: (&mut Counts, &mut Examples)) {
    let (counts, examples) = out;
    for f in funcs {
        let live = sharc_cc::peep_proven::liveness(&f.insts);
        let starts = 0..f.insts.len().saturating_sub(k - 1);
        for i in starts.filter(|&i| f.insts[i..i + k].iter().all(simple)) {
            let (shape, ren, dead) = window(&f.insts[i..i + k], live[i + k - 1]);
            *counts.entry(shape.clone()).or_default() += 1;
            examples.entry(shape).or_insert((ren, dead));
            let _ = live_after;
        }
    }
}

// TRLC-LINKS: REQ-TC-106
/// The shape, renamed instructions and dead bits of window `w` with liveness `after`.
fn window(w: &[MI], after: u32) -> (Shape, Vec<MI>, u32) {
    let (ren, order) = rename(w);
    let text = ren
        .iter()
        .map(|m| m.asm("f").trim().trim_end_matches(';').to_string())
        .collect::<Vec<_>>()
        .join("; ");
    let dead = dead_bits(after, &order);
    let flags: String = [("z", 16), ("n", 17), ("c", 18), ("v", 19), ("s", 20)]
        .iter()
        .map(|(c, b)| {
            if dead & (1 << b) != 0 {
                '-'
            } else {
                c.chars().next().unwrap()
            }
        })
        .collect();
    let regs: String = (0..order.len())
        .map(|j| if dead & (1 << j) != 0 { 'd' } else { 'L' })
        .collect();
    let shape = Shape {
        text,
        live: format!("{} {}", regs, flags),
    };
    (shape, ren, dead)
}

// TRLC-LINKS: REQ-TC-106
/// The flags and renamed registers (bit j for the j-th) dead after the window.
fn dead_bits(after: u32, order: &[Reg]) -> u32 {
    let mut dead = !after & sharc_cc::peep_proven::FLAGS;
    for (j, r) in order.iter().enumerate() {
        if after & sharc_cc::peep_proven::rbit(*r) == 0 {
            dead |= 1 << j;
        }
    }
    dead
}
