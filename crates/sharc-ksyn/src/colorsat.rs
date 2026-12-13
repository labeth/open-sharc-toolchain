// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! An exact register colouring (docs/design/ksyn.md 5.5, REQ-TC-897): when the greedy orders
//! of [`crate::color`] leave a unit without a register, the units' circular lives are
//! coloured as SAT (each unit one register of its mask, units whose rows meet never share
//! one), solved by sir-smt's in-process solver. Greedy colouring of circular arcs can miss
//! where a colouring exists; this does not, within its time budget.

use sir_smt::sat::{Sat, Solver};

/// Time budget of one colouring.
const BUDGET_MS: u64 = 10_000;

// TRLC-LINKS: REQ-TC-897
/// A register for each of `units` within its `mask`, no two units whose `cells` (a bit per
/// row modulo II) meet sharing one; `None` when there is none or the time is spent.
pub fn assign(units: &[usize], cells: &[Vec<u64>], mask: &[u16]) -> Option<Vec<(usize, u8)>> {
    let var = |k: usize, r: u8| (k * 16 + r as usize + 1) as i32;
    let regs = |u: usize| (0..16u8).filter(move |r| mask[u] >> r & 1 != 0);
    let mut s = Solver::new();
    for (k, &u) in units.iter().enumerate() {
        let one: Vec<i32> = regs(u).map(|r| var(k, r)).collect();
        s.add_clause(&one);
    }
    for (a, b) in meeting(units, cells) {
        let both = mask[units[a]] & mask[units[b]];
        for r in (0..16u8).filter(|r| both >> r & 1 != 0) {
            s.add_clause(&[-var(a, r), -var(b, r)]);
        }
    }
    let Sat::Model(m) = s.solve(&[], BUDGET_MS) else {
        return None;
    };
    let chosen = |k: usize| regs(units[k]).find(|&r| m.get(var(k, r) as usize) == Some(&true));
    (0..units.len())
        .map(|k| Some((units[k], chosen(k)?)))
        .collect()
}

// TRLC-LINKS: REQ-TC-897
/// The pairs (indices into `units`) whose rows meet.
fn meeting(units: &[usize], cells: &[Vec<u64>]) -> Vec<(usize, usize)> {
    let meet = |a: usize, b: usize| {
        cells[units[a]]
            .iter()
            .zip(&cells[units[b]])
            .any(|(x, y)| x & y != 0)
    };
    let n = units.len();
    let pairs = (0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b)));
    pairs.filter(|&(a, b)| meet(a, b)).collect()
}
