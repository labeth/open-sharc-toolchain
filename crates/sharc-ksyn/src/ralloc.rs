// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Register allocation of a lowered routine (crate::rgen): liveness over its instructions
//! and their flow, an interference graph (a variable written while another is live, and
//! every register an instruction clobbers kept free of the variables live after it), then
//! greedy colouring over R0-R15 in the order of each register's cost (free, then a pin to set
//! again, then a register of the kernel's to save and restore).

use crate::rgen::{LFlow, LI};

/// A set of variables.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Set(Vec<u64>);

impl Set {
    // TRLC-LINKS: REQ-TC-785
    fn new(n: usize) -> Set {
        Set(vec![0; n.div_ceil(64)])
    }
    // TRLC-LINKS: REQ-TC-785
    fn add(&mut self, v: usize) {
        self.0[v / 64] |= 1 << (v % 64);
    }
    // TRLC-LINKS: REQ-TC-785
    fn del(&mut self, v: usize) {
        self.0[v / 64] &= !(1 << (v % 64));
    }
    // TRLC-LINKS: REQ-TC-785
    fn union(&mut self, o: &Set) {
        self.0.iter_mut().zip(&o.0).for_each(|(a, b)| *a |= b);
    }
    // TRLC-LINKS: REQ-TC-785
    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.0.len() * 64).filter(|v| self.0[v / 64] >> (v % 64) & 1 != 0)
    }
}

// TRLC-LINKS: REQ-TC-785
/// The instructions that may run after instruction `i`.
pub fn succs(code: &[LI], labels: &[usize], i: usize) -> Vec<usize> {
    let next = (i + 1 < code.len()).then_some(i + 1);
    match code[i].flow {
        LFlow::Next | LFlow::Label(_) => next.into_iter().collect(),
        LFlow::CondJump(b) => next.into_iter().chain([labels[b]]).collect(),
        LFlow::Jump(b) => vec![labels[b]],
        LFlow::Return => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-785
/// The position of each block's label.
pub fn label_positions(code: &[LI], blocks: usize) -> Vec<usize> {
    let mut at = vec![0; blocks];
    for (i, l) in code.iter().enumerate() {
        if let LFlow::Label(b) = l.flow {
            at[b] = i;
        }
    }
    at
}

// TRLC-LINKS: REQ-TC-785
/// The variables live after each instruction.
fn live_out(code: &[LI], labels: &[usize], vars: usize) -> Vec<Set> {
    let n = code.len();
    let mut ins = vec![Set::new(vars); n];
    let mut outs = vec![Set::new(vars); n];
    let mut changed = true;
    while changed {
        changed = false;
        for i in (0..n).rev() {
            let out = succs(code, labels, i)
                .into_iter()
                .fold(Set::new(vars), |mut m, s| {
                    m.union(&ins[s]);
                    m
                });
            let inn = live_before(&code[i], &out);
            changed |= inn != ins[i] || out != outs[i];
            (ins[i], outs[i]) = (inn, out);
        }
    }
    outs
}

// TRLC-LINKS: REQ-TC-785
/// The variables live before `l` given those live after it.
fn live_before(l: &LI, out: &Set) -> Set {
    let mut inn = out.clone();
    l.defs.iter().for_each(|d| inn.del(*d));
    l.uses.iter().for_each(|u| inn.add(*u));
    inn
}

/// The interference of the variables.
struct Graph {
    adj: Vec<Set>,
    /// Registers each variable may not take (clobbered while it is live).
    forbid: Vec<u16>,
    /// Variables the code defines or uses.
    seen: Vec<bool>,
}

// TRLC-LINKS: REQ-TC-785
/// The interference graph of `code` from its live sets.
fn graph(code: &[LI], outs: &[Set], vars: usize) -> Graph {
    let mut g = Graph {
        adj: vec![Set::new(vars); vars],
        forbid: vec![0u16; vars],
        seen: vec![false; vars],
    };
    for (i, l) in code.iter().enumerate() {
        for v in outs[i].iter() {
            g.forbid[v] |= l.clobber;
            l.defs.iter().filter(|d| **d != v).for_each(|&d| {
                g.adj[d].add(v);
                g.adj[v].add(d);
            });
        }
        l.defs.iter().chain(&l.uses).for_each(|v| g.seen[*v] = true);
    }
    g
}

// TRLC-LINKS: REQ-TC-785
/// The variables live at the start of each block.
pub fn live_in_blocks(code: &[LI], blocks: usize, vars: usize) -> Vec<Vec<usize>> {
    let labels = label_positions(code, blocks);
    let outs = live_out(code, &labels, vars);
    labels.iter().map(|&i| outs[i].iter().collect()).collect()
}

/// The allocation: a register per variable (`None`: never defined or used).
#[derive(Clone, Debug)]
pub struct Alloc {
    pub reg: Vec<Option<u8>>,
}

// TRLC-LINKS: REQ-TC-785
/// Allocate registers to the `vars` variables of `code`; `cost[r]` orders the registers.
pub fn allocate(
    code: &[LI],
    (blocks, vars): (usize, usize),
    cost: [u8; 16],
) -> Result<Alloc, String> {
    let labels = label_positions(code, blocks);
    let outs = live_out(code, &labels, vars);
    let Graph { adj, forbid, seen } = graph(code, &outs, vars);
    let mut order: Vec<usize> = (0..16).collect();
    order.sort_by_key(|r| (cost[*r], *r));
    let mut reg: Vec<Option<u8>> = vec![None; vars];
    let mut todo: Vec<usize> = (0..vars).filter(|v| seen[*v]).collect();
    todo.sort_by_key(|v| std::cmp::Reverse(adj[*v].iter().count()));
    for v in todo {
        let taken = adj[v]
            .iter()
            .filter_map(|u| reg[u])
            .fold(forbid[v], |m, r| m | 1 << r);
        let r = order
            .iter()
            .copied()
            .find(|r| taken >> r & 1 == 0)
            .ok_or_else(|| format!("out of registers at variable {v}"))?;
        reg[v] = Some(r as u8);
    }
    Ok(Alloc { reg })
}
