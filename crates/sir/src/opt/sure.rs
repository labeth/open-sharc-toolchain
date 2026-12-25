// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! What a loop surely accesses ([`SureWords`]; ISO C11 5.1.2.4, docs/open-questions.md).
//!
//! The memory of a program is not the program's alone: an interrupt handler or the DMA may
//! change a word that a loop could have stored but did not, and address 0 is a register. So a
//! pass writes a word only where the source writes it, and reads one ahead only where the source
//! reads it or the word surely exists.

use super::mem::Root;
use super::promote::{AddrFacts, LoopMem};
use crate::ir::*;
use crate::verify::dominates;
use std::collections::{BTreeMap, BTreeSet};

/// When a loop makes one of a set of accesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum When {
    /// Whenever control reaches the loop.
    Always,
    /// Whenever its first round begins: the test in its header does not leave at once.
    Round,
    /// Not on every way.
    Perhaps,
}

// TRLC-LINKS: REQ-TC-1621
/// Per block of loop `lm`, whether an instruction that `hit` accepts is met on every way through
/// the first round to its end: nothing is met yet when the round enters the header.
fn met_after(f: &Function, lm: &LoopMem, hit: impl Fn(&Inst) -> bool) -> BTreeMap<usize, bool> {
    let preds = f.preds();
    let hits = |b: usize| f.blocks[b].insts.iter().any(&hit);
    let hits: BTreeMap<usize, bool> = lm.body.iter().map(|&b| (b, hits(b))).collect();
    let mut met: BTreeMap<usize, bool> = lm.body.iter().map(|&b| (b, true)).collect();
    loop {
        let old = met.clone();
        for &b in &lm.body {
            let before = b != lm.h && preds[b].iter().all(|p| met[&(p.0 as usize)]);
            met.insert(b, hits[&b] || before);
        }
        if met == old {
            return met;
        }
    }
}

// TRLC-LINKS: REQ-TC-1621
/// When loop `lm` of `f` executes an instruction that `hit` accepts.
fn when(f: &Function, lm: &LoopMem, hit: impl Fn(&Inst) -> bool) -> When {
    let met = met_after(f, lm, hit);
    if met[&lm.h] {
        return When::Always;
    }
    // The ways out of the round: back to the header, or out of the loop.
    let ends = |to: &usize| *to == lm.h || !lm.body.contains(to);
    let ways = |b: usize| {
        let targets = f.blocks[b].term.targets().into_iter();
        targets.map(|t| t.block.0 as usize).filter(ends)
    };
    let mut later = lm.body.iter().filter(|b| **b != lm.h);
    if later.any(|&b| !met[&b] && ways(b).next().is_some()) {
        return When::Perhaps;
    }
    let at_header: Vec<usize> = ways(lm.h).collect();
    if at_header.is_empty() {
        When::Always
    } else if at_header.contains(&lm.h) {
        When::Perhaps
    } else {
        When::Round
    }
}

/// A word: the root of its address and the constant offset.
type Key = (Root, i64);

/// The words that a loop surely accesses, and those that surely exist.
pub(crate) struct SureWords<'a> {
    f: &'a Function,
    facts: &'a AddrFacts,
    lm: &'a LoopMem,
    /// The words that the loop accesses and those accessed on every way to it, and when.
    met: Vec<(Key, When)>,
}

impl SureWords<'_> {
    // TRLC-LINKS: REQ-TC-1621
    pub(crate) fn new<'a>(
        (f, idom): (&'a Function, &[Option<Block>]),
        facts: &'a AddrFacts,
        lm: &'a LoopMem,
    ) -> SureWords<'a> {
        let mut sure = SureWords {
            f,
            facts,
            lm,
            met: Vec::new(),
        };
        let words: BTreeSet<Key> = lm.acc.iter().map(|a| facts.key_of(a.0)).collect();
        let in_loop = words.into_iter().map(|k| {
            let w = sure.when(&k, |i| matches!(i.op, Opcode::Load | Opcode::Store));
            (k, w)
        });
        let entry = Block(lm.e as u32);
        let before = (0..f.blocks.len())
            .filter(|b| dominates(idom, Block(*b as u32), entry))
            .flat_map(|b| &f.blocks[b].insts)
            .filter(|i| matches!(i.op, Opcode::Load | Opcode::Store))
            .map(|i| (facts.key_of(i.args[0]), When::Always));
        sure.met = in_loop.chain(before).collect();
        sure
    }

    // TRLC-LINKS: REQ-TC-1621
    /// When the loop executes an instruction of `kind` on the word `key`.
    fn when(&self, key: &Key, kind: impl Fn(&Inst) -> bool) -> When {
        let hit = |i: &Inst| kind(i) && self.facts.key_of(i.args[0]) == *key;
        when(self.f, self.lm, hit)
    }

    // TRLC-LINKS: REQ-TC-1621
    /// When the word `key` may be loaded ahead of the loop, because it surely exists: it is
    /// in an object of the program, or not outside the words that the program surely accesses
    /// from the same root (C has no pointer from one object to another).
    pub(crate) fn load(&self, key: &Key) -> When {
        if exists(self.f, key) {
            return When::Always;
        }
        let bound = |beyond: &dyn Fn(i64) -> bool| {
            let same = self.met.iter().filter(|(k, _)| k.0 == key.0 && beyond(k.1));
            same.map(|(_, w)| *w).min().unwrap_or(When::Perhaps)
        };
        bound(&|o| o <= key.1).max(bound(&|o| o >= key.1))
    }

    // TRLC-LINKS: REQ-TC-1621
    /// When the word `key` may be stored behind the loop: whenever the loop stores it, or
    /// nobody else can see it.
    pub(crate) fn store(&self, key: &Key) -> When {
        match owned(self.f, key) {
            true => When::Always,
            false => self.when(key, |i| i.op == Opcode::Store),
        }
    }
}

// TRLC-LINKS: REQ-TC-1621
/// The word is in an object of the program: a global, a stack slot, the extent of a `noalias`
/// parameter.
fn exists(f: &Function, (root, off): &Key) -> bool {
    let within = |n: i64| (0..n).contains(off);
    match root {
        Root::Sym(_) => *off >= 0,
        Root::Val(v) => match f.params().iter().position(|p| p == v) {
            Some(k) => within(f.attrs.noalias_of(k as u32).map_or(0, i64::from)),
            None => slot_words(f, *v).is_some_and(within),
        },
    }
}

// TRLC-LINKS: REQ-TC-1621
/// The size of stack slot `v`.
fn slot_words(f: &Function, v: Value) -> Option<i64> {
    let mut insts = f.blocks.iter().flat_map(|b| &b.insts);
    let slot = insts.find(|i| i.result == Some(v) && i.op == Opcode::Stack)?;
    match slot.imm {
        Imm::Int(n) => Some(n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1621
/// Nobody else reaches the word while the function runs: it is in a stack slot whose address
/// stays in the function, or in the extent of a `noalias` parameter, whose words are accessed
/// only through that parameter during the call ([`crate::noalias`]).
fn owned(f: &Function, key: &Key) -> bool {
    match key.0 {
        Root::Val(v) if f.params().contains(&v) => exists(f, key),
        Root::Val(v) => slot_words(f, v).is_some() && crate::noalias::derived(f, v).is_some(),
        Root::Sym(_) => false,
    }
}
