// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! One header parameter per carried value (docs/faust.md): loop promotion gives each word of Faust's
//! two-slot recursion (`x[0]`, `x[1]`) its own header parameter, and both receive the same
//! value at the latch (`x[1] = x[0]` at the end of a sample). The parameter of `x[0]` is read
//! only after the loop, where its word is written back:
//!
//! ```text
//!   before                                  after
//!   pre:  a0 = load X; b0 = load Y          pre:  b0 = load Y; ran = <header test>(entry)
//!   h(a, b): cbr c, body, out               h(b): cbr c, body, fix?
//!   body: ... reads b, computes v ...       body: ... reads b, computes v ...
//!         br h(v, v)                              br h(v)
//!   out:  store X, a; store Y, b            fix?: cbr ran, f, out;  f: store X, b; br out
//!                                           out:  store Y, b
//! ```
//!
//! Where the loop is left only from its header, after at least one iteration both parameters
//! hold the value the last latch passed, so `a = b` there. A loop that never ran stores back
//! the value `a0` it loaded from `X`, which leaves memory as it was: the store is skipped. The
//! register allocator then has one long-lived value less per recursion (trk C: 84), and the
//! load before the loop, the copy after it and its spill traffic disappear.
//!
//! Conditions, per removed parameter `a` with partner `b` (all checked here):
//! - the loop is innermost with a dedicated preheader, is left only from its header, and the
//!   header computes only pure values ([`crate::latch::ran_parts`]);
//! - `a` and `b` receive the same value on every latch edge and have the same type; `a` is
//!   not read in the loop;
//! - every read of `a` is a store `store X, a` in the exit block, whose only predecessor is
//!   the header; the instructions before it there are no calls and access no word the store
//!   may touch ([`crate::opt::AddrFacts::disjoint`]), so moving the store before them keeps
//!   the memory order;
//! - `a`'s entry value is `load X'` in the preheader with the same address key as `X`, and no
//!   later instruction of the preheader may write that word or call (the zero-trip path then
//!   writes back what memory holds);
//! - `X` is defined before the loop (it dominates the preheader).
//!
//! `SIR_NO_DUPCARRY=1` turns the pass off; `SIR_DUPCARRY_TRACE=1` reports each loop.

use crate::ir::*;
use crate::latch::{ran_in_preheader, ran_parts, RanParts};
use crate::loopcopy::{innermost_loops, Loop};
use crate::opt::{dce, remove_dead_params, AddrFacts, Assumed};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// A parameter to remove: its index, its partner's index and the store that writes it back.
#[derive(Clone, Copy, Debug)]
struct Dup {
    param: usize,
    partner: usize,
    /// Index of `store X, a` in the exit block.
    store: usize,
}

/// What the checks of one loop need.
struct Ctx<'a> {
    f: &'a Function,
    l: &'a Loop,
    facts: AddrFacts,
    idom: Vec<Option<Block>>,
    /// Block defining each value (instruction result or block parameter).
    def_block: BTreeMap<Value, usize>,
}

// TRLC-LINKS: REQ-TC-512
/// Whether the pass is switched off (`SIR_NO_DUPCARRY=1`).
fn off() -> bool {
    std::env::var_os("SIR_NO_DUPCARRY").is_some_and(|v| v == "1")
}

// TRLC-LINKS: REQ-TC-512
fn trace() -> bool {
    std::env::var_os("SIR_DUPCARRY_TRACE").is_some()
}

// TRLC-LINKS: REQ-TC-512
// ENGMODEL-LINKS: IF-TC-SIR-PASS, FLOW-TC-COMPILE-PASSES
/// Removes the duplicate carried parameters of every innermost loop (module documentation);
/// true if anything changed.
pub fn merge_dup_carried(f: &mut Function) -> bool {
    if off() {
        return false;
    }
    let mut any = false;
    // One loop per round: the rewrite adds blocks, so the loops are found again.
    while let Some((l, dups)) = next_loop(f) {
        if trace() {
            eprintln!(
                "dupcarry: {} header bb{} {} parameter(s)",
                f.name,
                l.header,
                dups.len()
            );
        }
        apply(f, &l, &dups);
        any = true;
    }
    if any {
        remove_dead_params(f);
        dce(f);
    }
    any
}

// TRLC-LINKS: REQ-TC-512
/// The first innermost loop with parameters to remove.
fn next_loop(f: &Function) -> Option<(Loop, Vec<Dup>)> {
    innermost_loops(f).into_iter().find_map(|l| {
        let dups = plan(f, &l);
        (!dups.is_empty()).then_some((l, dups))
    })
}

// TRLC-LINKS: REQ-TC-512
/// The parameters of loop `l` that qualify.
fn plan(f: &Function, l: &Loop) -> Vec<Dup> {
    if l.exit.0 != l.header || ran_parts(f, l).is_none() {
        return Vec::new();
    }
    let Some(latches) = latch_args(f, l) else {
        return Vec::new();
    };
    let cx = Ctx {
        f,
        l,
        facts: AddrFacts::new(f),
        idom: idoms(f),
        def_block: def_blocks(f),
    };
    let used = used_in_loop(f, l);
    let mut out: Vec<Dup> = Vec::new();
    for (i, a) in f.blocks[l.header].params.iter().enumerate() {
        if used.contains(a) {
            continue;
        }
        if let Some(d) = cx.dup(&latches, i, &out) {
            out.push(d);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-512
fn is_dup(out: &[Dup], j: usize) -> bool {
    out.iter().any(|d| d.param == j)
}

// TRLC-LINKS: REQ-TC-512
fn is_partner(out: &[Dup], j: usize) -> bool {
    out.iter().any(|d| d.partner == j)
}

// TRLC-LINKS: REQ-TC-512
/// Whether parameters `i` and `j` receive the same value on every latch edge.
fn same_latch(latches: &[Vec<Value>], i: usize, j: usize) -> bool {
    latches.iter().all(|a| a[i] == a[j])
}

// TRLC-LINKS: REQ-TC-512
/// The arguments of every edge from the loop body to the header (none: an edge the
/// analysis does not see, such as a jump table).
fn latch_args(f: &Function, l: &Loop) -> Option<Vec<Vec<Value>>> {
    let out: Vec<Vec<Value>> = l
        .body
        .iter()
        .flat_map(|b| f.blocks[*b].term.targets())
        .filter(|t| t.block.0 as usize == l.header)
        .map(|t| t.args.clone())
        .collect();
    let n = f.blocks[l.header].params.len();
    (!out.is_empty() && out.iter().all(|a| a.len() == n)).then_some(out)
}

// TRLC-LINKS: REQ-TC-512
/// Values read anywhere in the loop body (instructions and branch arguments).
fn used_in_loop(f: &Function, l: &Loop) -> BTreeSet<Value> {
    let mut used = BTreeSet::new();
    for b in &l.body {
        let blk = &f.blocks[*b];
        for i in &blk.insts {
            used.extend(i.args.iter().copied());
        }
        used.extend(blk.term.uses());
    }
    used
}

// TRLC-LINKS: REQ-TC-512
/// Block of every value's definition.
fn def_blocks(f: &Function) -> BTreeMap<Value, usize> {
    let mut out = BTreeMap::new();
    for (b, blk) in f.blocks.iter().enumerate() {
        out.extend(blk.params.iter().map(|p| (*p, b)));
        out.extend(blk.insts.iter().filter_map(|i| i.result).map(|r| (r, b)));
    }
    out
}

impl Ctx<'_> {
    // TRLC-LINKS: REQ-TC-512
    /// Parameter `i` as a duplicate of another one (not removed itself, same type, the same
    /// latch values), if its write-back qualifies.
    fn dup(&self, latches: &[Vec<Value>], i: usize, planned: &[Dup]) -> Option<Dup> {
        let params = &self.f.blocks[self.l.header].params;
        let ty = self.f.ty(params[i]);
        let twin = |j: &usize| *j != i && same_latch(latches, i, *j) && self.f.ty(params[*j]) == ty;
        // A partner keeps its parameter (its value is stored on the exit edge), and a removed
        // parameter is no partner.
        if is_partner(planned, i) {
            return None;
        }
        let partner = (0..params.len()).find(|j| twin(j) && !is_dup(planned, *j))?;
        let store = self.write_back(i, planned)?;
        Some(Dup {
            param: i,
            partner,
            store,
        })
    }

    // TRLC-LINKS: REQ-TC-512
    /// The index of the store that writes parameter `i` back, if it is its only read and
    /// every condition of the module documentation holds.
    fn write_back(&self, i: usize, planned: &[Dup]) -> Option<usize> {
        let a = self.f.blocks[self.l.header].params[i];
        let out = self.l.exit.1;
        let k = self.only_store_of(a, out)?;
        let addr = self.f.blocks[out].insts[k].args[0];
        let acc = (addr, self.f.ty(a));
        let fresh = !planned.iter().any(|d| d.store == k);
        let placed = self.single_exit_pred() && self.defined_before_loop(addr);
        let ordered = self.movable(out, k, acc) && self.entry_reloads(i, acc);
        (fresh && placed && ordered).then_some(k)
    }

    // TRLC-LINKS: REQ-TC-512
    /// The index of the one instruction of block `out` that reads `a`, if `a` is read nowhere
    /// else and that instruction is `store X, a` (as the value, not the address).
    fn only_store_of(&self, a: Value, out: usize) -> Option<usize> {
        let blocks = self.f.blocks.iter().enumerate();
        let readers: Vec<(usize, usize)> = blocks
            .flat_map(|(b, blk)| {
                let insts = blk.insts.iter().enumerate();
                insts
                    .filter(|(_, x)| x.args.contains(&a))
                    .map(move |(k, _)| (b, k))
            })
            .collect();
        let in_term = self.f.blocks.iter().any(|blk| blk.term.uses().contains(&a));
        let [(b, k)] = readers[..] else { return None };
        let ins = &self.f.blocks[b].insts[k];
        (!in_term && b == out && stores_value(ins, a)).then_some(k)
    }

    // TRLC-LINKS: REQ-TC-512
    /// Whether the exit block is entered only from the header.
    fn single_exit_pred(&self) -> bool {
        let preds = self.f.preds();
        preds[self.l.exit.1] == [Block(self.l.header as u32)]
    }

    // TRLC-LINKS: REQ-TC-512
    /// Whether value `v` is defined in a block that dominates the preheader.
    fn defined_before_loop(&self, v: Value) -> bool {
        self.def_block.get(&v).is_some_and(|&b| {
            dominates(&self.idom, Block(b as u32), Block(self.l.pre as u32))
                && !self.l.body.contains(&b)
        })
    }

    // TRLC-LINKS: REQ-TC-512
    /// Whether the store at index `k` of block `b` (to `addr`, of type `ty`) may move to the
    /// start of the block: nothing before it calls or touches a word it may write.
    fn movable(&self, b: usize, k: usize, acc: (Value, Type)) -> bool {
        self.f.blocks[b].insts[..k]
            .iter()
            .all(|x| self.apart_from(x, acc))
    }

    // TRLC-LINKS: REQ-TC-512
    /// Whether instruction `x` neither calls nor accesses a word the access `acc` touches.
    fn apart_from(&self, x: &Inst, acc: (Value, Type)) -> bool {
        match x.op {
            _ if x.flags.vol => false,
            Opcode::Load => x.ty.is_some_and(|t| self.disjoint(acc, (x.args[0], t))),
            Opcode::Store => self.disjoint(acc, (x.args[0], self.f.ty(x.args[1]))),
            Opcode::Call => false,
            o => !o.has_side_effects(),
        }
    }

    // TRLC-LINKS: REQ-TC-512
    fn disjoint(&self, a: (Value, Type), b: (Value, Type)) -> bool {
        self.facts.disjoint((&Assumed::new(), self.l.header), a, b)
    }

    // TRLC-LINKS: REQ-TC-512
    /// Whether parameter `i` enters the loop as `load X'` of the preheader, `X'` the same word
    /// as `addr`, with nothing after the load there that may write the word or call.
    fn entry_reloads(&self, i: usize, (addr, ty): (Value, Type)) -> bool {
        let pre = &self.f.blocks[self.l.pre];
        let Term::Br(t) = &pre.term else {
            return false;
        };
        let e = t.args[i];
        let Some(k) = pre.insts.iter().position(|x| x.result == Some(e)) else {
            return false;
        };
        let ld = &pre.insts[k];
        let same_word =
            plain_load(ld, ty) && self.facts.key_of(ld.args[0]) == self.facts.key_of(addr);
        let later = &pre.insts[k + 1..];
        same_word && later.iter().all(|x| self.unwritten_by(x, (addr, ty)))
    }

    // TRLC-LINKS: REQ-TC-512
    /// Whether instruction `x` cannot change the word of `acc` (a load, or apart from it).
    fn unwritten_by(&self, x: &Inst, acc: (Value, Type)) -> bool {
        x.op == Opcode::Load || self.apart_from(x, acc)
    }
}

// TRLC-LINKS: REQ-TC-512
/// Whether `ins` is a plain `store X, a` (not volatile, `a` the value and not the address).
fn stores_value(ins: &Inst, a: Value) -> bool {
    let plain = ins.op == Opcode::Store && !ins.flags.vol;
    plain && ins.args[..] == [ins.args[0], a] && ins.args[0] != a
}

// TRLC-LINKS: REQ-TC-512
/// Whether `ld` is a plain load of type `ty`.
fn plain_load(ld: &Inst, ty: Type) -> bool {
    let plain = ld.op == Opcode::Load && !ld.flags.vol;
    plain && ld.ty == Some(ty)
}

// TRLC-LINKS: REQ-TC-512
/// Rewrites loop `l`: the write-backs of `dups` move to a block on the exit edge that runs
/// only if the loop ran, and store the partners; the parameters lose their last reads.
fn apply(f: &mut Function, l: &Loop, dups: &[Dup]) {
    let out = l.exit.1;
    let header_params = f.blocks[l.header].params.clone();
    let mut order: Vec<Dup> = dups.to_vec();
    order.sort_by_key(|d| d.store);
    let stores: Vec<Inst> = order
        .iter()
        .map(|d| {
            let mut s = f.blocks[out].insts[d.store].clone();
            s.args[1] = header_params[d.partner];
            s
        })
        .collect();
    let gone: BTreeSet<usize> = order.iter().map(|d| d.store).collect();
    let kept: Vec<Inst> = std::mem::take(&mut f.blocks[out].insts)
        .into_iter()
        .enumerate()
        .filter(|(k, _)| !gone.contains(k))
        .map(|(_, x)| x)
        .collect();
    f.blocks[out].insts = kept;
    add_ran_block(f, l, stores);
}

// TRLC-LINKS: REQ-TC-512
/// Puts blocks on the exit edge of loop `l`: a test of `ran` (the header's test on the entry
/// values, computed in the preheader) and a block with `insts` that runs if it holds.
fn add_ran_block(f: &mut Function, l: &Loop, insts: Vec<Inst>) {
    let Some(rp) = ran_parts(f, l) else {
        unreachable!("dupcarry: plan checked the header test");
    };
    let ran = ran_in_preheader(f, l, &rp);
    let out = l.exit.1;
    let fb = f.add_block();
    let gb = f.add_block();
    let types: Vec<Type> = f.blocks[out].params.iter().map(|v| f.ty(*v)).collect();
    let params: Vec<Value> = types.iter().map(|t| f.add_param(fb, *t)).collect();
    let to_out = Target {
        block: Block(out as u32),
        args: params,
    };
    let to_fix = Target {
        block: gb,
        args: Vec::new(),
    };
    f.block_mut(gb).insts = insts;
    f.block_mut(gb).term = Term::Br(to_out.clone());
    f.block_mut(fb).term = ran_branch(&rp, ran, (to_fix, to_out));
    for t in f.blocks[l.header].term.targets_mut() {
        if t.block.0 as usize == out {
            t.block = fb;
        }
    }
}

// TRLC-LINKS: REQ-TC-512
/// `cbr ran` to `fix` when the loop ran, else to `out`.
fn ran_branch(rp: &RanParts, ran: Value, (fix, out): (Target, Target)) -> Term {
    if rp.enter_on_true {
        Term::CondBr(ran, fix, out)
    } else {
        Term::CondBr(ran, out, fix)
    }
}
