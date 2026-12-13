// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Sound intra-block dependence graph and memory disambiguation for [`super`].
//!
//! Builds exact SSA def-use, non-disjoint memory, barrier, and single-use compare-select
//! edges within one basic block, plus O(1) transitive reachability bitsets. Memory accesses
//! are proven disjoint via [`crate::opt::AddrFacts`], masked index spans (propagated through
//! constant `ptradd` offsets, `docs/faust.md`), non-escaping `noalias` objects, enclosing loop
//! versioning assumptions, and `private` words.

use crate::ir::*;
use crate::loopcopy::{innermost_loops, Loop};
use crate::noalias::NoAlias;
use crate::opt::{AddrFacts, Assumed, Root};
use crate::span::index_spans;
use std::collections::{BTreeMap, BTreeSet};

/// Memory-disambiguation context shared across all blocks of a function.
pub(super) struct FuncMem {
    pub(super) facts: AddrFacts,
    noalias: NoAlias,
    spans: BTreeMap<Value, (Root, i64, i64)>,
    loops: Vec<Loop>,
}

/// Per-block memory-disambiguation view.
pub(super) struct BlockMem<'a> {
    func: &'a FuncMem,
    assume: &'a Assumed,
    headers: Vec<usize>,
    private: BTreeSet<(Value, i64)>,
}

/// Memory classification of one instruction in a block.
#[derive(Clone, Copy)]
enum MemKind {
    Pure,
    Load(Value, Type),
    Store(Value, Type),
    Barrier,
}

/// Intra-block dependence graph with O(1) transitive reachability and compare-select binding.
pub(super) struct BlockDag {
    pub(super) n: usize,
    pub(super) def_pos: BTreeMap<Value, usize>,
    pub(super) succ: Vec<Vec<usize>>,
    /// Single-use `Cmp` bound to its `Select` (`cmp_of_sel[sel] = Some(cmp)`).
    pub(super) cmp_of_sel: Vec<Option<usize>>,
    /// Inverse of `cmp_of_sel` (`sel_of_cmp[cmp] = Some(sel)`).
    pub(super) sel_of_cmp: Vec<Option<usize>>,
    reach_words: usize,
    reach: Vec<u64>,
}

impl FuncMem {
    // TRLC-LINKS: REQ-TC-630
    /// Builds function-wide address facts, masked spans (propagated through constant `ptradd`),
    /// non-escaping `noalias` provenance, and innermost loop map.
    pub(super) fn new(f: &Function) -> FuncMem {
        let facts = AddrFacts::new(f);
        let consts = collect_int_consts(f);
        let key_of = |v: Value| facts.key_of(v);
        let mut spans = if f.attrs.no_index_spans && !f.attrs.circbuf {
            BTreeMap::new()
        } else {
            index_spans(f, &consts, &key_of)
        };
        propagate_span_offsets(f, &consts, &mut spans);
        FuncMem {
            facts,
            noalias: NoAlias::of(f),
            spans,
            loops: innermost_loops(f),
        }
    }

    // TRLC-LINKS: REQ-TC-630
    /// Per-block disambiguation view using only loops whose bodies contain `bi`.
    pub(super) fn for_block<'a>(
        &'a self,
        f: &Function,
        bi: usize,
        assume: &'a Assumed,
    ) -> BlockMem<'a> {
        let headers: Vec<usize> = self
            .loops
            .iter()
            .filter(|l| l.body.contains(&bi))
            .map(|l| l.header)
            .collect();
        let private: BTreeSet<(Value, i64)> = headers
            .iter()
            .flat_map(|&h| f.blocks[h].private.iter().copied())
            .filter(|w| w.loads)
            .map(|w| (w.root, w.off))
            .collect();
        BlockMem {
            func: self,
            assume,
            headers,
            private,
        }
    }
}

impl BlockMem<'_> {
    // TRLC-LINKS: REQ-TC-630
    /// Symmetric proof that `(a, ta)` and `(b, tb)` touch disjoint memory words.
    pub(super) fn disjoint(&self, (a, ta): (Value, Type), (b, tb): (Value, Type)) -> bool {
        if self.facts_disjoint((a, ta), (b, tb)) {
            return true;
        }
        self.span_disjoint((a, ta), (b, tb))
            || self.span_noalias_disjoint((a, ta), (b, tb))
            || self.private_disjoint(a, b)
    }

    // TRLC-LINKS: REQ-TC-630
    fn facts_disjoint(&self, a: (Value, Type), b: (Value, Type)) -> bool {
        let none = Assumed::new();
        if self.func.facts.disjoint((&none, 0), a, b) || self.func.facts.disjoint((&none, 0), b, a)
        {
            return true;
        }
        self.headers.iter().any(|&h| {
            self.func.facts.disjoint((self.assume, h), a, b)
                || self.func.facts.disjoint((self.assume, h), b, a)
        })
    }

    // TRLC-LINKS: REQ-TC-630
    fn range_of(&self, v: Value, ty: Type) -> (Root, i64, i64) {
        let w = i64::from(ty.words());
        if let Some((r, lo, hi)) = self.func.spans.get(&v) {
            return (r.clone(), *lo, hi.saturating_add(w));
        }
        let (r, off) = self.func.facts.key_of(v);
        (r, off, off.saturating_add(w))
    }

    // TRLC-LINKS: REQ-TC-630
    fn span_disjoint(&self, (a, ta): (Value, Type), (b, tb): (Value, Type)) -> bool {
        let (ra, loa, hia) = self.range_of(a, ta);
        let (rb, lob, hib) = self.range_of(b, tb);
        ra == rb && (hia <= lob || hib <= loa)
    }

    // TRLC-LINKS: REQ-TC-630
    fn span_noalias_disjoint(&self, (a, ta): (Value, Type), (b, tb): (Value, Type)) -> bool {
        let (ra, loa, hia) = self.range_of(a, ta);
        let (rb, lob, hib) = self.range_of(b, tb);
        let (wa, wb) = (hia.saturating_sub(loa), hib.saturating_sub(lob));
        let sep_a = wa > 0 && self.func.noalias.separates(&(ra.clone(), loa), wa, &rb);
        let sep_b = wb > 0 && self.func.noalias.separates(&(rb, lob), wb, &ra);
        sep_a || sep_b
    }

    // TRLC-LINKS: REQ-TC-630
    fn private_disjoint(&self, a: Value, b: Value) -> bool {
        let (ka, kb) = (self.func.facts.key_of(a), self.func.facts.key_of(b));
        if ka == kb {
            return false;
        }
        let is_priv = |k: &(Root, i64)| match k.0 {
            Root::Val(r) => self.private.contains(&(r, k.1)),
            Root::Sym(_) => false,
        };
        is_priv(&ka) || is_priv(&kb)
    }
}

impl BlockDag {
    // TRLC-LINKS: REQ-TC-630
    /// Builds the intra-block dependence DAG for `f.blocks[bi]`.
    pub(super) fn build(f: &Function, bi: usize, mem: &BlockMem) -> BlockDag {
        Self::build_with((f, bi), mem, true)
    }

    // TRLC-LINKS: REQ-TC-770
    /// [`BlockDag::build`] for a SIMD-resident loop body: a `select` is a conditional move
    /// there (each PE tests its own condition), not a break of the straight-line run, so
    /// only calls and volatile accesses order the block.
    pub(super) fn build_resident(f: &Function, bi: usize, mem: &BlockMem) -> BlockDag {
        Self::build_with((f, bi), mem, false)
    }

    // TRLC-LINKS: REQ-TC-630, REQ-TC-770
    fn build_with((f, bi): (&Function, usize), mem: &BlockMem, select_barriers: bool) -> BlockDag {
        let insts = &f.blocks[bi].insts;
        let n = insts.len();
        let def_pos = collect_defs(insts);
        let mut succ = vec![Vec::new(); n];
        add_ssa_edges(insts, &def_pos, &mut succ);
        add_mem_edges((f, insts, mem), &mut succ);
        let (cmp_of_sel, sel_of_cmp) = bind_cmp_selects(f, bi, &def_pos);
        add_run_barrier_edges(
            (f, insts),
            (&def_pos, &sel_of_cmp, select_barriers),
            &mut succ,
        );
        for v in &mut succ {
            v.sort_unstable();
            v.dedup();
        }
        let (reach_words, reach) = compute_reachability(n, &succ);
        BlockDag {
            n,
            def_pos,
            succ,
            cmp_of_sel,
            sel_of_cmp,
            reach_words,
            reach,
        }
    }

    // TRLC-LINKS: REQ-TC-630
    /// True if `from` reaches `to` along one or more dependence edges (or `from == to`).
    pub(super) fn reaches(&self, from: usize, to: usize) -> bool {
        if from == to {
            return true;
        }
        if from > to {
            return false;
        }
        let word = self.reach[from * self.reach_words + (to >> 6)];
        (word & (1u64 << (to & 63))) != 0
    }

    // TRLC-LINKS: REQ-TC-630
    /// True if neither `a` nor `b` depends on the other.
    pub(super) fn independent(&self, a: usize, b: usize) -> bool {
        !self.reaches(a, b) && !self.reaches(b, a)
    }
}

// TRLC-LINKS: REQ-TC-630
fn collect_int_consts(f: &Function) -> BTreeMap<Value, i64> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| match (i.op, i.result, &i.imm) {
            (Opcode::Const, Some(r), Imm::Int(c)) if i.ty.is_some_and(Type::is_int) => {
                Some((r, *c))
            }
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-630
/// Extends masked spans through constant `ptradd span, const_off` (e.g. mirrored Hermite taps).
fn propagate_span_offsets(
    f: &Function,
    consts: &BTreeMap<Value, i64>,
    spans: &mut BTreeMap<Value, (Root, i64, i64)>,
) {
    for i in f.blocks.iter().flat_map(|b| b.insts.iter()) {
        propagate_one_span(i, consts, spans);
    }
}

// TRLC-LINKS: REQ-TC-630
fn propagate_one_span(
    i: &Inst,
    consts: &BTreeMap<Value, i64>,
    spans: &mut BTreeMap<Value, (Root, i64, i64)>,
) {
    if i.op != Opcode::PtrAdd {
        return;
    }
    let (Some(r), Some(&off)) = (i.result, consts.get(&i.args[1])) else {
        return;
    };
    let Some((root, lo, hi)) = spans.get(&i.args[0]).cloned() else {
        return;
    };
    if let (Some(nlo), Some(nhi)) = (lo.checked_add(off), hi.checked_add(off)) {
        spans.entry(r).or_insert((root, nlo, nhi));
    }
}

// TRLC-LINKS: REQ-TC-630
fn collect_defs(insts: &[Inst]) -> BTreeMap<Value, usize> {
    insts
        .iter()
        .enumerate()
        .filter_map(|(k, i)| i.result.map(|r| (r, k)))
        .collect()
}

// TRLC-LINKS: REQ-TC-630
fn add_ssa_edges(insts: &[Inst], def_pos: &BTreeMap<Value, usize>, succ: &mut [Vec<usize>]) {
    for (k, inst) in insts.iter().enumerate() {
        for &d in inst.args.iter().filter_map(|a| def_pos.get(a)) {
            succ[d].push(k);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn classify_mem(f: &Function, inst: &Inst) -> MemKind {
    if inst.flags.vol {
        return MemKind::Barrier;
    }
    match inst.op {
        Opcode::Load if matches!(f.ty(inst.args[0]), Type::Ptr(_)) => {
            MemKind::Load(inst.args[0], inst.ty.unwrap_or(Type::I32))
        }
        Opcode::Store if matches!(f.ty(inst.args[0]), Type::Ptr(_)) => {
            MemKind::Store(inst.args[0], f.ty(inst.args[1]))
        }
        Opcode::Load | Opcode::Store | Opcode::Call => MemKind::Barrier,
        o if o.has_side_effects() => MemKind::Barrier,
        _ => MemKind::Pure,
    }
}

// TRLC-LINKS: REQ-TC-630
fn add_mem_edges((f, insts, mem): (&Function, &[Inst], &BlockMem), succ: &mut [Vec<usize>]) {
    let kinds: Vec<(usize, MemKind)> = insts
        .iter()
        .enumerate()
        .map(|(k, i)| (k, classify_mem(f, i)))
        .filter(|(_, m)| !matches!(m, MemKind::Pure))
        .collect();
    for (pos, &(i, ki)) in kinds.iter().enumerate() {
        add_mem_edges_from(mem, (ki, &kinds[pos + 1..]), &mut succ[i]);
    }
}

// TRLC-LINKS: REQ-TC-630
fn add_mem_edges_from(
    mem: &BlockMem,
    (ki, later): (MemKind, &[(usize, MemKind)]),
    out: &mut Vec<usize>,
) {
    for &(j, kj) in later {
        if mem_conflicts(mem, ki, kj) {
            out.push(j);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn mem_conflicts(mem: &BlockMem, a: MemKind, b: MemKind) -> bool {
    match (a, b) {
        (MemKind::Barrier, _) | (_, MemKind::Barrier) => true,
        (MemKind::Load(..), MemKind::Load(..)) => false,
        (MemKind::Store(pa, ta), MemKind::Load(pb, tb))
        | (MemKind::Load(pa, ta), MemKind::Store(pb, tb))
        | (MemKind::Store(pa, ta), MemKind::Store(pb, tb)) => !mem.disjoint((pa, ta), (pb, tb)),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-630
/// Binds each single-use `Cmp` whose sole use across `f` is operand 0 of a `Select` in block `bi`
/// so `isel::defer_compares` and `slpblock::cond` keep the compare adjacent to its select.
fn bind_cmp_selects(
    f: &Function,
    bi: usize,
    def_pos: &BTreeMap<Value, usize>,
) -> (Vec<Option<usize>>, Vec<Option<usize>>) {
    let insts = &f.blocks[bi].insts;
    let use_counts = total_use_counts(f);
    let mut cmp_of_sel = vec![None; insts.len()];
    let mut sel_of_cmp = vec![None; insts.len()];
    for (k, slot) in cmp_of_sel.iter_mut().enumerate() {
        let ctx = CmpCtx {
            def_pos,
            use_counts: &use_counts,
            sel_of_cmp: &sel_of_cmp,
        };
        if let Some(c) = single_use_cmp(insts, &ctx, k) {
            *slot = Some(c);
            sel_of_cmp[c] = Some(k);
        }
    }
    (cmp_of_sel, sel_of_cmp)
}

struct CmpCtx<'a> {
    def_pos: &'a BTreeMap<Value, usize>,
    use_counts: &'a BTreeMap<Value, usize>,
    sel_of_cmp: &'a [Option<usize>],
}

// TRLC-LINKS: REQ-TC-630
fn single_use_cmp(insts: &[Inst], ctx: &CmpCtx, k: usize) -> Option<usize> {
    let inst = &insts[k];
    if inst.op != Opcode::Select || inst.args.is_empty() {
        return None;
    }
    let cond = inst.args[0];
    if ctx.use_counts.get(&cond).copied() != Some(1) || inst.args[1..].contains(&cond) {
        return None;
    }
    let &c = ctx.def_pos.get(&cond)?;
    (insts[c].op == Opcode::Cmp && ctx.sel_of_cmp[c].is_none()).then_some(c)
}

// TRLC-LINKS: REQ-TC-630
/// Keeps every instruction in its original straight-line segment relative to MIR run-breaking
/// operations (`Call`, volatile/side-effect barriers, and non-`abs`/`min`/`max` `Select`s
/// that lower to `MI::If`) so interleaving never splits `slpblock` straight-line runs or
/// stretches live values across calls.
fn add_run_barrier_edges(
    (f, insts): (&Function, &[Inst]),
    (def_pos, sel_of_cmp, selects): (&BTreeMap<Value, usize>, &[Option<usize>], bool),
    succ: &mut [Vec<usize>],
) {
    let barriers: Vec<usize> = (0..insts.len())
        .filter(|&k| is_run_barrier((f, insts, def_pos), k, selects))
        .collect();
    if barriers.is_empty() {
        return;
    }
    let bset: BTreeSet<usize> = barriers.iter().copied().collect();
    for w in barriers.windows(2) {
        succ[w[0]].push(w[1]);
    }
    for (k, &sel) in sel_of_cmp.iter().enumerate() {
        let skip = bset.contains(&k) || sel.is_some_and(|s| bset.contains(&s));
        if !skip {
            connect_to_barriers(k, &barriers, succ);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn connect_to_barriers(k: usize, barriers: &[usize], succ: &mut [Vec<usize>]) {
    let pos = barriers.partition_point(|&b| b < k);
    if pos > 0 {
        succ[barriers[pos - 1]].push(k);
    }
    if pos < barriers.len() {
        succ[k].push(barriers[pos]);
    }
}

// TRLC-LINKS: REQ-TC-630
fn is_run_barrier(
    (f, insts, def_pos): (&Function, &[Inst], &BTreeMap<Value, usize>),
    k: usize,
    selects: bool,
) -> bool {
    if matches!(classify_mem(f, &insts[k]), MemKind::Barrier) {
        return true;
    }
    selects && insts[k].op == Opcode::Select && !is_straight_select(insts, def_pos, k)
}

// TRLC-LINKS: REQ-TC-630
/// True when `insts[k]` is a `Select` lowered as straight-line `MIN`/`MAX`/`ABS` (`MI::Comp`)
/// rather than a conditional move (`MI::If`) that breaks `slpblock` runs.
fn is_straight_select(insts: &[Inst], def_pos: &BTreeMap<Value, usize>, k: usize) -> bool {
    let sel = &insts[k];
    let Some(&ci) = sel.args.first().and_then(|v| def_pos.get(v)) else {
        return false;
    };
    let cmp = &insts[ci];
    if !is_ordered_cmp(cmp) || sel.args.len() < 3 {
        return false;
    }
    let (ca, cb, tv, fv) = (cmp.args[0], cmp.args[1], sel.args[1], sel.args[2]);
    let same = ca == tv && cb == fv;
    let swap = ca == fv && cb == tv;
    same || swap || is_neg_pair((insts, def_pos), tv, fv)
}

// TRLC-LINKS: REQ-TC-630
fn is_ordered_cmp(cmp: &Inst) -> bool {
    let ordered = matches!(
        cmp.imm,
        Imm::Cond(Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge)
    );
    cmp.op == Opcode::Cmp && ordered && cmp.args.len() >= 2
}

// TRLC-LINKS: REQ-TC-630
fn is_neg_pair((insts, def_pos): (&[Inst], &BTreeMap<Value, usize>), a: Value, b: Value) -> bool {
    is_neg_of((insts, def_pos), a, b) || is_neg_of((insts, def_pos), b, a)
}

// TRLC-LINKS: REQ-TC-630
fn is_neg_of((insts, def_pos): (&[Inst], &BTreeMap<Value, usize>), a: Value, b: Value) -> bool {
    def_pos
        .get(&a)
        .is_some_and(|&i| insts[i].op == Opcode::Neg && insts[i].args.first() == Some(&b))
}

// TRLC-LINKS: REQ-TC-630
fn total_use_counts(f: &Function) -> BTreeMap<Value, usize> {
    let mut counts = BTreeMap::new();
    for b in &f.blocks {
        count_block_uses(b, &mut counts);
    }
    counts
}

// TRLC-LINKS: REQ-TC-630
fn count_block_uses(b: &BlockData, counts: &mut BTreeMap<Value, usize>) {
    for &a in b.insts.iter().flat_map(|i| i.args.iter()) {
        *counts.entry(a).or_insert(0) += 1;
    }
    for a in b.term.uses() {
        *counts.entry(a).or_insert(0) += 1;
    }
}

// TRLC-LINKS: REQ-TC-630
fn compute_reachability(n: usize, succ: &[Vec<usize>]) -> (usize, Vec<u64>) {
    let words = n.div_ceil(64).max(1);
    let mut reach = vec![0u64; n * words];
    for i in (0..n).rev() {
        for &j in &succ[i] {
            or_reach_row(&mut reach, words, (i, j));
        }
    }
    (words, reach)
}

// TRLC-LINKS: REQ-TC-630
fn or_reach_row(reach: &mut [u64], words: usize, (i, j): (usize, usize)) {
    let base_i = i * words;
    reach[base_i + (j >> 6)] |= 1u64 << (j & 63);
    let base_j = j * words;
    for w in 0..words {
        reach[base_i + w] |= reach[base_j + w];
    }
}
