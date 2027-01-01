// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Counted hardware-loop recognition (`LCNTR = n - i, DO end UNTIL LCE`, PGR 4-45) and
//! contiguous block layout for hardware loop bodies.

use sir::{Block, BlockData, Cond, Function, Inst, Opcode, Term, Type, Value};
use std::collections::{BTreeMap, BTreeSet};

/// A counted loop `for (i = i0; i < n; i++)` that becomes `LCNTR = n - i, DO end UNTIL LCE`
/// (PGR 4-45). Shape (after mem2reg): header `H(i, ..)` holding only `c = cmp.lt i, n` and
/// `cbr c, B(), X()`; the natural loop of the single back edge `L -> H` contains no calls,
/// no other exits and passes `add i, 1` for `i`; `n` is defined outside the loop.
#[derive(Clone, Debug)]
pub struct HwLoop {
    /// The counter's `add i, 1` when the counter is used for nothing else: the hardware
    /// counts instead, so the increment is not emitted.
    pub dead_inc: Option<Value>,
    pub latch: u32,
    pub body: Vec<u32>,
    pub exit: u32,
    pub n: Value,
    pub i: Value,
    pub unsigned: bool,
}

/// Fewest runs of cold blocks [`cold_last`] moves (one run saves about what the jump over
/// the moved blocks costs).
const COLD_RUNS_MIN: usize = 2;

struct HwLoopCtx<'a> {
    f: &'a Function,
    cold: &'a [bool],
    preds: &'a [Vec<Block>],
    idom: &'a [Option<Block>],
}

struct HeaderInfo {
    tb: u32,
    xb: u32,
    i: Value,
    n: Value,
    ipos: usize,
    unsigned: bool,
}

struct LoopShape<'a> {
    h: u32,
    latch: u32,
    body: &'a BTreeSet<u32>,
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-425
/// Finds counted loops eligible for SHARC hardware `DO` loops, capped to the innermost three
/// nesting levels per docs/abi.md.
pub(super) fn find_hw_loops(sel: &super::Sel<'_>) -> BTreeMap<u32, HwLoop> {
    let f = sel.f;
    let cold = sir::freq::cold_blocks(f);
    let preds = f.preds();
    let ctx = HwLoopCtx {
        f,
        cold: &cold,
        preds: &preds,
        idom: &sel.idom,
    };
    let mut out: BTreeMap<u32, HwLoop> = (0..f.blocks.len())
        .filter_map(|h| Some((h as u32, ctx.candidate(h)?)))
        .collect();
    keep_innermost_three(&mut out);
    if out.len() <= 1 {
        return out;
    }
    let heads = out.keys().copied().collect::<BTreeSet<_>>();
    for (&h, l) in &mut out {
        if let Some(arms) = short_tail_arms(sel, (h, l), &ctx) {
            put_main_arm_first(arms, &mut l.body, (&ctx, &heads));
        }
    }
    out
}

/// The arms of a leading `if (i < split)` of a loop body.
struct SplitArms {
    /// The first iterations.
    yes: u32,
    /// The tail.
    no: u32,
}

// TRLC-LINKS: REQ-TC-053
/// The arms of a leading `if (i < split)` with a short tail that stands first. Explicit
/// probabilities take priority.
fn short_tail_arms(
    sel: &super::Sel<'_>,
    (h, l): (u32, &HwLoop),
    ctx: &HwLoopCtx,
) -> Option<SplitArms> {
    let [first, second, ..] = l.body.as_slice() else {
        return None;
    };
    let b = &sel.f.blocks[*first as usize];
    let (c, yes, no) = header_cond_br(&b.term)?;
    let separate = [yes, no].iter().all(|&a| ctx.preds[a as usize].len() == 1);
    if b.prob.is_some() || *second != no || !separate {
        return None;
    }
    let cmp = b.insts.iter().find(|i| i.result == Some(c))?;
    if cmp.op != Opcode::Cmp || cmp.imm != sir::Imm::Cond(Cond::Lt) || cmp.args[0] != l.i {
        return None;
    }
    let (end, split) = (sel.const_of(l.n)?, sel.const_of(cmp.args[1])?);
    let count = sel.known_loop_count(h, l)?;
    let tail = (end as u32).wrapping_sub(split as u32);
    (1..=count / 3)
        .contains(&tail)
        .then_some(SplitArms { yes, no })
}

// TRLC-LINKS: REQ-TC-053
/// Puts the common arm of a loop body first. Swaps only contiguous, separately dominated arms,
/// leaving their join and the DO latch in place. A plain diamond pays an extra jump to the join
/// on the common path; only nested DOs (`heads`), whose loop exits can absorb that jump, swap.
fn put_main_arm_first(
    SplitArms { yes, no }: SplitArms,
    body: &mut [u32],
    (ctx, heads): (&HwLoopCtx, &BTreeSet<u32>),
) {
    let n = body.len();
    let arms = &mut body[1..n - 1];
    let dominated = |a, x| sir::verify::dominates(ctx.idom, Block(a), Block(x));
    let mid = arms.iter().take_while(|&&x| dominated(no, x)).count();
    if arms.get(mid) != Some(&yes) {
        return;
    }
    let len = arms[mid..]
        .iter()
        .take_while(|&&x| dominated(yes, x))
        .count();
    if arms[mid..mid + len].iter().any(|x| heads.contains(x)) {
        arms[..mid + len].rotate_left(mid);
    }
}

struct BodyWalk {
    body: BTreeSet<u32>,
    work: Vec<u32>,
}

impl HwLoopCtx<'_> {
    // TRLC-LINKS: REQ-TC-053
    /// Checks whether block `h` is the header of a valid hardware loop and builds its [`HwLoop`].
    fn candidate(&self, h: usize) -> Option<HwLoop> {
        let hdr = self.parse_header(h)?;
        let latch = self.find_single_latch(h, hdr.tb, hdr.xb)?;
        let body = self.natural_body(h as u32, latch);
        let shape = LoopShape {
            h: h as u32,
            latch,
            body: &body,
        };
        if !self.shape_valid(&hdr, &shape) {
            return None;
        }
        self.build_hw_loop(&hdr, &shape)
    }

    // TRLC-LINKS: REQ-TC-053
    fn shape_valid(&self, hdr: &HeaderInfo, shape: &LoopShape) -> bool {
        if !shape.body.contains(&hdr.tb) || shape.body.contains(&hdr.xb) {
            return false;
        }
        self.body_valid(shape) && !self.def_in_loop(hdr.n, shape)
    }

    // TRLC-LINKS: REQ-TC-053
    fn build_hw_loop(&self, hdr: &HeaderInfo, shape: &LoopShape) -> Option<HwLoop> {
        let la = self.latch_inc(hdr, shape)?;
        let order = self.body_order(shape.body, hdr.tb, shape.latch)?;
        let dead_inc = is_dead_counter(self.f, hdr.i, la).then_some(la);
        Some(HwLoop {
            dead_inc,
            latch: shape.latch,
            body: order,
            exit: hdr.xb,
            n: hdr.n,
            i: hdr.i,
            unsigned: hdr.unsigned,
        })
    }

    // TRLC-LINKS: REQ-TC-053
    /// Parses a hardware-loop header: single `cmp.lt i, n` feeding a parameter-less `CondBr`.
    fn parse_header(&self, h: usize) -> Option<HeaderInfo> {
        let hb = &self.f.blocks[h];
        let (c, tb, xb) = header_cond_br(&hb.term)?;
        // Header contents: only the compare (constants are hoisted by sir::opt).
        let ci = header_single_cmp(hb, c)?;
        let unsigned = cmp_lt_unsigned(self.f, ci)?;
        let (i, n) = (ci.args[0], ci.args[1]);
        let ipos = hb.params.iter().position(|p| *p == i)?;
        Some(HeaderInfo {
            tb,
            xb,
            i,
            n,
            ipos,
            unsigned,
        })
    }

    // TRLC-LINKS: REQ-TC-053
    /// Returns the unique back-edge latch dominated by header `h`, rejecting self-edges.
    fn find_single_latch(&self, h: usize, tb: u32, xb: u32) -> Option<u32> {
        let latches: Vec<u32> = self.preds[h]
            .iter()
            .map(|p| p.0)
            .filter(|p| sir::verify::dominates(self.idom, Block(h as u32), Block(*p)))
            .collect();
        if latches.len() != 1 || tb == h as u32 || xb == h as u32 {
            return None;
        }
        Some(latches[0])
    }

    // TRLC-LINKS: REQ-TC-053
    /// Natural loop body: blocks reaching `latch` without passing through header `h`.
    fn natural_body(&self, h: u32, latch: u32) -> BTreeSet<u32> {
        let mut walk = BodyWalk {
            body: [latch].into_iter().collect(),
            work: vec![latch],
        };
        while let Some(x) = walk.work.pop() {
            if x != h {
                self.push_body_preds((x, h), &mut walk);
            }
        }
        walk.body
    }

    // TRLC-LINKS: REQ-TC-053
    fn push_body_preds(&self, (x, h): (u32, u32), walk: &mut BodyWalk) {
        for p in &self.preds[x as usize] {
            if p.0 != h && walk.body.insert(p.0) {
                walk.work.push(p.0);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// Checks that no body block calls out, exits the loop, or terminates the function.
    fn body_valid(&self, shape: &LoopShape) -> bool {
        shape
            .body
            .iter()
            .all(|b| self.block_valid_in_loop(*b, shape))
    }

    // TRLC-LINKS: REQ-TC-053
    fn block_valid_in_loop(&self, b: u32, shape: &LoopShape) -> bool {
        let blk = &self.f.blocks[b as usize];
        let no_calls = blk.insts.iter().all(inst_ok_in_hw_loop);
        let inside =
            blk.term.targets().iter().all(|t| {
                shape.body.contains(&t.block.0) || (t.block.0 == shape.h && b == shape.latch)
            });
        let not_exit = !matches!(blk.term, Term::Ret(_) | Term::Unreachable);
        no_calls && inside && not_exit
    }

    // TRLC-LINKS: REQ-TC-053
    /// True if `v` is defined inside the loop (header or body).
    fn def_in_loop(&self, v: Value, shape: &LoopShape) -> bool {
        shape
            .body
            .iter()
            .chain(std::iter::once(&shape.h))
            .any(|b| block_defines(&self.f.blocks[*b as usize], v))
    }

    // TRLC-LINKS: REQ-TC-053
    /// Finds the latch's `add i, 1` argument passed back for counter `hdr.i`.
    fn latch_inc(&self, hdr: &HeaderInfo, shape: &LoopShape) -> Option<Value> {
        let la = match &self.f.blocks[shape.latch as usize].term {
            Term::Br(t) if t.block.0 == shape.h => t.args[hdr.ipos],
            _ => return None,
        };
        let inc = shape
            .body
            .iter()
            .flat_map(|b| self.f.blocks[*b as usize].insts.iter())
            .find(|x| x.result == Some(la))?;
        is_unit_inc(self.f, inc, hdr.i).then_some(la)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-301, REQ-TC-425
    /// Orders the loop body in RPO (requiring `tb` first), with latch last and cold runs late.
    fn body_order(&self, body: &BTreeSet<u32>, tb: u32, latch: u32) -> Option<Vec<u32>> {
        let order: Vec<u32> = self
            .f
            .rpo()
            .iter()
            .map(|b| b.0)
            .filter(|b| body.contains(b))
            .collect();
        if order.first() != Some(&tb) {
            return None;
        }
        Some(cold_last(latch_last(order, latch), self.cold))
    }
}

// TRLC-LINKS: REQ-TC-053
fn header_cond_br(term: &Term) -> Option<(Value, u32, u32)> {
    match term {
        Term::CondBr(c, t, x) if t.args.is_empty() && x.args.is_empty() => {
            Some((*c, t.block.0, x.block.0))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053
fn header_single_cmp(hb: &BlockData, c: Value) -> Option<&Inst> {
    let [ci] = hb.insts.as_slice() else {
        return None;
    };
    (ci.result == Some(c) && ci.op == Opcode::Cmp).then_some(ci)
}

// TRLC-LINKS: REQ-TC-053
fn cmp_lt_unsigned(f: &Function, ci: &Inst) -> Option<bool> {
    match (&ci.imm, f.ty(ci.args[0])) {
        (sir::Imm::Cond(Cond::Lt), Type::I32) => Some(false),
        (sir::Imm::Cond(Cond::Lt), Type::U32) => Some(true),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053
fn inst_ok_in_hw_loop(i: &Inst) -> bool {
    if matches!(i.op, Opcode::Call | Opcode::CallInd) {
        return false;
    }
    if i.op != Opcode::Intrin {
        return true;
    }
    // A single register-only seed instruction cannot branch or touch the loop stack.
    // Keep the asm opaque to scheduling and reject compound templates.
    matches!(&i.imm, sir::Imm::Name(n) if n == "nop" || n.starts_with("loc:")
        || matches!(n.as_str(), "asmop:=r,r::%F0 = RECIPS %F1;" | "asmop:=r,r::%F0 = RSQRTS %F1;"))
}

// TRLC-LINKS: REQ-TC-053
fn block_defines(blk: &BlockData, v: Value) -> bool {
    blk.params.contains(&v) || blk.insts.iter().any(|i| i.result == Some(v))
}

// TRLC-LINKS: REQ-TC-053
fn is_unit_inc(f: &Function, x: &Inst, counter: Value) -> bool {
    if x.op != Opcode::Add || x.flags.sat || x.args[0] != counter {
        return false;
    }
    is_const_one(f, x.args[1])
}

// TRLC-LINKS: REQ-TC-053
fn is_const_one(f: &Function, v: Value) -> bool {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .any(|k| k.result == Some(v) && k.op == Opcode::Const && matches!(k.imm, sir::Imm::Int(1)))
}

// TRLC-LINKS: REQ-TC-053
fn is_dead_counter(f: &Function, i: Value, la: Value) -> bool {
    uses_of(f, i) == 2 && uses_of(f, la) == 1
}

// TRLC-LINKS: REQ-TC-053
fn uses_of(f: &Function, v: Value) -> usize {
    f.blocks
        .iter()
        .map(|b| {
            b.insts.iter().filter(|x| x.args.contains(&v)).count()
                + b.term.uses().iter().filter(|u| **u == v).count()
        })
        .sum()
}

// TRLC-LINKS: REQ-TC-425
/// The body order `order` (reverse post-order) with the latch moved to the end. Reverse
/// post-order may visit an inner loop's body after the outer latch (the inner header's exit
/// edge first); [`layout`] places an inner hardware loop's body right after its header
/// whatever its position here, and any other block keeps its explicit branches, so only the
/// latch has to close the DO body (PGR 4-45). Before, such an outer loop stayed a
/// compare-and-branch loop.
fn latch_last(mut order: Vec<u32>, latch: u32) -> Vec<u32> {
    order.retain(|b| *b != latch);
    order.push(latch);
    order
}

// TRLC-LINKS: REQ-TC-301
/// The body order `order` (reverse post-order, first block first, latch last) with the cold
/// blocks ([`sir::freq::cold_blocks`]) moved, in their order, to just before the latch: the
/// common path falls through its event branches (a not-taken jump, 2 cycles) instead of
/// jumping over the event code (a taken jump, 5), and pays one jump over the cold blocks per
/// iteration (2 to 4 cycles), so only with at least [`COLD_RUNS_MIN`] runs of cold blocks to
/// move, or one when cold blocks already end the body (that jump is paid already). Every
/// block still follows its dominators (a block a cold block dominates is cold).
/// `SHARC_CC_COLD_LAYOUT=0` keeps the plain order (A/B measurements).
fn cold_last(order: Vec<u32>, cold: &[bool]) -> Vec<u32> {
    let n = order.len();
    let off = std::env::var("SHARC_CC_COLD_LAYOUT").is_ok_and(|v| v == "0");
    if n < 3 || off {
        return order;
    }
    let is_cold = |k: usize| k > 0 && k + 1 < n && cold[order[k] as usize];
    // Runs of cold blocks not already at the end: each is one jump the common path skips.
    let tail = (1..n - 1).rev().take_while(|k| is_cold(*k)).count();
    let runs = (1..n - 1 - tail)
        .filter(|k| is_cold(*k) && !is_cold(k - 1))
        .count();
    // With cold blocks already before the latch the common path jumps over them anyway: one
    // more run joins them for free.
    if runs < COLD_RUNS_MIN && (tail == 0 || runs == 0) {
        return order;
    }
    let hot = (0..n).filter(|k| !is_cold(*k)).map(|k| order[k]);
    let mut out: Vec<u32> = hot.collect();
    let latch = out.pop();
    out.extend((0..n).filter(|k| is_cold(*k)).map(|k| order[k]));
    out.extend(latch);
    out
}

// TRLC-LINKS: REQ-TC-053
/// Keeps nesting within the ABI budget (docs/abi.md: at most 3 levels of the six-entry loop
/// stack, PGR 4-48): in a deeper nest the outermost loops stay compare-and-branch loops, so
/// the innermost three, where the time goes, keep their zero-overhead DO.
fn keep_innermost_three(out: &mut BTreeMap<u32, HwLoop>) {
    let heads: Vec<u32> = out.keys().copied().collect();
    let inside = |h: u32, o: u32| o != h && out[&h].body.contains(&o);
    // height(h): the longest chain of hardware loops from h inwards (1 for an innermost one).
    let mut height: BTreeMap<u32, usize> = BTreeMap::new();
    let mut by_size = heads.clone();
    by_size.sort_by_key(|h| out[h].body.len());
    for h in by_size {
        let ht = 1 + heads
            .iter()
            .filter(|o| inside(h, **o))
            .map(|o| height.get(o).copied().unwrap_or(0))
            .max()
            .unwrap_or(0);
        height.insert(h, ht);
    }
    for (h, ht) in height {
        if ht > 3 {
            out.remove(&h);
        }
    }
}

struct LayoutState<'a> {
    loops: &'a BTreeMap<u32, HwLoop>,
    placed: Vec<bool>,
    out: Vec<Block>,
}

impl LayoutState<'_> {
    // TRLC-LINKS: REQ-TC-053
    fn place(&mut self, b: u32) {
        if self.placed[b as usize] {
            return;
        }
        self.placed[b as usize] = true;
        self.out.push(Block(b));
        if let Some(l) = self.loops.get(&b) {
            for x in &l.body {
                self.place(*x);
            }
        }
    }
}

/// Mutable traversal state for [`false_trace_layout`].
struct FalseTrace {
    placed: Vec<bool>,
    out: Vec<Block>,
    queue: std::collections::VecDeque<u32>,
}

impl FalseTrace {
    // TRLC-LINKS: REQ-TC-984
    /// Appends block `b` to the cold queue if it has not yet been placed.
    fn queue_if_new(&mut self, b: u32) {
        if !self.placed[b as usize] {
            self.queue.push_back(b);
        }
    }

    // TRLC-LINKS: REQ-TC-984
    /// Queues cold targets of `term` and returns the immediate fall-through successor, if any.
    fn step_term(&mut self, term: &Term) -> Option<u32> {
        match term {
            Term::Br(t) => Some(t.block.0),
            Term::CondBr(_, t, fl) => {
                self.queue_if_new(t.block.0);
                Some(fl.block.0)
            }
            Term::Switch(_, d, cases) => {
                for (_, t) in cases {
                    self.queue_if_new(t.block.0);
                }
                Some(d.block.0)
            }
            Term::Ret(_) | Term::Unreachable | Term::Open => None,
        }
    }

    // TRLC-LINKS: REQ-TC-984
    /// Follows fall-through edges starting at `start` until reaching an already-placed block
    /// or function exit.
    fn trace_from(&mut self, f: &Function, start: u32) {
        let mut next = Some(start);
        while let Some(cur) = next {
            if self.placed[cur as usize] {
                return;
            }
            self.placed[cur as usize] = true;
            self.out.push(Block(cur));
            next = self.step_term(&f.blocks[cur as usize].term);
        }
    }
}

// TRLC-LINKS: REQ-TC-984
/// Greedy false-edge trace layout for acyclic cold-out-of-line functions: follows each
/// `CondBr`'s false (fall-through) target immediately and queues its true (cold) target.
/// Every block `v != Block(0)` is only placed after at least one CFG predecessor `u`, so by
/// induction every strict dominator of `v` (which dominates `u`) precedes `v`.
fn false_trace_layout(f: &Function) -> Vec<Block> {
    let mut tr = FalseTrace {
        placed: vec![false; f.blocks.len()],
        out: Vec::with_capacity(f.blocks.len()),
        queue: std::collections::VecDeque::from([0u32]),
    };
    while let Some(start) = tr.queue.pop_front() {
        tr.trace_from(f, start);
    }
    tr.out
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-984
/// Block order: reverse post-order, but every hardware loop's body follows its header
/// contiguously, latch last (the DO end must close the body, PGR 4-45). Acyclic functions
/// marked `cold_out_of_line` instead use [`false_trace_layout`] so hot false-edge paths
/// fall straight through without taken jumps.
pub(super) fn layout(f: &Function, loops: &BTreeMap<u32, HwLoop>) -> Vec<Block> {
    if f.attrs.cold_out_of_line && loops.is_empty() {
        return false_trace_layout(f);
    }
    let rpo: Vec<u32> = f.rpo().iter().map(|b| b.0).collect();
    let mut st = LayoutState {
        loops,
        placed: vec![false; f.blocks.len()],
        out: Vec::new(),
    };
    for b in rpo {
        st.place(b);
    }
    st.out
}

// TRLC-LINKS: REQ-TC-052
/// Whether block `b` can reach itself.
pub(super) fn in_cycle(f: &Function, b: Block) -> bool {
    let mut seen = vec![false; f.blocks.len()];
    let mut work: Vec<u32> = f.blocks[b.0 as usize]
        .term
        .targets()
        .iter()
        .map(|t| t.block.0)
        .collect();
    while let Some(x) = work.pop() {
        if x == b.0 {
            return true;
        }
        if std::mem::replace(&mut seen[x as usize], true) {
            continue;
        }
        work.extend(
            f.blocks[x as usize]
                .term
                .targets()
                .iter()
                .map(|t| t.block.0),
        );
    }
    false
}
