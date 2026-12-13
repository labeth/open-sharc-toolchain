// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! The body of an innermost loop as one straight-line block, the unit a SIMD-resident loop
//! plans (lane groups: `docs/faust.md`).
//!
//! The blocks of the loop are concatenated in layout order; a join block's parameter becomes
//! a `select` on the condition of the branch that opened the diamond (if-conversion, for
//! planning only); the header's parameters stay parameters and the back edge targets the
//! merged block itself, so loop-carried values look as in a one-block loop. Instructions of a
//! branch arm carry the arm's group (never paired with another group); arms the producer
//! marks rare (`cbr.pN` below [`COLD`]) are left out.

use crate::ir::*;

/// Frequency (thousandths of the loop's passes, [`crate::freq`]) below which a block is
/// cold.
const COLD: u16 = 250;
/// Frequency from which a block runs on every pass.
const EVERY: u16 = 950;

/// One loop body as a straight-line block of a copy of the function.
pub(crate) struct LoopView {
    pub(crate) f: Function,
    /// The merged block in `f` (the header's place).
    pub(crate) bi: usize,
    /// Group of each instruction: 0 runs on every pass, else the arm's block index + 1.
    pub(crate) group: Vec<usize>,
    /// The header block in the original function.
    pub(crate) header: usize,
    /// Instructions left out as cold code.
    pub(crate) cold: usize,
}

// TRLC-LINKS: REQ-TC-770
/// Blocks of the loop headed by `h` (entered from outside) in reverse post-order of its
/// forward edges, when the loop has no inner loop.
fn loop_blocks(f: &Function, h: usize) -> Option<Vec<usize>> {
    if !super::reaches(f, h, h) {
        return None;
    }
    let body: Vec<usize> = (0..f.blocks.len())
        .filter(|&b| b == h || (super::reaches(f, h, b) && super::reaches(f, b, h)))
        .collect();
    let entered = (0..f.blocks.len())
        .filter(|b| !body.contains(b))
        .any(|b| super::succs(&f.blocks[b].term).any(|t| t.block.0 as usize == h));
    let inner = body
        .iter()
        .any(|&b| b != h && super::reaches_avoiding(f, (b, b), Some(h)));
    if !entered || inner {
        return None;
    }
    Some(rpo(f, h, &body))
}

// TRLC-LINKS: REQ-TC-770
/// Reverse post-order of `body` from `h`, edges back into `h` left out.
fn rpo(f: &Function, h: usize, body: &[usize]) -> Vec<usize> {
    let mut seen = vec![false; f.blocks.len()];
    let mut post = Vec::new();
    let mut stack = vec![(h, false)];
    while let Some((b, done)) = stack.pop() {
        if done {
            post.push(b);
            continue;
        }
        if std::mem::replace(&mut seen[b], true) {
            continue;
        }
        stack.push((b, true));
        let next = super::succs(&f.blocks[b].term).map(|t| t.block.0 as usize);
        let inner = next.filter(|&s| s != h && body.contains(&s) && !seen[s]);
        stack.extend(inner.map(|s| (s, false)).collect::<Vec<_>>());
    }
    post.reverse();
    post
}

// TRLC-LINKS: REQ-TC-770
/// The arms of `b`'s conditional branch inside `body`: (condition, then, else).
fn arms(f: &Function, b: usize, body: &[usize]) -> Option<(Value, usize, usize)> {
    let Term::CondBr(c, t, e) = &f.blocks[b].term else {
        return None;
    };
    let (t, e) = (t.block.0 as usize, e.block.0 as usize);
    if !body.contains(&t) || !body.contains(&e) {
        return None;
    }
    Some((*c, t, e))
}

// TRLC-LINKS: REQ-TC-770
/// The value each arm passes to the join block `j`'s parameter `k` (the arm's own `br`).
fn arm_arg(f: &Function, arm: usize, (j, k): (usize, usize)) -> Option<Value> {
    super::succs(&f.blocks[arm].term)
        .find(|t| t.block.0 as usize == j)
        .and_then(|t| t.args.get(k).copied())
}

/// The merged block under construction.
struct Merge {
    insts: Vec<Inst>,
    group: Vec<usize>,
    cold: usize,
    /// Arm block -> (opening condition, then arm, else arm).
    opened: Vec<Option<(Value, usize, usize)>>,
}

impl Merge {
    // TRLC-LINKS: REQ-TC-770
    /// The selects standing for join block `j`'s parameters.
    fn joins(&mut self, f: &Function, j: usize) {
        for (k, &p) in f.blocks[j].params.iter().enumerate() {
            let i = self
                .join_select(f, (j, k, p))
                .unwrap_or_else(|| opaque(f, p));
            self.push(i, 0);
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// Parameter `k` (`p`) of join block `j` as a select, when its two predecessors are the
    /// arms of one conditional branch.
    fn join_select(&self, f: &Function, (j, k, p): (usize, usize, Value)) -> Option<Inst> {
        let preds: Vec<usize> = (0..f.blocks.len())
            .filter(|&b| super::succs(&f.blocks[b].term).any(|t| t.block.0 as usize == j))
            .collect();
        let [a, b] = preds[..] else {
            return None;
        };
        let (c, t, e) = self.opened[a].filter(|o| self.opened[b] == Some(*o))?;
        let (vt, ve) = (arm_arg(f, t, (j, k))?, arm_arg(f, e, (j, k))?);
        Some(select(f, p, (c, vt, ve)))
    }

    // TRLC-LINKS: REQ-TC-770
    /// Appends block `b` of the loop headed by `h`: its join selects, then its instructions
    /// (group 0 when it runs on every pass, else its own group).
    fn block(&mut self, f: &Function, (b, h): (usize, usize), every: bool) {
        if b != h {
            self.joins(f, b);
        }
        let group = if every { 0 } else { b + 1 };
        for i in &f.blocks[b].insts {
            self.push(i.clone(), group);
        }
    }

    // TRLC-LINKS: REQ-TC-770
    fn push(&mut self, i: Inst, group: usize) {
        self.insts.push(i);
        self.group.push(group);
    }
}

// TRLC-LINKS: REQ-TC-770
/// A definition of `p` the planner never pairs (a join it cannot express as a select): a
/// bitcast of nothing, which [`super::grow`] classifies as `Other`.
fn opaque(f: &Function, p: Value) -> Inst {
    Inst {
        result: Some(p),
        ty: Some(f.ty(p)),
        op: Opcode::Bitcast,
        flags: Flags::default(),
        imm: Imm::None,
        args: Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-770
fn select(f: &Function, p: Value, (c, t, e): (Value, Value, Value)) -> Inst {
    Inst {
        result: Some(p),
        ty: Some(f.ty(p)),
        op: Opcode::Select,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![c, t, e],
    }
}

// TRLC-LINKS: REQ-TC-770
/// The body of the innermost loop headed by `h` as one block, if it has the supported shape
/// (a chain of blocks with two-armed diamonds).
pub(crate) fn view(f: &Function, h: usize) -> Option<LoopView> {
    let body = loop_blocks(f, h)?;
    let n = f.blocks.len();
    let mut m = Merge {
        insts: Vec::new(),
        group: Vec::new(),
        cold: 0,
        opened: vec![None; n],
    };
    let freq = crate::freq::block_freq(f);
    for &b in &body {
        if freq[b] < COLD {
            m.cold += f.blocks[b].insts.len();
        } else {
            let every = b == h || !super::reaches_avoiding(f, (h, h), Some(b));
            m.block(f, (b, h), every && freq[b] >= EVERY);
        }
        if let Some(o) = arms(f, b, &body) {
            m.opened[o.1] = Some(o);
            m.opened[o.2] = Some(o);
        }
    }
    let latch = body
        .iter()
        .flat_map(|&b| super::succs(&f.blocks[b].term))
        .find(|t| t.block.0 as usize == h)?
        .args
        .clone();
    // The merged block replaces the header (the preheader's edge and the back edge keep
    // their target); the other blocks of the body are emptied so every value keeps one
    // definition.
    let mut g = f.clone();
    for &b in &body[1..] {
        let blk = &mut g.blocks[b];
        blk.params.clear();
        blk.insts.clear();
        blk.term = Term::Unreachable;
    }
    let blk = &mut g.blocks[h];
    blk.insts = m.insts;
    blk.term = Term::Br(Target {
        block: Block(h as u32),
        args: latch,
    });
    Some(LoopView {
        f: g,
        bi: h,
        group: m.group,
        header: h,
        cold: m.cold,
    })
}
