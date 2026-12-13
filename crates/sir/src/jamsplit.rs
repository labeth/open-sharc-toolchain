// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! The unroll-and-jam's hoisted alias test ([`crate::jamhoist`]) taken out of the passes:
//! the test's result is the same in every pass (docs/perf.md, Paired outer iterations with alias
//! tests), yet each pass branched on it (a test and a
//! taken jump per pass). The jammed outer loop is copied as a whole nest
//! ([`crate::loopcopy::nest_at`]); the entry chooses once: when the test holds, the copy
//! runs, whose passes go straight into the fused inner loop; otherwise the original runs,
//! whose header goes straight to the single iteration (the original loop, as before the
//! jam). Exact: in both copies every pass takes the path it took before, the test's value
//! being the same. The entry's branch is the guard for timing analysis (disjoint, the
//! original loop its fallback), so neither copy runs a pass slower than before. A nest of
//! more than [`SPLIT_MAX`] instructions keeps the per-pass test (code size).

use crate::guard::{self, GuardKind};
use crate::ir::*;
use crate::jamloop::CountedJam;
use crate::loopcopy;

/// Largest outer loop (instructions, jammed and single paths together) that is copied.
pub const SPLIT_MAX: usize = 400;

/// The jammed nest around a hoisted test: the outer header, its in-loop side (then or
/// else), the original single iteration's first and last blocks, the jammed check `j`,
/// pass entry `jp`, jammed latch `postj`, jam factor `k`, the blocks `jp` chooses between
/// (`fused`: into the fused loop, `fb`: to the single iteration), the outer loop's entry
/// block `at` and the test's value `ok`.
pub(crate) struct Split {
    pub h: usize,
    pub h_then: bool,
    pub j: usize,
    pub pre: usize,
    pub post: usize,
    pub jp: usize,
    pub postj: usize,
    pub k: usize,
    pub fused: usize,
    pub fb: usize,
    pub at: usize,
    pub ok: Value,
}

// TRLC-LINKS: REQ-TC-495
/// A target without arguments.
fn to(b: usize) -> Target {
    Target {
        block: Block(b as u32),
        args: vec![],
    }
}

// TRLC-LINKS: REQ-TC-602
fn const_i1(f: &Function, v: Value) -> Option<bool> {
    let (b, i) = crate::opt::def_of(f, v)?;
    let inst = &f.blocks[b].insts[i];
    if inst.op != Opcode::Const {
        return None;
    }
    match inst.imm {
        Imm::Int(0) => Some(false),
        Imm::Int(1) => Some(true),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-602
/// Computes a threaded replacement for one branch target reaching `at_blk`.
/// Returns `(replacement, jumps_to_else, kept_join)`.
fn thread_target(
    f: &Function,
    tgt: &Target,
    (at_blk, t, e): (Block, &Target, &Target),
) -> (Option<Target>, bool, bool) {
    if tgt.block != at_blk {
        return (None, false, false);
    }
    let [arg] = tgt.args.as_slice() else {
        return (None, false, true);
    };
    match const_i1(f, *arg) {
        Some(true) => (Some(t.clone()), false, false),
        Some(false) => (Some(e.clone()), true, false),
        None => (None, false, true),
    }
}

// TRLC-LINKS: REQ-TC-602
fn apply_target(dst: &mut Target, rep: &Option<Target>) {
    if let Some(r) = rep {
        *dst = r.clone();
    }
}

// TRLC-LINKS: REQ-TC-602
fn rewrite_term_targets(term: &mut Term, repls: &[Option<Target>]) {
    match term {
        Term::Br(t) => apply_target(t, &repls[0]),
        Term::CondBr(_, t, e) => {
            apply_target(t, &repls[0]);
            apply_target(e, &repls[1]);
        }
        Term::Switch(_, d, cases) => {
            apply_target(d, &repls[0]);
            for ((_, t), rep) in cases.iter_mut().zip(&repls[1..]) {
                apply_target(t, rep);
            }
        }
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-602
/// Threads a single block `b`'s outgoing edges that target `at_blk`.
/// Returns `(jumps_to_else, kept_join)`.
fn thread_block(
    f: &mut Function,
    b: usize,
    (at_blk, t, e): (Block, &Target, &Target),
) -> (bool, bool) {
    let mut jumps_to_e = false;
    let mut kept = false;
    let targets: Vec<Option<Target>> = f.blocks[b]
        .term
        .targets()
        .into_iter()
        .map(|tgt| {
            let (rep, to_e, k) = thread_target(f, tgt, (at_blk, t, e));
            jumps_to_e |= to_e;
            kept |= k;
            rep
        })
        .collect();
    if targets.iter().any(Option::is_some) {
        rewrite_term_targets(&mut f.blocks[b].term, &targets);
    }
    (jumps_to_e, kept)
}

// TRLC-LINKS: REQ-TC-602
fn join_branch(f: &Function, at: usize, ok: Value) -> Option<(Target, Target)> {
    if !f.blocks[at].insts.is_empty() || f.blocks[at].params != [ok] {
        return None;
    }
    match &f.blocks[at].term {
        Term::CondBr(c, t, e) if *c == ok => Some((t.clone(), e.clone())),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-495, REQ-TC-562, REQ-TC-602
/// Threads predecessors of an empty single-parameter join block `at(ok: i1)` whose
/// terminator is `CondBr(ok, t, e)` directly to `t` or `e` when they pass constant `1`/`0`,
/// collecting the predecessor blocks that branch to `e` for WCET guard marking.
fn thread_join(f: &mut Function, at: usize, ok: Value) -> Vec<usize> {
    let Some((t, e)) = join_branch(f, at, ok) else {
        return vec![at];
    };
    let at_blk = Block(at as u32);
    let mut guards = Vec::new();
    let mut kept_any = false;
    for b in 0..f.blocks.len() {
        let (to_e, kept) = thread_block(f, b, (at_blk, &t, &e));
        kept_any |= kept;
        if to_e {
            guards.push(b);
        }
    }
    if kept_any || guards.is_empty() {
        guards.push(at);
    }
    guards
}

// TRLC-LINKS: REQ-TC-495, REQ-TC-562, REQ-TC-602
/// Splits the nest of `s` (module doc); returns the fast copy's [`CountedJam`] descriptor
/// if split, or `None` if its shape or size does not allow it.
pub(crate) fn split(f: &mut Function, s: &Split) -> Option<CountedJam> {
    let mut l = loopcopy::nest_at(f, s.h)?;
    if l.pre != s.at || loopcopy::size(f, &l) > SPLIT_MAX || f.attrs.opt_size {
        return None;
    }
    let c = loopcopy::copy_loop(f, &mut l);
    let (_, p0) = loopcopy::branch_to_copy(f, (&l, &c), s.ok);
    // The copy: every pass into the fused loop.
    let jp = c.blocks[&s.jp];
    f.blocks[jp].term = Term::Br(to(c.blocks[&s.fused]));
    f.blocks[jp].wcet_guard = None;
    f.blocks[c.blocks[&s.fb]].wcet_guard = None;
    // The original: the header straight to the single iteration.
    if let Term::CondBr(_, t, e) = &mut f.blocks[s.h].term {
        *(if s.h_then { t } else { e }) = to(s.pre);
    }
    f.blocks[s.jp].wcet_guard = None;
    f.blocks[s.fb].wcet_guard = None;
    let test_blks = thread_join(f, s.at, s.ok);
    if f.blocks[s.at].wcet_guard.is_none() {
        guard::mark(f, (&test_blks, p0), GuardKind::Disjoint);
    }
    Some(CountedJam {
        h: c.blocks[&s.h],
        j: c.blocks[&s.j],
        jp,
        postj: c.blocks[&s.postj],
        pre: c.blocks[&s.pre],
        post: c.blocks[&s.post],
        k: s.k,
    })
}
