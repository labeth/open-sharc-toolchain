// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Multiplier/ALU pair scheduling of straight-line code (MF-2, design
//! compiler-ideas/slotfill/DESIGN.md part (c)), on virtual registers before allocation, after
//! modulo scheduling and list scheduling ([`crate::sched::pipeline`]).
//!
//! Every run of consecutive simple operations ([`crate::sched::straight_op`]) keeps its
//! order, except that a multiplication or an ALU operation that can share one multifunction
//! instruction with a later operation of the other unit ([`crate::bundle::comps_pair`])
//! pulls that partner up next to it when the partner's operands are ready there
//! ([`crate::sched::straight_deps`], latencies from the target's timing model) and no
//! value would have to be in two operand groups ([`crate::bundle::groups_possible`]). The
//! two become one bundle ([`MI::Multi`]) of virtual registers, as the modulo scheduler's
//! kernel instructions are; their operand groups go into the allocator's preferences
//! ([`crate::bundle::loop_prefs`]), and [`crate::bundle::finalize`] keeps the pairs whose
//! registers fit after allocation and splits the others.
//!
//! Bit identity: the two halves compute what the separate instructions compute (PGR 3-33),
//! and an operation moves only past operations it does not depend on, so every value flows
//! from the same producer to the same consumer.

use crate::bundle;
use crate::mir::{MFunc, Reg, MI};
use std::cell::Cell;
use std::collections::BTreeSet;

thread_local! {
    pub(crate) static ON: Cell<bool> = const { Cell::new(false) };
    /// Pairs (in their virtual-register form) an allocation of this function could not give
    /// their operand groups ([`feedback`]): not formed again.
    static BANNED: std::cell::RefCell<Vec<Vec<MI>>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// How many operations of a run a partner may be pulled up past: further would lengthen its
/// result's life (register pressure) for a single cycle.
const WINDOW: usize = 24;

// TRLC-LINKS: REQ-TC-341
/// Runs `f` with pair scheduling on or off (off by default: crate::lib allocates a function
/// both ways when it has candidate pairs and keeps the faster result).
pub fn with_pairing<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = ON.with(|c| c.replace(on));
    BANNED.with(|b| b.borrow_mut().clear());
    let r = f();
    BANNED.with(|b| b.borrow_mut().clear());
    ON.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-341, REQ-TC-557
/// Runs `f` with pair scheduling on or off, the bans of [`feedback`] kept (crate::slptrial
/// finishes a probe under the setting it was stopped in).
pub fn with_on<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = ON.with(|c| c.replace(on));
    let r = f();
    ON.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-342
/// After allocating `post` from `pre` (the function as [`run`] left it): bans the pairs whose
/// registers do not fit their operand groups (bundle::realize), so the next [`run`] leaves
/// them out; returns how many it banned. The allocator keeps the order of the bundles, so the
/// k-th pair of `pre` is the k-th pair of `post`.
pub fn feedback(pre: &MFunc, post: &MFunc) -> usize {
    let pairs = |mf: &MFunc| -> Vec<Vec<MI>> {
        mf.insts
            .iter()
            .filter_map(|m| match m {
                MI::Multi(v) if is_pair(v) => Some(v.clone()),
                _ => None,
            })
            .collect()
    };
    let (a, b) = (pairs(pre), pairs(post));
    if a.len() != b.len() {
        return 0;
    }
    let split: Vec<Vec<MI>> = a
        .into_iter()
        .zip(b)
        .filter(|(_, q)| bundle::realize(post, q).is_none())
        .map(|(p, _)| p)
        .collect();
    let n = split.len();
    BANNED.with(|b| {
        let mut b = b.borrow_mut();
        for p in split {
            if !b.contains(&p) {
                b.push(p);
            }
        }
    });
    n
}

// TRLC-LINKS: REQ-TC-341, REQ-TC-342
/// How many multiplier/ALU pairs of an allocated function fit their operand groups
/// (bundle::realize keeps them).
pub fn realized(mf: &MFunc) -> usize {
    let fits = |v: &Vec<MI>| is_pair(v) && bundle::realize(mf, v).is_some();
    mf.insts
        .iter()
        .filter(|m| matches!(m, MI::Multi(v) if fits(v)))
        .count()
}

// TRLC-LINKS: REQ-TC-342
/// Whether the pair `x`, `y` was banned ([`feedback`]).
fn banned(x: &MI, y: &MI) -> bool {
    BANNED.with(|b| b.borrow().contains(&vec![x.clone(), y.clone()]))
}

// TRLC-LINKS: REQ-TC-341
/// Whether [`with_pairing`] is on.
pub fn pairing_on() -> bool {
    ON.with(Cell::get)
}

// TRLC-LINKS: REQ-TC-341
/// Whether `mf` has a multiplication and an ALU operation that could share an instruction in
/// one straight-line run (the pair schedule can differ from program order). ADSP-2146x only
/// ([`for_target`]).
pub fn has_candidates(mf: &MFunc) -> bool {
    for_target() && runs(&mf.insts).any(|(k, n)| units_present(&mf.insts[k..k + n]))
}

// TRLC-LINKS: REQ-TC-341, REQ-TC-502
/// Whether pairs are scheduled for the target in effect: the ADSP-2146x, and SHARC+ while its
/// post-allocation scheduler (crate::postsched) places them by latency. Without it the pairs
/// measured slower on SHARC+ (they undo the list schedule's spacing of two-cycle results;
/// ADR-TC-MFPAIR-DEFAULT, ADR-TC-SHARCPLUS-POSTSCHED).
pub fn for_target() -> bool {
    !crate::target::cpu().has_dp() || plus_pairs()
}

// TRLC-LINKS: REQ-TC-502
/// SHARC+: pairs are scheduled when the post-allocation scheduler (crate::postsched) places
/// them by latency; `SHARC_CC_MFPAIR_PLUS=0` turns that off (measurements).
fn plus_pairs() -> bool {
    static OFF: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let off = *OFF.get_or_init(|| std::env::var("SHARC_CC_MFPAIR_PLUS").as_deref() == Ok("0"));
    !off && crate::postsched::enabled()
}

// TRLC-LINKS: REQ-TC-341, REQ-TC-342
/// Pairs the straight-line runs of `mf` when [`with_pairing`] is on (not for size) and adds
/// the operand groups of the pairs to `mf.prefs`; returns how many pairs it formed. Pairs
/// whose operands cannot get their groups ([`misfits`]) are not formed: the
/// runs are scheduled again without them.
pub fn run(mf: &mut MFunc) -> usize {
    if !pairing_on() || mf.opt_size || !for_target() {
        return 0;
    }
    let orig = mf.insts.clone();
    let prefs0 = mf.prefs.clone();
    let mut banned: BTreeSet<usize> = BTreeSet::new();
    let mut n = 0;
    for round in 0..=ADMIT_ROUNDS {
        let xs;
        (n, xs) = schedule_with_prefs(mf, (&orig, &prefs0), &banned);
        let bad = misfits(mf);
        if bad.is_empty() {
            break;
        }
        if round == ADMIT_ROUNDS {
            n -= bad.len();
            unpair(mf, &bad);
            mf.prefs = prefs0;
            set_prefs(mf);
            break;
        }
        banned.extend(bad.iter().filter_map(|i| xs[*i]));
    }
    trace(mf, n, banned.len());
    n
}

// TRLC-LINKS: REQ-TC-341, REQ-TC-342
/// One admission round of [`run`]: `mf` scheduled from `orig` without the pairs `banned`
/// names, its preferences `prefs0` plus the pairs' groups; the number of pairs and, per
/// instruction, the `orig` index of a pair's first operation.
fn schedule_with_prefs(
    mf: &mut MFunc,
    (orig, prefs0): (&[MI], &std::collections::BTreeMap<u32, u16>),
    banned: &BTreeSet<usize>,
) -> (usize, Vec<Option<usize>>) {
    let (insts, xs) = schedule(mf, orig, banned);
    mf.insts = insts;
    mf.prefs = prefs0.clone();
    (set_prefs(mf), xs)
}

// TRLC-LINKS: REQ-TC-341
/// `SHARC_CC_MFPAIR_TRACE`: the pairs of `mf` scheduled and left out.
fn trace(mf: &MFunc, n: usize, left_out: usize) {
    if std::env::var_os("SHARC_CC_MFPAIR_TRACE").is_some() {
        eprintln!(
            "mfpair {}: {n} pairs scheduled, {left_out} left out",
            mf.name
        );
    }
}

/// How often the runs are scheduled again without the pairs the allocator cannot serve.
const ADMIT_ROUNDS: usize = 6;

// TRLC-LINKS: REQ-TC-341
/// The paired schedule of `orig` without pairing the operations of `banned` (indices into
/// `orig`), and for each new instruction the `orig` index of a pair's first operation.
fn schedule(mf: &MFunc, orig: &[MI], banned: &BTreeSet<usize>) -> (Vec<MI>, Vec<Option<usize>>) {
    let mut out: Vec<(MI, Option<usize>)> = Vec::with_capacity(orig.len());
    let mut at = 0;
    let runs: Vec<_> = runs(orig).filter(|r| !plus_kernel(orig, r.0)).collect();
    for (k, n) in runs {
        out.extend(orig[at..k].iter().map(|m| (m.clone(), None)));
        out.extend(
            schedule_run(mf, &orig[k..k + n], &|x| banned.contains(&(k + x)))
                .into_iter()
                .map(|(m, x)| (m, x.map(|x| k + x))),
        );
        at = k + n;
    }
    out.extend(orig[at..].iter().map(|m| (m.clone(), None)));
    out.into_iter().unzip()
}

/// Lightweight classification of an instruction for [`in_bundled_loop`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum KernelTok {
    Do(u32),
    LoopEnd(u32),
    Multi,
    Other,
}

// TRLC-LINKS: REQ-TC-502
/// Whether `toks[k]` lies in a DO loop body holding at least one bundle (`KernelTok::Multi`).
pub(crate) fn in_bundled_loop(toks: &[KernelTok], k: usize) -> bool {
    let Some(d) = toks[..k]
        .iter()
        .rposition(|t| matches!(t, KernelTok::Do(_) | KernelTok::LoopEnd(_)))
    else {
        return false;
    };
    let KernelTok::Do(end) = toks[d] else {
        return false;
    };
    toks[d + 1..]
        .iter()
        .take_while(|t| **t != KernelTok::LoopEnd(end))
        .any(|t| *t == KernelTok::Multi)
}

// TRLC-LINKS: REQ-TC-502
/// SHARC+: whether `insts[k]` lies in a modulo-scheduled loop kernel (a DO body holding the
/// scheduler's bundles), whose spacing covers the two-cycle latencies: pulling an operation
/// up there would undo it.
pub(crate) fn plus_kernel(insts: &[MI], k: usize) -> bool {
    if !crate::target::cpu().has_dp() {
        return false;
    }
    let toks: Vec<KernelTok> = insts
        .iter()
        .map(|m| match m {
            MI::Do(_, end) => KernelTok::Do(*end),
            MI::LoopEnd(end) => KernelTok::LoopEnd(*end),
            MI::Multi(_) => KernelTok::Multi,
            _ => KernelTok::Other,
        })
        .collect();
    in_bundled_loop(&toks, k)
}

// TRLC-LINKS: REQ-TC-341
/// One run: paired if it has both units, else as it is.
pub(crate) fn schedule_run(
    mf: &MFunc,
    run: &[MI],
    banned: &dyn Fn(usize) -> bool,
) -> Vec<(MI, Option<usize>)> {
    if !units_present(run) {
        return run.iter().map(|m| (m.clone(), None)).collect();
    }
    RunSched::new(mf, run, banned).pair()
}

// TRLC-LINKS: REQ-TC-342
/// Splits the pairs at the instruction indices `bad` into their two operations.
fn unpair(mf: &mut MFunc, bad: &BTreeSet<usize>) {
    let old = std::mem::take(&mut mf.insts);
    for (i, mi) in old.into_iter().enumerate() {
        match mi {
            MI::Multi(v) if bad.contains(&i) => mf.insts.extend(v),
            m => mf.insts.push(m),
        }
    }
}

// TRLC-LINKS: REQ-TC-342
/// The pairs (instruction indices) whose operands cannot get their groups under the
/// preferences the scheduled pairs leave (a value both units want, or one in both groups of
/// a unit, bundle::masks_fit).
fn misfits(mf: &MFunc) -> BTreeSet<usize> {
    let mask = |r: Reg| match r {
        Reg::V(v) => mf.prefs.get(&v).copied().unwrap_or(0xFFFF),
        _ => 0xFFFF,
    };
    (0..mf.insts.len())
        .filter(|i| match &mf.insts[*i] {
            MI::Multi(v) if is_pair(v) => !bundle::masks_fit(&v.iter().collect::<Vec<_>>(), &mask),
            _ => false,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-341
/// The straight-line runs of `insts` of at least two operations: (start, length). A run
/// ends before an operation that reads the flags (a conditional computation or move): inside
/// a run the flags are then never read, so the writers of one flag group need keep only the
/// last one last (crate::sched::straight_deps), and a reader stays after the writer it tests.
fn runs(insts: &[MI]) -> impl Iterator<Item = (usize, usize)> + '_ {
    let mut k = 0;
    std::iter::from_fn(move || {
        while k < insts.len() {
            let n = insts[k..]
                .iter()
                .take_while(|mi| crate::sched::straight_op(mi) && !crate::sched::reads_flags(mi))
                .count();
            let start = k;
            k += n.max(1);
            if n >= 2 {
                return Some((start, n));
            }
        }
        None
    })
}

// TRLC-LINKS: REQ-TC-341
/// Whether `ops` holds a multiplication and an ALU operation that pair.
fn units_present(ops: &[MI]) -> bool {
    let (mut mul, mut alu) = (false, false);
    for o in ops {
        match bundle::pair_unit(o) {
            Some(true) => alu = true,
            Some(false) => mul = true,
            None => {}
        }
    }
    mul && alu
}

/// The pair schedule of one run: its operations, their predecessors with latencies, the
/// instruction each placed operation issues in, and the operations not to pair.
struct RunSched<'a> {
    ops: &'a [MI],
    preds: Vec<Vec<(usize, i32)>>,
    slot: Vec<Option<usize>>,
    banned: &'a dyn Fn(usize) -> bool,
}

impl<'a> RunSched<'a> {
    // TRLC-LINKS: REQ-TC-341
    fn new(mf: &MFunc, ops: &'a [MI], banned: &'a dyn Fn(usize) -> bool) -> Self {
        let mut preds = vec![Vec::new(); ops.len()];
        // Only computations move, so how many words an access moves makes no difference.
        for (f, t, l) in crate::sched::straight_deps(mf, (ops, false)) {
            preds[t].push((f, l));
        }
        RunSched {
            ops,
            preds,
            slot: vec![None; ops.len()],
            banned,
        }
    }

    // TRLC-LINKS: REQ-TC-341
    /// The run in program order with each pairable operation's first ready partner within
    /// [`WINDOW`] pulled up into one bundle with it (at most [`pair_budget`] pairs, none for
    /// a banned operation), and for each instruction the index of a pair's first operation.
    fn pair(mut self) -> Vec<(MI, Option<usize>)> {
        let ops = self.ops;
        let mut out: Vec<(MI, Option<usize>)> = Vec::with_capacity(ops.len());
        let mut budget = pair_budget(ops);
        for x in 0..ops.len() {
            if self.slot[x].is_some() {
                continue;
            }
            let s = out.len();
            self.slot[x] = Some(s);
            match self.partner(x, s).filter(|_| budget > 0) {
                Some(y) => {
                    budget -= 1;
                    self.slot[y] = Some(s);
                    out.push((MI::Multi(vec![ops[x].clone(), ops[y].clone()]), Some(x)));
                }
                None => out.push((ops[x].clone(), None)),
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-341
    /// The first operation after `x` (issued in instruction `s`) within [`WINDOW`] that pairs
    /// with it and is ready there.
    fn partner(&self, x: usize, s: usize) -> Option<usize> {
        if bundle::pair_unit(&self.ops[x]).is_none() || (self.banned)(x) {
            return None;
        }
        let end = self.ops.len().min(x + 1 + WINDOW);
        (x + 1..end).find(|&y| self.slot[y].is_none() && self.fits(x, y) && self.ready(y, s))
    }

    // TRLC-LINKS: REQ-TC-341
    /// `x` and `y` pair and were not banned as a pair ([`feedback`]).
    fn fits(&self, x: usize, y: usize) -> bool {
        let (a, b) = (&self.ops[x], &self.ops[y]);
        pairs_with(a, b) && !banned(a, b)
    }

    // TRLC-LINKS: REQ-TC-341
    /// Whether `y` may issue in instruction `s`: each predecessor is placed in an earlier
    /// instruction, early enough for its latency (so `y` never depends on the operation
    /// issued in `s`).
    fn ready(&self, y: usize, s: usize) -> bool {
        self.preds[y]
            .iter()
            .all(|&(p, l)| pred_ready(self.slot[p], l, s))
    }
}

// TRLC-LINKS: REQ-TC-341
/// Whether a predecessor placed in `pred_slot` with latency `lat` has completed by issue
/// slot `issue_slot` (at least one slot earlier, and full latency covered).
pub(crate) fn pred_ready(pred_slot: Option<usize>, lat: i32, issue_slot: usize) -> bool {
    pred_slot.is_some_and(|ps| ps.saturating_add(lat.max(1) as usize) <= issue_slot)
}

// TRLC-LINKS: REQ-TC-341
/// Pair budget for a run with `hosts` packable computations and `moves` memory accesses.
pub(crate) fn budget_for(hosts: usize, moves: usize) -> usize {
    hosts.saturating_sub(moves.saturating_add(1))
}

// TRLC-LINKS: REQ-TC-341
/// How many pairs a run may form: a pair leaves one computation fewer for the packer to put
/// a data move into, so it saves an instruction only while the computations that remain
/// outnumber the run's memory accesses (DESIGN C.3: no pair when moves > hosts - 1).
pub(crate) fn pair_budget(ops: &[MI]) -> usize {
    let hosts = ops.iter().filter(|m| bundle::packable_comp(m)).count();
    let moves = ops
        .iter()
        .filter(|m| matches!(m, MI::Ld(..) | MI::St(..) | MI::LdC(..) | MI::StC(..)))
        .count();
    budget_for(hosts, moves)
}

// TRLC-LINKS: REQ-TC-341, REQ-TC-342
/// `a` and `b` form a multiplier/ALU multifunction computation whose operands can get
/// registers (not a dual add/subtract: its status differs from the separate operations').
pub(crate) fn pairs_with(a: &MI, b: &MI) -> bool {
    let encodable = bundle::comps_pair(a, b) && !bundle::dual_add_sub(a, b);
    encodable && bundle::groups_possible(a, b)
}

// TRLC-LINKS: REQ-TC-342
/// Narrows `mf.prefs` to the operand groups of the scheduled pairs (bundle::loop_prefs over all
/// of them, so a value multiplied by several coefficients goes to one group and they to the
/// other); returns the number of pairs.
fn set_prefs(mf: &mut MFunc) -> usize {
    let bundles: Vec<Vec<&MI>> = mf
        .insts
        .iter()
        .filter_map(|m| match m {
            MI::Multi(v) if is_pair(v) => Some(v.iter().collect()),
            _ => None,
        })
        .collect();
    let count = bundles.len();
    let prefs = bundle::loop_prefs(&bundles);
    for (r, mask) in prefs {
        let Reg::V(v) = r else { continue };
        let p = mf.prefs.entry(v).or_insert(0xFFFF);
        if *p & mask != 0 {
            *p &= mask;
        }
    }
    count
}

// TRLC-LINKS: REQ-TC-342
/// A bundle of exactly a multiplication and an ALU operation.
pub(crate) fn is_pair(v: &[MI]) -> bool {
    matches!(v, [a, b] if bundle::pair_unit(a).is_some() && bundle::pair_unit(b).is_some())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Comp, Op2};

    fn op(o: Op2, (d, a, b): (u32, u32, u32)) -> MI {
        MI::Comp(None, Comp::Op2(o, Reg::V(d), Reg::V(a), Reg::V(b)))
    }

    fn func(insts: Vec<MI>) -> MFunc {
        let mut mf = MFunc {
            name: "f".into(),
            insts,
            ..Default::default()
        };
        mf.vclass = vec![crate::mir::Class::R; 64];
        mf
    }

    // TRLC-LINKS: REQ-TC-341
    /// A later independent subtraction joins a multiplication; a dependent addition does
    /// not.
    #[test]
    fn independent_partner_is_pulled_up() {
        let mut mf = func(vec![
            op(Op2::FMul, (10, 1, 2)),
            op(Op2::FAdd, (11, 10, 3)),
            op(Op2::FSub, (12, 4, 5)),
            // The run's last ALU flag writer stays last.
            op(Op2::FAdd, (13, 12, 11)),
        ]);
        assert_eq!(with_pairing(true, || run(&mut mf)), 1);
        let want = MI::Multi(vec![op(Op2::FMul, (10, 1, 2)), op(Op2::FSub, (12, 4, 5))]);
        assert_eq!(mf.insts[..2], [want, op(Op2::FAdd, (11, 10, 3))]);
        assert_eq!(
            (mf.prefs.get(&4), mf.prefs.get(&5)),
            (Some(&0x0F00), Some(&0xF000))
        );
    }

    // TRLC-LINKS: REQ-TC-341
    /// Off (the default), or a value in both units' operands: no pair.
    #[test]
    fn no_pair_when_off_or_groups_clash() {
        let insts = vec![op(Op2::FMul, (10, 1, 2)), op(Op2::FAdd, (11, 1, 3))];
        let mut mf = func(insts.clone());
        assert_eq!(run(&mut mf), 0);
        assert_eq!(mf.insts, insts);
        assert_eq!(with_pairing(true, || run(&mut mf)), 0);
        assert_eq!(mf.insts, insts);
    }
}
