// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Loop bounds for timing analysis: the `.wcet.loops` section (agreed with sharc-wcet).
//! Each entry is three 32-bit words: the loop's header address (an ABS32 relocation), the
//! maximum and the minimum number of iterations of its body.
//!
//! The header is the first instruction of the body for a hardware loop (the DO
//! instruction's address + 1) and the target of the back edge for a branch loop.
//!
//! Sources:
//! * `#pragma loop_count(max)` / `(min, max)` / `(min, max, modulo)`: the frontend puts
//!   the bound on the loop's header block (sir `BlockData::loop_count`). The passes carry it:
//!   copies of a loop (versioning, inlining) keep it, and a fully unrolled loop loses it
//!   with its blocks. Instruction selection turns it into a marker ([`crate::mir::WCET_LOOP`])
//!   after the header label. The modulo scheduler keeps the marker in its kernel and in its
//!   fallback loop, and the entry goes to the innermost loop around the marker.
//!   For a hardware loop whose count is a constant, the constant is exact and replaces the
//!   pragma's numbers. A hardware loop with a register count reports minimum 0, because the
//!   pipelined kernel runs stages - 1 fewer times than the source loop.
//! * With `-fwcet-info`: every hardware loop with a constant count (max = min = count), so
//!   the bounds the compiler found itself are recorded too.
//!
//! Without a pragma and without `-fwcet-info` nothing is emitted, so the output is unchanged.

use crate::mir::{label, Comp, Imm, MFunc, Op2, Reg, MI};
use std::collections::BTreeMap;

/// A loop of the final machine code: instruction range (first, last) and its kind.
#[derive(Clone, Copy, Debug)]
enum Kind {
    /// A hardware loop: the index of its DO instruction.
    Do(usize),
    /// A branch loop: the label its back edge jumps to.
    Branch(u32),
}

/// Records in `known` the value `v` of `d`, or forgets `d` when `v` is unknown.
// TRLC-LINKS: REQ-TC-223
fn set_known(known: &mut BTreeMap<Reg, u32>, d: Reg, v: Option<u32>) {
    match v {
        Some(v) => {
            known.insert(d, v);
        }
        None => {
            known.remove(&d);
        }
    }
}

/// The result of an addition or a subtraction of two known values.
// TRLC-LINKS: REQ-TC-223
fn add_sub(op: Op2, x: Option<u32>, y: Option<u32>) -> Option<u32> {
    match (x, y) {
        (Some(x), Some(y)) => Some(if op == Op2::Add {
            x.wrapping_add(y)
        } else {
            x.wrapping_sub(y)
        }),
        _ => None,
    }
}

/// Updates the known register values of `known` past one straight-line instruction.
// TRLC-LINKS: REQ-TC-223
fn track(known: &mut BTreeMap<Reg, u32>, mi: &MI) {
    match mi {
        MI::Li(r, Imm::Num(n)) => {
            known.insert(*r, *n);
        }
        MI::Mov(None, d, s) => {
            let v = known.get(s).copied();
            set_known(known, *d, v);
        }
        MI::Comp(None, Comp::Op2(op @ (Op2::Add | Op2::Sub), d, a, b)) => {
            let v = add_sub(*op, known.get(a).copied(), known.get(b).copied());
            set_known(known, *d, v);
        }
        MI::Call(_) | MI::CallInd(_) | MI::Raw(_) => known.clear(),
        _ => {
            for d in mi.defs_uses().0 {
                known.remove(&d);
            }
        }
    }
}

/// The constant loop count of the DO at `k`: its count register evaluated over the
/// straight-line code since the last label (immediate loads, moves, additions and
/// subtractions; conditional jumps fall through, so their values hold; calls and anything
/// else that writes a register forget it).
// TRLC-LINKS: REQ-TC-223
fn const_count(insts: &[MI], k: usize) -> Option<u32> {
    let MI::Do(c, _) = &insts[k] else {
        return None;
    };
    let start = insts[..k]
        .iter()
        .rposition(|m| matches!(m, MI::Label(_)))
        .map_or(0, |p| p + 1);
    let mut known: BTreeMap<Reg, u32> = BTreeMap::new();
    for mi in &insts[start..k] {
        track(&mut known, mi);
    }
    known.get(c).copied()
}

/// One `.wcet.loops` entry: header label, max, min.
pub type Entry = (String, u32, u32);

/// A loop of the final code: first and last instruction index and its kind.
type Loop = (usize, usize, Kind);

/// The last instruction of the body of the DO at `k` with end label `l`.
/// After peep::finish_loops the end label precedes the body's last instruction (DO ...
/// UNTIL names it); before, a LoopEnd pseudo follows it.
// TRLC-LINKS: REQ-TC-223
fn do_end(insts: &[MI], k: usize, l: &u32) -> Option<usize> {
    insts[k + 1..]
        .iter()
        .enumerate()
        .find_map(|(j, m)| match m {
            MI::LoopEnd(x) if x == l => Some(k + 1 + j),
            MI::Label(x) if x == l => insts[k + 2 + j..]
                .iter()
                .position(|m| !matches!(m, MI::Label(_) | MI::Loc(..)))
                .map(|p| k + 2 + j + p),
            _ => None,
        })
}

/// The loop instruction `k` closes or opens: a DO with its body, or a backward jump to
/// a label (`label_at`: label to instruction index).
// TRLC-LINKS: REQ-TC-223
fn loop_of(insts: &[MI], k: usize, label_at: &BTreeMap<u32, usize>) -> Option<Loop> {
    match &insts[k] {
        MI::Do(_, l) => do_end(insts, k, l).map(|e| (k + 1, e, Kind::Do(k))),
        MI::Jump(_, l, _) => label_at
            .get(l)
            .filter(|&&t| t <= k)
            .map(|&t| (t, k, Kind::Branch(*l))),
        _ => None,
    }
}

/// The loops of the code, in the order of their DO or back-edge instruction.
// TRLC-LINKS: REQ-TC-223
fn find_loops(insts: &[MI]) -> Vec<Loop> {
    let mut label_at: BTreeMap<u32, usize> = BTreeMap::new();
    for (k, mi) in insts.iter().enumerate() {
        if let MI::Label(l) = mi {
            label_at.insert(*l, k);
        }
    }
    (0..insts.len())
        .filter_map(|k| loop_of(insts, k, &label_at))
        .collect()
}

/// The index of the innermost loop of `loops` around instruction `k`.
// TRLC-LINKS: REQ-TC-223
fn innermost(loops: &[Loop], k: usize) -> Option<usize> {
    loops
        .iter()
        .enumerate()
        .filter(|(_, (a, b, _))| *a <= k && k <= *b)
        .min_by_key(|(_, (a, b, _))| b - a)
        .map(|(n, _)| n)
}

/// The pragma bounds (max, min) of the loops, by loop index.
/// Each marker belongs to the innermost loop around it. The loop transformations copy
/// it into every copy of the loop (SIMD, pipelined kernel, fallback) and never into
/// straight-line code, and instruction selection emits it only for blocks still in a
/// cycle, so no marker sits in an enclosing loop instead of its own.
// TRLC-LINKS: REQ-TC-223
fn marker_bounds(insts: &[MI], loops: &[Loop]) -> BTreeMap<usize, (u32, u32)> {
    let mut bound: BTreeMap<usize, (u32, u32)> = BTreeMap::new();
    for (k, mi) in insts.iter().enumerate() {
        let Some((_, max, min)) = mi.wcet_loop() else {
            continue;
        };
        if let Some(n) = innermost(loops, k) {
            let e = bound.entry(n).or_insert((max, min));
            e.0 = e.0.max(max);
            e.1 = e.1.min(min);
        }
    }
    bound
}

/// The function and whether every constant-count hardware loop is reported (`-fwcet-info`).
struct Ctx<'a> {
    f: &'a MFunc,
    self_bounded: bool,
}

/// The (max, min) of a hardware loop with constant count `count` and pragma bounds `b`.
// TRLC-LINKS: REQ-TC-223
fn do_bounds(count: Option<u32>, b: Option<(u32, u32)>, self_bounded: bool) -> Option<(u32, u32)> {
    match (count, b) {
        (Some(c), _) if b.is_some() || self_bounded => Some((c, c)),
        (None, Some((max, _))) => Some((max, 0)),
        _ => None,
    }
}

/// The (max, min) to report for a loop of kind `kind` with pragma bounds `b`, if any.
// TRLC-LINKS: REQ-TC-223
fn bounds_of(cx: &Ctx, kind: Kind, b: Option<(u32, u32)>) -> Option<(u32, u32)> {
    match kind {
        Kind::Do(k) => do_bounds(const_count(&cx.f.insts, k), b, cx.self_bounded),
        Kind::Branch(_) => b,
    }
}

/// The header label of a loop; for a hardware loop a new label after its DO, recorded in
/// `do_labels`.
// TRLC-LINKS: REQ-TC-223
fn header(f: &MFunc, kind: Kind, do_labels: &mut BTreeMap<usize, String>) -> String {
    match kind {
        Kind::Do(k) => {
            let l = format!(".Lwcet_{}_{}", f.name, k);
            do_labels.insert(k, l.clone());
            l
        }
        Kind::Branch(l) => label(&f.name, l),
    }
}

/// The `.wcet.loops` entries of a function (header label, max, min), in code order, and
/// the labels to emit right after DO instructions (by instruction index).
// TRLC-LINKS: REQ-TC-223
pub fn loops(f: &MFunc, self_bounded: bool) -> (Vec<Entry>, BTreeMap<usize, String>) {
    let insts = &f.insts;
    let has_marker = insts.iter().any(|m| m.wcet_loop().is_some());
    if !has_marker && !self_bounded {
        return (Vec::new(), BTreeMap::new());
    }
    let loops = find_loops(insts);
    let bound = marker_bounds(insts, &loops);
    let cx = Ctx { f, self_bounded };
    let mut out = Vec::new();
    let mut do_labels = BTreeMap::new();
    for (n, (_, _, kind)) in loops.iter().enumerate() {
        let Some((max, min)) = bounds_of(&cx, *kind, bound.get(&n).copied()) else {
            continue;
        };
        out.push((header(f, *kind, &mut do_labels), max, min));
    }
    (out, do_labels)
}

/// One `.wcet.guards` record (sharc-wcet README "Guards"): its four words as assembly operands.
pub type GuardRec = [String; 4];

// TRLC-LINKS: REQ-TC-160
/// Whether `mi` jumps (alone or in a bundle) to label `l`: (conditional, delayed).
fn jump_to(mi: &MI, l: u32) -> Option<(bool, bool)> {
    match mi {
        MI::Jump(c, x, db) if *x == l => Some((c.is_some(), *db)),
        MI::Multi(v) => v.iter().find_map(|m| jump_to(m, l)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-160
/// Whether `mi` emits no instruction.
fn pseudo(mi: &MI) -> bool {
    matches!(mi, MI::Label(_) | MI::Loc(..) | MI::Use(_) | MI::Def(_))
}

// TRLC-LINKS: REQ-TC-160
/// Whether control never falls through `mi`: a label (entered from elsewhere too), a plain
/// jump or a return.
fn run_break(mi: &MI) -> bool {
    match mi {
        MI::Label(_) | MI::Jump(None, ..) | MI::JumpInd(..) | MI::Ret | MI::Rti => true,
        MI::Multi(v) => v.iter().any(run_break),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-160
/// The start of the run of code that falls through to instruction `k`: after the last label,
/// plain jump or return (so the comparisons deciding the branches at `k` lie inside).
fn run_start(insts: &[MI], k: usize) -> usize {
    insts[..k].iter().rposition(run_break).map_or(0, |p| p + 1)
}

// TRLC-LINKS: REQ-TC-160
/// The index after the `n` instructions (labels and markers apart) that follow `k`.
fn after_real(insts: &[MI], k: usize, n: usize) -> usize {
    let mut j = k + 1;
    let mut left = n;
    while left > 0 && j < insts.len() {
        left -= usize::from(!pseudo(&insts[j]));
        j += 1;
    }
    j
}

// TRLC-LINKS: REQ-TC-160
/// Per jump to label `l`: the run it ends, with its delay slots.
fn jump_runs(insts: &[MI], l: u32) -> Vec<(usize, usize)> {
    let delayed = |k: usize| jump_to(&insts[k], l).map(|(_, db)| if db { 2 } else { 0 });
    (0..insts.len())
        .filter_map(|k| Some((run_start(insts, k), after_real(insts, k, delayed(k)?))))
        .collect()
}

// TRLC-LINKS: REQ-TC-160
/// The run before index `p` unless it ends in a plain jump (one that does not fall into `p`
/// has no edge into it, so the range is harmless either way).
fn fall_run(insts: &[MI], p: usize) -> Option<(usize, usize)> {
    let q = (0..p).rev().find(|k| !pseudo(&insts[*k]))?;
    let plain = matches!(insts[q], MI::Jump(None, _, false));
    (!plain).then(|| (run_start(insts, q), p))
}

// TRLC-LINKS: REQ-TC-160
/// `ranges` without empty ones (no instruction in `insts`), overlapping ones joined, sorted.
fn merged(insts: &[MI], mut ranges: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    ranges.retain(|(a, b)| insts[*a..*b].iter().any(|m| !pseudo(m)));
    ranges.sort();
    let mut out: Vec<(usize, usize)> = Vec::new();
    for (a, b) in ranges {
        match out.last_mut() {
            Some(m) if a <= m.1 => m.1 = m.1.max(b),
            _ => out.push((a, b)),
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-160
/// The test blocks of the guard whose fallback has label `l` at index `p`: per jump to `l`
/// the run it ends with its delay slots, and the run before the label. Every edge into the
/// fallback is a failed test (`MFunc::guards`), so a range may hold more than the tests.
fn test_blocks(insts: &[MI], (l, p): (u32, usize)) -> Vec<(usize, usize)> {
    let mut runs = jump_runs(insts, l);
    runs.extend(fall_run(insts, p));
    merged(insts, runs)
}

// TRLC-LINKS: REQ-TC-160, REQ-TC-496
/// The labels of the versioning guards' fallbacks (`MFunc::guards`): kept by the passes
/// that drop unreferenced labels, so a fallback entered only by falling through from its
/// last test (the loop copies of a split jam, sir jamsplit) still gets its record.
pub fn fallback_labels(f: &MFunc) -> impl Iterator<Item = u32> + '_ {
    f.guards.iter().map(|g| g.0)
}

// TRLC-LINKS: REQ-TC-160
/// The `.wcet.guards` records of `f` and the labels they need, by the instruction index
/// they go before: per guard (ids from 1 in code order of the fallbacks) its fallback (the
/// fallback block's label) and its test blocks ([`test_blocks`]). A fallback whose label is
/// gone, or that nothing enters any more, has no record; `SHARC_CC_WCET_GUARDS=0` emits none.
pub fn guards(f: &MFunc) -> (Vec<GuardRec>, BTreeMap<usize, Vec<String>>) {
    // `SHARC_CC_WCET_GUARDS=0`: no section (to measure what the records change).
    if std::env::var_os("SHARC_CC_WCET_GUARDS").is_some_and(|v| v == "0") {
        return (Vec::new(), BTreeMap::new());
    }
    let mut fbs: Vec<(usize, u32, u32)> = f
        .guards
        .iter()
        .filter_map(|&(l, kind)| {
            let p = f
                .insts
                .iter()
                .position(|m| matches!(m, MI::Label(x) if *x == l))?;
            Some((p, l, kind))
        })
        .collect();
    fbs.sort();
    let mut recs: Vec<GuardRec> = Vec::new();
    let mut at: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let mut id = 0;
    for (p, l, kind) in fbs {
        let tests = test_blocks(&f.insts, (l, p));
        if tests.is_empty() {
            continue;
        }
        id += 1;
        recs.push([
            label(&f.name, l),
            "0".into(),
            id.to_string(),
            kind.to_string(),
        ]);
        for (n, (a, b)) in tests.into_iter().enumerate() {
            let (la, lb) = (
                format!(".Lwg_{}_{}_{}", f.name, id, n),
                format!(".Lwge_{}_{}_{}", f.name, id, n),
            );
            at.entry(a).or_default().push(la.clone());
            at.entry(b).or_default().push(lb.clone());
            recs.push([la, lb, format!("{:#x}", id | 1 << 24), kind.to_string()]);
        }
    }
    (recs, at)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Comp, Op1};

    fn inc(r: u8) -> MI {
        MI::Comp(None, Comp::Op1(Op1::Inc, Reg::R(r), Reg::R(r)))
    }

    fn func(insts: Vec<MI>, guards: Vec<(u32, u32)>) -> MFunc {
        MFunc {
            name: "g".into(),
            insts,
            guards,
            ..Default::default()
        }
    }

    /// Run A ends in `IF LT JUMP fb (DB)` with its two delay slots; run B (after label 3, a
    /// conditional jump elsewhere inside) falls into fb; label 9 is gone.
    fn two_runs() -> MFunc {
        func(
            vec![
                inc(0),
                MI::Jump(Some(Cc::Lt), 7, true),
                inc(1),
                inc(2),
                MI::Label(3),
                inc(3),
                MI::Jump(Some(Cc::Eq), 4, false),
                inc(4),
                MI::Label(7),
                inc(5),
                MI::Label(4),
                MI::Ret,
            ],
            vec![(7, 2), (9, 2)],
        )
    }

    // TRLC-LINKS: REQ-TC-160
    #[test]
    fn one_guard_with_a_fallback_and_its_test_records() {
        let (recs, _) = guards(&two_runs());
        assert_eq!(recs.len(), 3, "{recs:?}");
        assert_eq!(recs[0].join(" "), ".Lg_7 0 1 2");
        assert_eq!(recs[1][2], "0x1000001");
    }

    // TRLC-LINKS: REQ-TC-160
    #[test]
    fn test_blocks_are_the_runs_into_the_fallback() {
        let (_, at) = guards(&two_runs());
        let want: Vec<(usize, &str)> = vec![
            (0, ".Lwg_g_1_0"),
            (4, ".Lwge_g_1_0"),
            (5, ".Lwg_g_1_1"),
            (8, ".Lwge_g_1_1"),
        ];
        let got: Vec<(usize, &str)> = at
            .iter()
            .flat_map(|(k, ls)| ls.iter().map(move |l| (*k, l.as_str())))
            .collect();
        assert_eq!(got, want);
    }

    // TRLC-LINKS: REQ-TC-160
    #[test]
    fn a_fallback_nothing_enters_has_no_record() {
        // the run before the fallback ends in a plain jump, and nothing jumps to it
        let f = func(
            vec![
                inc(0),
                MI::Jump(None, 4, false),
                MI::Label(7),
                inc(1),
                MI::Label(4),
                MI::Ret,
            ],
            vec![(7, 3)],
        );
        assert!(guards(&f).0.is_empty());
    }
}
