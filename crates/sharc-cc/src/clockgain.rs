// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The gain decision of clocked loops (docs/design/clocking.md 4.25, REQ-TC-949): a loop
//! bound to a kernel keeps its kernel only when the kernel's cost estimate a sample is below
//! a lower bound of the plain loop's, both read from the code the backend emitted.
//!
//! A compilation that bound loops ([`crate::clockk::take_bids`]) is compiled a second time
//! without the pass (`SIR_CLOCK=0`): its listing is the plain code. Per bound loop:
//!
//! - `T`, the plain loop's cycles a sample, at least: the fewest instructions on a path
//!   through one iteration of the function's one hardware loop (stalls only add to it).
//!   A function whose plain code has no hardware loop, or more than one, gives no `T`:
//!   which loop was clocked is not clear, so the loop stays plain.
//! - `B`, the kernel's cost a call besides its iterations, at most: its instructions outside
//!   its hardware loop, each once.
//! - `F`, the cost of a fire, at most: `B` again (the kernel enters its loop anew after a
//!   fire) plus the longest path through the guard's routine and through the exact
//!   iteration. A fire that runs a loop or calls a function gives no `F`.
//! - `II`, the kernel's cycles an iteration.
//!
//! The kernel is kept when `II + B / n + p F < T`, with `n` the samples a call
//! (`SIR_CLOCK_BLOCK`) and `p` a bound on the fires a sample (`SIR_CLOCK_FIRE_RATE`, per
//! mille); a note gives every term and the break-even fire rate `(T - II - B / n) / F`.
//! Refused loops are compiled plain (when every loop is refused the second compile is the
//! output); `SIR_CLOCK_GAIN=0` keeps every kernel, a setting for measurements.

use crate::clockk::{self, Bid};
use sir::clock::settings;
use std::collections::{BTreeMap, BTreeSet};

/// The code of one function of a listing: its instructions and where its labels are.
#[derive(Debug, Default)]
struct Code {
    /// Instruction texts, in order (labels, directives and comments apart).
    ins: Vec<String>,
    /// Each local label and the index of the instruction after it.
    labels: BTreeMap<String, usize>,
}

// TRLC-LINKS: REQ-TC-949
/// A label definition at the start of `line` (`name:`), and the rest of the line.
fn label_of(line: &str) -> Option<(&str, &str)> {
    let (l, rest) = line.split_once(':')?;
    let ok = !l.is_empty()
        && l.chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.');
    ok.then(|| (l, rest.trim()))
}

// TRLC-LINKS: REQ-TC-949
/// The functions of assembly text `asm` by symbol: each from its label (a symbol in the first
/// column, not a local `.L` one) to the next one or to a section directive.
fn functions(asm: &str) -> BTreeMap<String, Code> {
    let mut out: BTreeMap<String, Code> = BTreeMap::new();
    let mut cur: Option<String> = None;
    for line in asm.lines() {
        let code = match line_of(line) {
            Line::Section => None,
            Line::Function(l) => {
                out.entry(l.to_string()).or_default();
                Some(l.to_string())
            }
            Line::Code(label, ins) => {
                let c = cur.as_ref().and_then(|c| out.get_mut(c));
                c.into_iter().for_each(|c| c.add(label, ins));
                cur.take()
            }
        };
        cur = code;
    }
    out
}

/// What a line of a listing is.
enum Line<'a> {
    /// A section directive: the end of a function.
    Section,
    /// A function's label (a symbol in the first column, not a local `.L` one).
    Function(&'a str),
    /// A local label, an instruction, or both (or neither).
    Code(Option<&'a str>, Option<&'a str>),
}

// TRLC-LINKS: REQ-TC-949
/// What `line` is.
fn line_of(line: &str) -> Line<'_> {
    let t = line.trim();
    if t.starts_with(".section") {
        return Line::Section;
    }
    let (label, rest) = match label_of(t) {
        Some((l, _)) if !l.starts_with('.') && line.starts_with(l) => return Line::Function(l),
        Some((l, rest)) => (Some(l), rest),
        None => (None, t),
    };
    let instruction = rest.ends_with(';') && !rest.starts_with('.') && !rest.starts_with("//");
    Line::Code(label, instruction.then_some(rest))
}

impl Code {
    // TRLC-LINKS: REQ-TC-949
    /// Adds a local label and an instruction (in that order).
    fn add(&mut self, label: Option<&str>, ins: Option<&str>) {
        if let Some(l) = label {
            self.labels.insert(l.to_string(), self.ins.len());
        }
        if let Some(i) = ins {
            self.ins.push(i.to_string());
        }
    }
}

/// What instruction `s` does to the flow: (local target, conditional, delayed), a return or
/// an indirect jump (`None` target and no fall-through), or nothing.
enum Flow<'a> {
    Next,
    Jump(&'a str, bool, bool),
    Leave(bool),
}

// TRLC-LINKS: REQ-TC-949
/// The flow of instruction `s` (sharc-as syntax).
fn flow(s: &str) -> Flow<'_> {
    let cond = s.starts_with("IF ");
    let delayed = s.contains("(DB)");
    let jump = s
        .find("JUMP ")
        .filter(|&k| k == 0 || !s[..k].ends_with('C'));
    match jump {
        Some(k) => {
            let target = s[k + 5..].trim_start();
            if target.starts_with(".L") {
                let end = target.find([' ', ';', '(']).unwrap_or(target.len());
                Flow::Jump(&target[..end], cond, delayed)
            } else if cond {
                Flow::Next
            } else {
                Flow::Leave(delayed)
            }
        }
        None if s.starts_with("RTS") || s.starts_with("RTI") => Flow::Leave(delayed),
        None => Flow::Next,
    }
}

// TRLC-LINKS: REQ-TC-949
/// The successors of each instruction of `c`. A delayed jump's two delay slots run before
/// it is taken; edges a path cannot take are allowed (a shortest path only gets shorter and
/// a longest one longer, so both bounds hold).
fn successors(c: &Code) -> Vec<BTreeSet<usize>> {
    let n = c.ins.len();
    let mut succ = vec![BTreeSet::new(); n];
    let mut falls = vec![true; n];
    for (i, s) in c.ins.iter().enumerate() {
        let (target, stop) = edges(c, i, flow(s));
        let target = target.filter(|(from, _)| *from < n);
        target.into_iter().for_each(|(from, t)| {
            succ[from].insert(t);
        });
        stop.filter(|&k| k < n)
            .into_iter()
            .for_each(|k| falls[k] = false);
    }
    let next = (0..n.saturating_sub(1)).filter(|&i| falls[i]);
    next.for_each(|i| {
        succ[i].insert(i + 1);
    });
    succ
}

// TRLC-LINKS: REQ-TC-949
/// For instruction `i` of `c` with flow `f`: the edge to a jump's target (from its last
/// delay slot when delayed) and the instruction control does not fall through.
fn edges(c: &Code, i: usize, f: Flow) -> (Option<(usize, usize)>, Option<usize>) {
    let last = |delayed| if delayed { i + 2 } else { i };
    match f {
        Flow::Next => (None, None),
        Flow::Jump(l, cond, delayed) => {
            let edge = c.labels.get(l).map(|&t| (last(delayed), t));
            (edge, (!cond).then(|| last(delayed)))
        }
        Flow::Leave(delayed) => (None, Some(last(delayed))),
    }
}

// TRLC-LINKS: REQ-TC-949
/// The hardware loops of `c`: (first, last) instruction of each body.
fn do_loops(c: &Code) -> Vec<(usize, usize)> {
    let end_of = |s: &str| {
        let rest = &s[s.find("DO ")? + 3..];
        let label = rest[..rest.find(" UNTIL")?].trim();
        c.labels.get(label).copied()
    };
    let body = |(i, s): (usize, &String)| {
        end_of(s)
            .filter(|&e| e > i && e < c.ins.len())
            .map(|e| (i + 1, e))
    };
    c.ins.iter().enumerate().filter_map(body).collect()
}

// TRLC-LINKS: REQ-TC-949
/// The fewest instructions on a path from `a` to `b` inside `[a, b]`.
fn shortest(succ: &[BTreeSet<usize>], (a, b): (usize, usize)) -> Option<u32> {
    // Breadth first: every instruction costs one.
    let mut dist: BTreeMap<usize, u32> = BTreeMap::from([(a, 1)]);
    let mut todo = std::collections::VecDeque::from([a]);
    while let Some(x) = todo.pop_front() {
        let d = dist[&x];
        if x == b {
            return Some(d);
        }
        let next: Vec<usize> = succ[x]
            .iter()
            .copied()
            .filter(|y| (a..=b).contains(y) && !dist.contains_key(y))
            .collect();
        for y in next {
            dist.insert(y, d + 1);
            todo.push_back(y);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-949
/// The plain loop's cycles a sample, at least: the fewest instructions through one
/// iteration of the one hardware loop of `c`.
fn plain_cost(c: &Code) -> Result<u32, String> {
    let loops = do_loops(c);
    let [body] = loops.as_slice() else {
        return Err(format!(
            "the plain code has {} hardware loops, so which one was clocked is not clear",
            loops.len()
        ));
    };
    shortest(&successors(c), *body).ok_or_else(|| "no path through the plain loop".into())
}

// TRLC-LINKS: REQ-TC-949
/// The longest path from the entry of `c`, in instructions; `Err` when its code has a
/// loop or calls a function other than `counted` (whose cost the caller adds).
fn longest(c: &Code, counted: &str) -> Result<u32, String> {
    let calls = |s: &&String| s.contains("CALL") || s.contains("CJUMP");
    let counted_call = |s: &&String| {
        s.split([' ', ';'])
            .any(|w| !counted.is_empty() && w == counted)
    };
    if let Some(s) = c.ins.iter().filter(calls).find(|s| !counted_call(s)) {
        return Err(format!("it calls a function ({s})"));
    }
    if !do_loops(c).is_empty() {
        return Err("it runs a hardware loop".into());
    }
    if c.ins.is_empty() {
        return Ok(0);
    }
    dag_longest(&successors(c)).ok_or_else(|| "it has a loop".into())
}

// TRLC-LINKS: REQ-TC-949
/// The longest path from instruction 0 through `succ`, each instruction one; `None` when
/// a cycle is reachable from it. A jump back in the layout is no loop by itself (blocks
/// placed out of line jump back to where they join).
fn dag_longest(succ: &[BTreeSet<usize>]) -> Option<u32> {
    // Kahn's order over the instructions reachable from the entry.
    let seen = reachable(succ);
    let mut preds = vec![0usize; succ.len()];
    succ.iter()
        .enumerate()
        .filter(|(x, _)| seen[*x])
        .flat_map(|(_, s)| s.iter())
        .for_each(|&y| preds[y] += 1);
    if preds[0] != 0 {
        return None;
    }
    let mut ready = vec![0usize];
    let mut order = Vec::new();
    while let Some(x) = ready.pop() {
        order.push(x);
        for &y in &succ[x] {
            preds[y] -= 1;
            ready.extend((preds[y] == 0).then_some(y));
        }
    }
    if order.len() < seen.iter().filter(|&&r| r).count() {
        return None;
    }
    let mut best = vec![0u32; succ.len()];
    for &x in order.iter().rev() {
        best[x] = 1 + succ[x].iter().map(|&t| best[t]).max().unwrap_or(0);
    }
    Some(best[0])
}

// TRLC-LINKS: REQ-TC-949
/// Which instructions of `succ` are reachable from instruction 0.
fn reachable(succ: &[BTreeSet<usize>]) -> Vec<bool> {
    let mut seen = vec![false; succ.len()];
    let mut todo = vec![0usize];
    seen[0] = true;
    while let Some(x) = todo.pop() {
        let new: Vec<usize> = succ[x].iter().copied().filter(|&y| !seen[y]).collect();
        new.iter().for_each(|&y| seen[y] = true);
        todo.extend(new);
    }
    seen
}

// TRLC-LINKS: REQ-TC-949
/// The kernel's instructions outside its hardware loop (each once): what a call costs
/// besides its iterations, at most.
fn call_cost(c: &Code) -> Result<u32, String> {
    let loops = do_loops(c);
    let [(a, b)] = loops.as_slice() else {
        return Err(format!("the kernel has {} hardware loops", loops.len()));
    };
    Ok(u32::try_from(c.ins.len() - (b - a + 1)).unwrap_or(u32::MAX))
}

/// The terms of the decision for one kernel.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Terms {
    /// The kernel's cycles an iteration.
    ii: u32,
    /// A call besides its iterations, at most.
    call: u32,
    /// A fire, at most.
    fire: u32,
    /// The plain loop a sample, at least.
    plain: u32,
}

impl Terms {
    // TRLC-LINKS: REQ-TC-949
    /// The kernel's cycles a sample for `n` samples a call and `p` fires a sample.
    fn kernel(&self, n: u32, p: f64) -> f64 {
        f64::from(self.ii) + f64::from(self.call) / f64::from(n.max(1)) + p * f64::from(self.fire)
    }

    // TRLC-LINKS: REQ-TC-949
    /// The fire rate at which the kernel costs what the plain loop does (`None`: above
    /// the plain loop even without fires).
    fn break_even(&self, n: u32) -> Option<f64> {
        let left = f64::from(self.plain) - self.kernel(n, 0.0);
        (left > 0.0 && self.fire > 0).then(|| left / f64::from(self.fire))
    }
}

// TRLC-LINKS: REQ-TC-949
/// The code of function `s` in `m`, if it has any.
fn get<'a>(m: &'a BTreeMap<String, Code>, s: &str) -> Result<&'a Code, String> {
    m.get(s)
        .filter(|c| !c.ins.is_empty())
        .ok_or_else(|| format!("no code for {s}"))
}

// TRLC-LINKS: REQ-TC-949
/// The terms for `bid` from the listing with kernels and the plain one.
fn terms(
    bid: &Bid,
    with: &BTreeMap<String, Code>,
    plain: &BTreeMap<String, Code>,
) -> Result<Terms, String> {
    let plain = plain_cost(get(plain, &bid.func)?)?;
    let call = call_cost(get(with, &bid.kernel)?)?;
    let routine =
        longest(get(with, &bid.routine)?, &bid.exact).map_err(|e| format!("the routine: {e}"))?;
    let exact =
        longest(get(with, &bid.exact)?, "").map_err(|e| format!("the exact iteration: {e}"))?;
    Ok(Terms {
        ii: bid.ii,
        call,
        fire: call + routine + exact,
        plain,
    })
}

// TRLC-LINKS: REQ-TC-949
/// Whether `bid` keeps its kernel, and the note that says why.
fn decide(
    bid: &Bid,
    with: &BTreeMap<String, Code>,
    plain: &BTreeMap<String, Code>,
) -> (bool, String) {
    let n = settings::number("SIR_CLOCK_BLOCK");
    let p_mille = settings::number("SIR_CLOCK_FIRE_RATE");
    let p = f64::from(p_mille) / 1000.0;
    let t = match terms(bid, with, plain) {
        Ok(t) => t,
        Err(e) => {
            return (
                false,
                format!(
                    "kernel {}: no cost estimate ({e}); the loop stays plain",
                    bid.kernel
                ),
            );
        }
    };
    let k = t.kernel(n, p);
    let keep = k < f64::from(t.plain);
    let even = t
        .break_even(n)
        .map_or("none".to_string(), |e| format!("{:.1}%", e * 100.0));
    let verdict = if keep { "kept" } else { "the loop stays plain" };
    let note = format!(
        "kernel {}: II {} + a call {} over {n} samples + a fire {} at {:.1}% = {k:.0} cycles a \
         sample, the plain loop at least {}; break-even fire rate {even}; {verdict}",
        bid.kernel,
        t.ii,
        t.call,
        t.fire,
        p * 100.0,
        t.plain
    );
    (keep, note)
}

// TRLC-LINKS: REQ-TC-949
/// Runs `compile` (the source to assembly, the pass as the settings say) under the gain
/// decision: when it bound loops, compiles again without the pass and keeps each kernel only
/// when its cost estimate beats the plain loop's (module docs); the assembly of the
/// decision. A note on standard error per bound loop.
pub fn gated(compile: impl Fn() -> Result<String, String>) -> Result<String, String> {
    if !settings::not_off("SIR_CLOCK_GAIN") || !sir::clock::enabled() {
        return compile();
    }
    clockk::take_bids();
    let with = compile()?;
    let bids = clockk::take_bids();
    if bids.is_empty() {
        return Ok(with);
    }
    let plain = settings::with("SIR_CLOCK", "0", &compile)?;
    let refused = refusals(&bids, (&with, &plain));
    let out = match refused.len() {
        0 => Ok(with),
        k if k == bids.len() => Ok(plain),
        _ => sir::clock::with_refused(refused, &compile),
    };
    clockk::take_bids();
    out
}

// TRLC-LINKS: REQ-TC-949
/// The kernels of `bids` the decision refuses, with a note for each bid.
fn refusals(bids: &[Bid], (with, plain): (&str, &str)) -> BTreeSet<String> {
    let (fw, fp) = (functions(with), functions(plain));
    let mut refused = BTreeSet::new();
    for b in bids {
        let (keep, note) = decide(b, &fw, &fp);
        eprintln!("sharc-cc: note: {note}");
        if !keep {
            refused.insert(b.kernel.clone());
        }
    }
    refused
}

#[cfg(test)]
mod tests {
    use super::*;

    const PLAIN: &str = "\
_f:
    R0 = 0;
    LCNTR = R4, DO .L_f_9 UNTIL LCE;
    R1 = DM(I0, M6);
    COMP(R1, R0);
    IF EQ JUMP .L_f_2;
    R1 = R1 + 1;
    R1 = R1 + 1;
    R1 = R1 + 1;
.L_f_2:
.L_f_9: DM(I1, M6) = R1;
    JUMP (M14, I12) (DB);
    NOP;
    NOP;
_g:
    RTS;
";

    // TRLC-LINKS: REQ-TC-949
    #[test]
    fn the_plain_loop_costs_its_shortest_path() {
        let f = functions(PLAIN);
        let c = &f["_f"];
        assert_eq!(c.ins.len(), 12);
        assert_eq!(do_loops(c), vec![(2, 8)]);
        // Load, compare, the jump, the store: the three increments are skipped.
        assert_eq!(plain_cost(c), Ok(4));
        assert_eq!(f["_g"].ins, vec!["RTS;".to_string()]);
    }

    // TRLC-LINKS: REQ-TC-949
    #[test]
    fn a_delayed_jump_runs_its_slots_and_a_return_ends_the_path() {
        let f = functions(
            "_e:\n    R0 = 1;\n    JUMP .L_e_1 (DB);\n    R1 = 2;\n    R2 = 3;\n    R3 = 4;\n\
             .L_e_1:\n    RTS (DB);\n    R4 = 5;\n    R5 = 6;\n    R6 = 7;\n",
        );
        // R0, the jump, its two slots, then the return and its two slots (R3 and R6 never run).
        assert_eq!(longest(&f["_e"], ""), Ok(7));
    }

    // TRLC-LINKS: REQ-TC-949
    #[test]
    fn a_fire_with_a_loop_or_a_call_has_no_bound() {
        let f = functions("_e:\n.L_e_1:\n    R0 = R0 + 1;\n    IF NE JUMP .L_e_1;\n    RTS;\n");
        assert!(longest(&f["_e"], "").is_err());
        let f = functions("_e:\n    CJUMP _expf (DB);\n    NOP;\n    NOP;\n    RTS;\n");
        assert!(longest(&f["_e"], "").is_err());
        // The routine's call of the exact iteration is counted by the caller.
        assert_eq!(longest(&f["_e"], "_expf"), Ok(4));
    }

    // TRLC-LINKS: REQ-TC-949
    #[test]
    fn a_block_out_of_line_that_jumps_back_is_no_loop() {
        // The rare arm is placed after the return and jumps back to where the arms join.
        let f = functions(
            "_e:\n    IF NE JUMP .L_e_4;\n.L_e_5:\n    R0 = 1;\n    RTS;\n\
             .L_e_4:\n    R1 = 2;\n    R2 = 3;\n    JUMP .L_e_5;\n",
        );
        // The test, the rare arm's three, then the join's two.
        assert_eq!(longest(&f["_e"], ""), Ok(6));
    }

    // TRLC-LINKS: REQ-TC-949
    #[test]
    fn the_decision_weighs_fires_and_calls() {
        let t = Terms {
            ii: 95,
            call: 700,
            fire: 900,
            plain: 163,
        };
        // 95 + 700/16 + 0.125 * 900 = 251 > 163: plain; break-even (163 - 138.75) / 900.
        assert!(t.kernel(16, 0.125) > 163.0);
        let e = t.break_even(16).unwrap();
        assert!((e - 0.026_944).abs() < 1e-4);
        let slow = Terms { ii: 292, ..t };
        assert_eq!(slow.break_even(16), None);
    }
}
