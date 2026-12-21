// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The gain decision of clocked loops (docs/design/clocking.md 4.25 and 4.27, REQ-TC-949,
//! REQ-TC-1000..1003): a loop bound to a kernel keeps its kernel only when the kernel's
//! cost estimate a sample is below a lower bound of the plain loop's, both read from the
//! code the backend emitted.
//!
//! A compilation that bound loops ([`crate::clockk::take_bids`]) is compiled a second time
//! without the pass (`SIR_CLOCK=0`): its listing is the plain code. Per bound loop, in
//! instructions (an issue cycle each; stalls only add):
//!
//! - `T`, the plain loop's cycles a sample, at least: the fewest instructions on a path
//!   through one iteration of the function's one hardware loop. A function whose plain code
//!   has no hardware loop, or more than one, gives no `T`: which loop was clocked is not
//!   clear, so the loop stays plain. The longest path is reported (an input that keeps the
//!   plain loop on its long paths, as trk's held tone does).
//! - `B`, the kernel's cost a call besides its iterations and fires: the fewest
//!   instructions from its entry to its loop and from its loop's end to a return.
//! - `C`, the bound function's cost a call around the kernel's call less the plain
//!   function's around its loop (the instance and the record set up and copied back).
//! - `F`, a typical fire: the kernel's way from its guard back into its loop, and the
//!   guard's routine and the exact iteration each to first order in the events: the path a
//!   fire takes when no guarded group changed (the cheapest successor at every branch)
//!   with the costliest single departure from it ([`first_order`]). A fire that runs a loop
//!   or calls a function gives no `F`. The worst fire (every instruction of the kernel
//!   outside its loop, the routine's and the exact iteration's longest paths) is reported.
//! - `II`, the kernel's cycles an iteration.
//!
//! The kernel is kept when `II + (B + C) / n + p F < T`, with `n` the samples a call
//! (`SIR_CLOCK_BLOCK`, 32) and `p` the fires a sample: the loop's own rate
//! (`SIR_CLOCK_FIRE_RATES=func=rate,..`, per mille), else the rate a profile run measured
//! (`-fclock-profile-use=FILE`, [`crate::clockprof`], 4.30) when the profile has a line with
//! the key of the loop's code, else `SIR_CLOCK_FIRE_RATE` (per mille), else one fire a call
//! (`1 / n`). With a measured rate the profile's cycles also replace the terms that depend on
//! the input: `T` by the plain loop's measured cycles a sample, and the routine's and the
//! exact iteration's part of `F` by their measured cycles a fire. A rate not measured is an assumption about the input, not a bound the code
//! gives (4.27), so a loop at the default assumption is also held to the unprofiled bound
//! (`SIR_CLOCK_UNPROFILED`, 4.30): with a number `k`, the kernel is refused when its cost
//! with every sample firing is above `k` times the plain loop's (`call`: no bound). A note
//! gives every term, the break-even fire rate `(T - II - (B + C) / n) / F`, the cost when
//! every sample fires and the plain loop's longest path. Refused loops are compiled plain
//! (when every loop is refused the second compile is the output); `SIR_CLOCK_GAIN=0` keeps
//! every kernel, a setting for measurements; `-fclock-profile-generate` keeps every kernel
//! for a profile run and records each loop for the harness ([`crate::clockprof::take_loops`]).

use crate::clockk::{self, Bid};
use crate::clockprof::{self, Entry, Found, Loop, Profile};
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
        let f = if jump_call(c, i) { Flow::Next } else { flow(s) };
        let (target, stop) = edges(c, i, f);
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

// TRLC-LINKS: REQ-TC-1001
/// Whether instruction `i` of `c` is a call in the SHARC+ form: a delayed jump to a
/// function whose second slot pushes the return address (`JUMP _f (DB); ..;
/// DM(I7, M7) = PC;`); control comes back after the slots.
fn jump_call(c: &Code, i: usize) -> bool {
    let s = &c.ins[i];
    let k = s
        .find("JUMP ")
        .filter(|&k| k == 0 || !s[..k].ends_with('C'));
    let far = k.is_some_and(|k| !s[k + 5..].trim_start().starts_with(".L"));
    let pushes = c
        .ins
        .get(i + 2)
        .is_some_and(|t| t.replace(' ', "").ends_with("=PC;"));
    far && s.contains("(DB)") && pushes
}

// TRLC-LINKS: REQ-TC-949
/// Whether instruction `i` of `c` calls a function (`CALL`, `CJUMP`, or [`jump_call`]).
fn is_call(c: &Code, i: usize) -> bool {
    let s = &c.ins[i];
    s.contains("CALL") || s.contains("CJUMP") || jump_call(c, i)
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
/// iteration of the one hardware loop of `c`; and the most, when its body has no cycle
/// (an input that keeps the loop on its long paths).
fn plain_cost(c: &Code) -> Result<(u32, Option<u32>), String> {
    let body = one_loop(c, "the plain code")?;
    let succ = successors(c);
    let least = shortest(&succ, body).ok_or("no path through the plain loop")?;
    // The body alone, entered at its first instruction.
    let (a, b) = body;
    let inside: Vec<BTreeSet<usize>> = (a..=b)
        .map(|x| {
            succ[x]
                .iter()
                .filter(|y| (a..=b).contains(*y))
                .map(|y| y - a)
                .collect()
        })
        .collect();
    Ok((least, dag_longest(&inside)))
}

// TRLC-LINKS: REQ-TC-949
/// The one hardware loop of `c` (`what` names the code in the error).
fn one_loop(c: &Code, what: &str) -> Result<(usize, usize), String> {
    match do_loops(c).as_slice() {
        [body] => Ok(*body),
        loops => Err(format!(
            "{what} has {} hardware loops, so which one was clocked is not clear",
            loops.len()
        )),
    }
}

// TRLC-LINKS: REQ-TC-949, REQ-TC-1000
/// Checks that the code of a fire, `c`, has no loop and calls no function other than
/// `counted` (whose cost the caller adds); its flow when it has none.
fn fire_flow(c: &Code, counted: &str) -> Result<Vec<BTreeSet<usize>>, String> {
    let counted_call = |s: &String| {
        s.split([' ', ';'])
            .any(|w| !counted.is_empty() && w == counted)
    };
    let mut calls = (0..c.ins.len())
        .filter(|&i| is_call(c, i))
        .map(|i| &c.ins[i]);
    if let Some(s) = calls.find(|s| !counted_call(s)) {
        return Err(format!("it calls a function ({s})"));
    }
    if !do_loops(c).is_empty() {
        return Err("it runs a hardware loop".into());
    }
    Ok(successors(c))
}

/// The paths of the code of a fire, in instructions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FirePaths {
    /// To first order in the events: the longest path that leaves the cheapest way at
    /// most once ([`first_order`]).
    typical: u32,
    /// The longest path (every branch the costly way).
    longest: u32,
}

// TRLC-LINKS: REQ-TC-949, REQ-TC-1000
/// The paths from the entry of `c` ([`FirePaths`]); `Err` when its code has a loop or
/// calls a function other than `counted`.
fn fire_paths(c: &Code, counted: &str) -> Result<FirePaths, String> {
    let succ = fire_flow(c, counted)?;
    if c.ins.is_empty() {
        return Ok(FirePaths {
            typical: 0,
            longest: 0,
        });
    }
    let order = topo(&succ).ok_or("it has a loop")?;
    Ok(FirePaths {
        typical: first_order(&succ, &order),
        longest: dag_longest(&succ).ok_or("it has a loop")?,
    })
}

// TRLC-LINKS: REQ-TC-949
/// The longest path from the entry of `c`, in instructions; `Err` when its code has a
/// loop or calls a function other than `counted` (whose cost the caller adds).
#[cfg(test)]
fn longest(c: &Code, counted: &str) -> Result<u32, String> {
    fire_paths(c, counted).map(|p| p.longest)
}

// TRLC-LINKS: REQ-TC-949
/// The instructions reachable from instruction 0 through `succ` in an order where each
/// comes before its successors (Kahn's); `None` when a cycle is reachable. A jump back in
/// the layout is no loop by itself (blocks placed out of line jump back to where they join).
fn topo(succ: &[BTreeSet<usize>]) -> Option<Vec<usize>> {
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
    (order.len() == seen.iter().filter(|&&r| r).count()).then_some(order)
}

// TRLC-LINKS: REQ-TC-949
/// The longest path from instruction 0 through `succ`, each instruction one; `None` when
/// a cycle is reachable from it.
fn dag_longest(succ: &[BTreeSet<usize>]) -> Option<u32> {
    if succ.is_empty() {
        return Some(0);
    }
    let order = topo(succ)?;
    let mut best = vec![0u32; succ.len()];
    for &x in order.iter().rev() {
        best[x] = 1 + succ[x].iter().map(|&t| best[t]).max().unwrap_or(0);
    }
    Some(best[0])
}

// TRLC-LINKS: REQ-TC-1000
/// The typical path of a fire, to first order in its events: from instruction 0 the
/// longest path that takes a successor other than a cheapest one (from which the rest is
/// shortest) at most once. The cheapest successors make the path of a fire in which no
/// guarded group changes; a fire has a cause, and when the events are rare and
/// independent a fire has one of them (two together are second order), so the typical
/// fire is that path with the costliest single departure. `order` is [`topo`]'s.
fn first_order(succ: &[BTreeSet<usize>], order: &[usize]) -> u32 {
    let n = succ.len();
    let (mut short, mut none, mut one) = (vec![0u32; n], vec![0u32; n], vec![0u32; n]);
    for &x in order.iter().rev() {
        let least = succ[x].iter().map(|&y| short[y]).min();
        let Some(m) = least else {
            (short[x], none[x], one[x]) = (1, 1, 1);
            continue;
        };
        let (stay, leave): (Vec<usize>, Vec<usize>) = succ[x].iter().partition(|&&y| short[y] == m);
        let most = |v: &[usize], of: &[u32]| v.iter().map(|&y| of[y]).max().unwrap_or(0);
        let on = most(&stay, &one).max(most(&leave, &none));
        short[x] = 1 + m;
        none[x] = 1 + most(&stay, &none);
        one[x] = 1 + on;
    }
    one[0]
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

// TRLC-LINKS: REQ-TC-1001
/// The flow of `c` with the bodies of its hardware loops left out: a `DO` goes on to the
/// instruction after its body. The paths through it are what a call costs besides the
/// loops' iterations.
fn collapsed(c: &Code) -> Vec<BTreeSet<usize>> {
    let mut succ = successors(c);
    let loops = do_loops(c);
    let inside = |y: &usize| loops.iter().any(|&(a, b)| (a..=b).contains(y));
    for &(a, b) in &loops {
        succ[a - 1] = BTreeSet::from([b + 1]);
    }
    for (x, s) in succ.iter_mut().enumerate() {
        if inside(&x) {
            s.clear();
        } else {
            s.retain(|y| !inside(y) && *y < c.ins.len());
        }
    }
    succ
}

// TRLC-LINKS: REQ-TC-1001
/// The fewest instructions from each of `from` (each counted) to each instruction of
/// `succ`; `None` where none reaches.
fn distances(succ: &[BTreeSet<usize>], from: &[usize]) -> Vec<Option<u32>> {
    let mut dist = vec![None; succ.len()];
    let mut todo = std::collections::VecDeque::new();
    for &f in from.iter().filter(|&&f| f < succ.len()) {
        dist[f] = Some(1);
        todo.push_back(f);
    }
    while let Some(x) = todo.pop_front() {
        let d = dist[x].unwrap_or(0);
        let new: Vec<usize> = succ[x]
            .iter()
            .copied()
            .filter(|&y| dist[y].is_none())
            .collect();
        new.iter().for_each(|&y| dist[y] = Some(d + 1));
        todo.extend(new);
    }
    dist
}

// TRLC-LINKS: REQ-TC-1001
/// The fewest instructions of `succ` (a [`collapsed`] flow) on a path from its entry
/// through instruction `via` to a return (an instruction without successors).
fn through(succ: &[BTreeSet<usize>], via: usize) -> Option<u32> {
    let to = distances(succ, &[0])[via]?;
    let after = distances(succ, &[via]);
    let ends = (0..succ.len()).filter(|&x| succ[x].is_empty());
    let back = ends.filter_map(|x| after[x]).min()?;
    Some(to + back - 1)
}

// TRLC-LINKS: REQ-TC-1001
/// The kernel's cost a call besides its iterations and its fires: the fewest instructions
/// from its entry to its loop and from its loop's end to a return (the budget's forced
/// fires and a count of one take other paths); and the most, every instruction outside
/// the loop once.
fn call_cost(c: &Code) -> Result<(u32, u32), String> {
    let (a, b) = one_loop(c, "the kernel")?;
    let succ = collapsed(c);
    let path = through(&succ, a - 1).ok_or("no path through the kernel's loop")?;
    let all = u32::try_from(c.ins.len() - (b - a + 1)).unwrap_or(u32::MAX);
    Ok((path, all))
}

// TRLC-LINKS: REQ-TC-1000
/// The local label a `CALL` of instruction `s` goes to, if any.
fn local_call(s: &str) -> Option<&str> {
    let k = s.find("CALL ")?;
    let target = s[k + 5..].trim_start();
    let end = target.find([' ', ';', '(']).unwrap_or(target.len());
    target.starts_with(".L").then(|| &target[..end])
}

// TRLC-LINKS: REQ-TC-1000, REQ-TC-1035
/// What a fire costs in the kernel itself: the fewest instructions from where its guard
/// leaves the loop (a local call or a jump out of the body) back to the loop's `DO`
/// (the routine's call counted once; the routine is weighed apart). A call guard's call
/// of its routine (a function, not a local label) returns into the loop: the call alone.
fn reentry(c: &Code) -> Result<u32, String> {
    let (a, b) = one_loop(c, "the kernel")?;
    let succ = successors(c);
    let returns = c.ins[a..=b]
        .iter()
        .any(|s| s.contains("CALL ") && local_call(s).is_none());
    let mut exits = BTreeSet::new();
    for (s, next) in c.ins.iter().zip(&succ).take(b + 1).skip(a) {
        let call = local_call(s).and_then(|l| c.labels.get(l));
        exits.extend(call.copied());
        exits.extend(
            next.iter()
                .filter(|y| !(a..=b).contains(*y) && **y != b + 1),
        );
    }
    let from: Vec<usize> = exits.into_iter().collect();
    let flow = collapsed(c);
    let back = from
        .iter()
        .filter_map(|&t| distances(&flow, &[t])[a - 1])
        .chain(returns.then_some(1))
        .min();
    back.ok_or_else(|| "no path from its guard back into its loop".into())
}

// TRLC-LINKS: REQ-TC-1001
/// What the bound function `with` costs a call around its kernel's call (`kernel`)
/// beyond what the plain function `plain` costs around its loop: each the fewest
/// instructions from its entry to a return, the hardware loops left out. The instance
/// and the record the bound function sets up and copies back are in it.
fn caller_cost(with: &Code, kernel: &str, plain: &Code) -> Result<i64, String> {
    let names = |s: &String| s.split([' ', ';']).any(|w| w == kernel);
    let flow = collapsed(with);
    let sites = (0..with.ins.len()).filter(|&x| is_call(with, x) && names(&with.ins[x]));
    let bound = sites.filter_map(|x| through(&flow, x)).min();
    let bound = bound.ok_or("no path through the kernel's call")?;
    Ok(i64::from(bound) - i64::from(plain_around(plain)?))
}

// TRLC-LINKS: REQ-TC-1001, REQ-TC-1092
/// What the plain function `plain` costs a call around its loop: the fewest instructions
/// from its entry through its one hardware loop to a return, the loop left out.
fn plain_around(plain: &Code) -> Result<u32, String> {
    let (a, _) = one_loop(plain, "the plain code")?;
    through(&collapsed(plain), a - 1).ok_or_else(|| "no path through the plain loop".into())
}

/// The terms of the decision for one kernel, in instructions (an issue cycle each) but
/// `ii`, which is cycles.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Terms {
    /// The kernel's cycles an iteration.
    ii: u32,
    /// A call besides its iterations and fires: the kernel's path to and from its loop,
    /// and every instruction outside its loop once.
    call: u32,
    call_max: u32,
    /// The bound function a call around the kernel's call, less the plain function's
    /// around its loop.
    caller: i64,
    /// A fire, typical: the kernel's way back into its loop, the routine and the exact
    /// iteration each to first order in the events ([`first_order`]).
    fire: u32,
    /// The kernel's way back into its loop, a part of `fire`.
    back: u32,
    /// A fire, at most: every instruction of the kernel outside its loop, the routine's
    /// and the exact iteration's longest paths.
    fire_max: u32,
    /// The plain loop a sample, at least, and at most (when its body has no cycle).
    plain: u32,
    plain_max: Option<u32>,
}

impl Terms {
    // TRLC-LINKS: REQ-TC-1021
    /// The terms with what profile line `e` measured on the input in place of the terms
    /// that depend on it: the plain loop's cycles a sample for `plain`, and the routine's
    /// and the exact iteration's cycles a fire with the kernel's way back for `fire` (when
    /// the run measured them).
    fn measured(self, e: &Entry) -> Terms {
        let per = |c: u64, n: u64| u32::try_from(c.div_ceil(n.max(1))).unwrap_or(u32::MAX);
        let plain = if e.plain_cycles > 0 {
            per(e.plain_cycles, e.samples)
        } else {
            self.plain
        };
        let fire = match e.fires {
            0 => self.fire,
            f => self.back.saturating_add(per(e.fire_cycles, f)),
        };
        Terms {
            fire,
            plain,
            ..self
        }
    }

    // TRLC-LINKS: REQ-TC-949, REQ-TC-1001
    /// The kernel's cycles a sample for `n` samples a call and `p` fires a sample.
    fn kernel(&self, n: u32, p: f64) -> f64 {
        let per_call = f64::from(self.call) + self.caller as f64;
        f64::from(self.ii) + per_call / f64::from(n.max(1)) + p * f64::from(self.fire)
    }

    // TRLC-LINKS: REQ-TC-949, REQ-TC-1002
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

// TRLC-LINKS: REQ-TC-949, REQ-TC-1000, REQ-TC-1001
/// The terms for `bid` from the listing with kernels and the plain one.
fn terms(
    bid: &Bid,
    with: &BTreeMap<String, Code>,
    plain: &BTreeMap<String, Code>,
) -> Result<Terms, String> {
    let (least, most) = plain_cost(get(plain, &bid.func)?)?;
    let kernel = get(with, &bid.kernel)?;
    let (call, call_max) = call_cost(kernel)?;
    let back = reentry(kernel)?;
    let caller = caller_cost(get(with, &bid.func)?, &bid.kernel, get(plain, &bid.func)?)?;
    let routine = fire_paths(get(with, &bid.routine)?, &bid.exact)
        .map_err(|e| format!("the routine: {e}"))?;
    let exact =
        fire_paths(get(with, &bid.exact)?, "").map_err(|e| format!("the exact iteration: {e}"))?;
    Ok(Terms {
        ii: bid.ii,
        call,
        call_max,
        caller,
        fire: back + routine.typical + exact.typical,
        back,
        fire_max: call_max + routine.longest + exact.longest,
        plain: least,
        plain_max: most,
    })
}

/// What the gain decision is given besides the code: the clocking profile and whether the
/// build is a profile run's (the driver's `-fclock-profile-use=FILE`,
/// `-fclock-profile-generate`).
#[derive(Clone, Copy, Debug, Default)]
pub struct Feedback<'a> {
    pub profile: Option<&'a Profile>,
    pub generate: bool,
}

/// The fires a sample the decision weighs for one loop, and where they come from.
#[derive(Clone, Debug, PartialEq)]
struct Rate {
    p: f64,
    /// The samples a call it is weighed over.
    n: u32,
    source: String,
    /// The profile's line, when measured.
    measured: Option<Entry>,
    /// The default assumption (one fire a call), neither given nor measured: the
    /// unprofiled bound applies.
    unprofiled: bool,
}

// TRLC-LINKS: REQ-TC-1002, REQ-TC-1021, REQ-TC-1022
/// The fires a sample the decision weighs for the loop of function `func` over `n` samples
/// a call, `found` what the profile says about it (none without a profile or a key): the loop's entry `func=rate` of `SIR_CLOCK_FIRE_RATES` (a list
/// separated by commas, per mille; `func` with or without its leading `_`), else the
/// profile's measured rate for the function and key, else `SIR_CLOCK_FIRE_RATE` per mille,
/// else (`call`, the default) one fire a call, `1 / n`. A profile line for the function with
/// another key (stale), or from a run that did not run the loop, is ignored and said so.
fn fire_rate(func: &str, n: u32, found: Option<Found>) -> Rate {
    let rate = |p: f64, source: String, unprofiled: bool| Rate {
        p,
        n,
        source,
        measured: None,
        unprofiled,
    };
    if let Some(r) = own_rate(func) {
        return rate(f64::from(r) / 1000.0, "the loop's".into(), false);
    }
    let why = match found {
        Some(Found::Measured(e)) => return measured_rate(e, n),
        Some(Found::NotRun) => "; the profile run did not run the loop",
        Some(Found::Stale) => "; stale profile line ignored: measured on other code",
        Some(Found::Absent) => "; not in the profile",
        None => "",
    };
    match settings::value("SIR_CLOCK_FIRE_RATE").parse::<u32>() {
        Ok(r) => rate(f64::from(r) / 1000.0, format!("given{why}"), false),
        Err(_) => rate(1.0 / f64::from(n.max(1)), format!("one a call{why}"), true),
    }
}

// TRLC-LINKS: REQ-TC-1002
/// The rate `SIR_CLOCK_FIRE_RATES` gives the loop of function `func` (per mille; a list
/// `func=rate,..` separated by commas, `func` with or without its leading `_`).
fn own_rate(func: &str) -> Option<u32> {
    let bare = func.strip_prefix('_').unwrap_or(func);
    let list = settings::value("SIR_CLOCK_FIRE_RATES");
    list.split(',')
        .filter_map(|e| e.split_once('='))
        .filter(|(f, _)| f.trim().strip_prefix('_').unwrap_or(f.trim()) == bare)
        .find_map(|(_, r)| r.trim().parse::<u32>().ok())
}

// TRLC-LINKS: REQ-TC-1021
/// The rate profile line `e` measured, over `n` samples a call.
fn measured_rate(e: Entry, n: u32) -> Rate {
    let cycles = match e.plain_cycles {
        0 => "",
        _ => "; the plain loop and a fire's routine and exact iteration in cycles measured",
    };
    Rate {
        p: e.fires as f64 / e.samples as f64,
        n,
        source: format!(
            "measured: {} fires in {} samples, {} calls{cycles}",
            e.fires, e.samples, e.calls
        ),
        measured: Some(e),
        unprofiled: false,
    }
}

// TRLC-LINKS: REQ-TC-1023
/// The unprofiled bound (`SIR_CLOCK_UNPROFILED`): a loop at the default rate (none given,
/// none measured) keeps its kernel only when its cost with every sample firing is at most this
/// many times the plain loop's; `None` (`call`) for no bound.
fn unprofiled_bound() -> Option<f64> {
    settings::value("SIR_CLOCK_UNPROFILED")
        .parse::<f64>()
        .ok()
        .filter(|k| *k > 0.0)
}

// TRLC-LINKS: REQ-TC-1022
/// The key of the code the decision weighs for `bid` ([`crate::clockprof::key`]): the plain
/// function's, the kernel's and the guard routine's instructions.
fn code_key(
    bid: &Bid,
    with: &BTreeMap<String, Code>,
    plain: &BTreeMap<String, Code>,
) -> Option<u64> {
    let plain = &get(plain, &bid.func).ok()?.ins;
    let kernel = &get(with, &bid.kernel).ok()?.ins;
    let routine = &get(with, &bid.routine).ok()?.ins;
    Some(clockprof::key(&[plain, kernel, routine]))
}

/// The decision on one bound loop.
#[derive(Clone)]
struct Decision {
    keep: bool,
    note: String,
    key: Option<u64>,
    /// The terms and the rate weighed (none without a cost estimate).
    weighed: Option<(Terms, Rate)>,
}

// TRLC-LINKS: REQ-TC-949, REQ-TC-1002, REQ-TC-1003, REQ-TC-1021, REQ-TC-1023
/// Whether `bid` keeps its kernel, the note that says why, and the key of its code;
/// `found` what the profile says about its loop.
fn decide(
    bid: &Bid,
    (with, plain): (&BTreeMap<String, Code>, &BTreeMap<String, Code>),
    (key, found): (Option<u64>, Option<Found>),
) -> Decision {
    let n = settings::number("SIR_CLOCK_BLOCK");
    let rate = fire_rate(&bid.func, n, found);
    let t = match terms(bid, with, plain) {
        Ok(t) => rate.measured.map_or(t, |e| t.measured(&e)),
        Err(e) => {
            return Decision {
                keep: false,
                note: format!(
                    "kernel {}: no cost estimate ({e}); the loop stays plain",
                    bid.kernel
                ),
                key,
                weighed: None,
            };
        }
    };
    let (keep, note) = weigh(bid, &t, &rate);
    Decision {
        keep,
        note,
        key,
        weighed: Some((t, rate)),
    }
}

// TRLC-LINKS: REQ-TC-1055
/// What the profile says about a loop with two kernels (clocking.md 4.33): each kernel's
/// line counts its own fires, calls and fire cycles over all the loop's samples, so the
/// loop's are their sums.
fn joined(a: Option<Found>, b: Option<Found>) -> Option<Found> {
    match (a, b) {
        (Some(Found::Measured(x)), Some(Found::Measured(y))) => Some(Found::Measured(Entry {
            fires: x.fires + y.fires,
            calls: x.calls + y.calls,
            fire_cycles: x.fire_cycles + y.fire_cycles,
            ..x
        })),
        (Some(Found::Measured(x)), _) | (_, Some(Found::Measured(x))) => Some(Found::Measured(x)),
        (a, _) => a,
    }
}

// TRLC-LINKS: REQ-TC-1055, REQ-TC-1104
/// The decision on the quiet kernel of a loop (its second kernel, clocking.md 4.33) whose
/// first kernel was decided `first`: it runs only while the loop's modes are off, in place
/// of the first, so it is kept when the first is and it costs no more than the first at
/// the same rate (and with every sample firing). Either alone is weighed as before.
fn pair(quiet: Decision, (first, leave): (&Decision, Option<f64>)) -> Decision {
    let (Some((tq, rate)), Some((tf, _))) = (&quiet.weighed, &first.weighed) else {
        return Decision {
            keep: false,
            ..quiet
        };
    };
    let (n, p) = (rate.n, rate.p);
    let hand = leave.map_or(0.0, |r| hand_off(tf, (n, r)));
    let (kq, kf) = (tq.kernel(n, p) + hand, tf.kernel(n, p));
    let (eq, ef) = (tq.kernel(n, 1.0) + hand, tf.kernel(n, 1.0));
    let keep = first.keep && kq <= kf && eq <= ef;
    let why = match (first.keep, keep) {
        (false, _) => "refused with the loop's first kernel".to_string(),
        (true, true) => "kept beside the loop's first kernel, while the modes are off".into(),
        (true, false) => "refused: it costs more than the loop's first kernel".into(),
    };
    let note = format!(
        "{}; the quiet kernel {kq:.0} (a hand-off {hand:.1}) against the first {kf:.0} at \
         the same rate (every sample fires: {eq:.0} against {ef:.0}): {why}",
        quiet.note
    );
    Decision {
        keep,
        note,
        ..quiet
    }
}

// TRLC-LINKS: REQ-TC-1104
/// The hand-off of a quiet kernel that leaves (clocking.md 4.36) a sample, at most: a
/// switch needs one of its fires and happens once a call at most, so at `r` hand-offs a
/// sample ([`hand_offs`], at most one in each call of `n` samples), one more call of the first
/// kernel (terms `tf`: its call and what the caller adds). The forced fires the hand-off
/// saves after a switch are not in the quiet kernel's estimate, which counts the fires the
/// profile measured (with the hand-off already).
fn hand_off(tf: &Terms, (n, r): (u32, f64)) -> f64 {
    let r = r.min(1.0 / f64::from(n.max(1)));
    r * (f64::from(tf.call) + tf.caller as f64)
}

// TRLC-LINKS: REQ-TC-1104
/// The hand-offs a sample of a quiet kernel, at most: each needs one of its fires and
/// makes one call of the first kernel, so the fewer of its own fires and the first
/// kernel's calls on the profile lines (`quiet`, `first`); without both lines the rate its
/// decision `d` weighed (the loop's).
fn hand_offs((quiet, first): (Option<Found>, Option<Found>), d: &Decision) -> f64 {
    match (quiet, first) {
        (Some(Found::Measured(q)), Some(Found::Measured(a))) if q.samples > 0 => {
            q.fires.min(a.calls) as f64 / q.samples as f64
        }
        _ => d.weighed.as_ref().map_or(1.0, |w| w.1.p),
    }
}

// TRLC-LINKS: REQ-TC-1023
/// Whether the kernel with terms `t` beats the plain loop at `rate`, the unprofiled bound
/// applied when `rate` is the default assumption; and the verdict's words.
fn verdict(t: &Terms, rate: &Rate) -> (bool, String) {
    let (k, every) = (t.kernel(rate.n, rate.p), t.kernel(rate.n, 1.0));
    let plain = f64::from(t.plain);
    let bound = unprofiled_bound().filter(|_| rate.unprofiled);
    match bound.filter(|b| every > b * plain) {
        Some(b) if k < plain => (
            false,
            format!(
                "the loop stays plain: no measured rate, and every sample firing costs more \
                 than {b} times the plain loop ({:.0})",
                b * plain
            ),
        ),
        _ if k < plain => (true, "kept".to_string()),
        _ => (false, "the loop stays plain".to_string()),
    }
}

// TRLC-LINKS: REQ-TC-949, REQ-TC-1002, REQ-TC-1003, REQ-TC-1021
/// Whether the kernel of `bid` with terms `t` keeps its loop at `rate` (over its samples a
/// call), and the note that says why.
fn weigh(bid: &Bid, t: &Terms, rate: &Rate) -> (bool, String) {
    let (p, n) = (rate.p, rate.n);
    let k = t.kernel(n, p);
    let every = t.kernel(n, 1.0);
    let (keep, verdict) = verdict(t, rate);
    let even = t
        .break_even(n)
        .map_or("none".to_string(), |e| format!("{:.1}%", e * 100.0));
    let worst =
        f64::from(t.ii) + f64::from(t.call_max) / f64::from(n.max(1)) + f64::from(t.fire_max);
    let long = t.plain_max.map_or("unknown".to_string(), |m| m.to_string());
    let least = if rate.measured.is_some_and(|e| e.plain_cycles > 0) {
        "measured"
    } else {
        "at least"
    };
    let note = format!(
        "kernel {}: II {} + a call {} and {:+} in the caller over {n} samples + a fire {} at \
         {:.1}% ({}) = {k:.0} cycles a sample, the plain loop {least} {}; break-even \
         fire rate {even}; {verdict} (every sample fires: {every:.0}, at most {worst:.0}; \
         the plain loop at most {long})",
        bid.kernel,
        t.ii,
        t.call,
        t.caller,
        t.fire,
        p * 100.0,
        rate.source,
        t.plain
    );
    (keep, note)
}

// TRLC-LINKS: REQ-TC-949, REQ-TC-1020, REQ-TC-1092
/// Runs the compile (`sir`, the source to its optimised module with the pass as the
/// settings say, then `back`, the module to assembly) under the gain decision: when it
/// bound loops, compiles again without the pass and keeps each kernel only when its cost
/// estimate beats the plain loop's (module docs), at the rate `fb`'s profile measured where
/// it has one; the assembly of the decision. A note on standard error per bound loop. With
/// `fb.generate` every kernel is kept (a profile run's build) and every loop recorded
/// ([`crate::clockprof::take_loops`]).
///
/// The decision first weighs what it can before any kernel search (docs/design/clocking.md
/// 4.35, `SIR_CLOCK_PRESEARCH`): the module is compiled with the searches deferred, each
/// loop bound to a stand-in for its kernel ([`clockk::deferring`]); when no loop asked for
/// a kernel that compile is the output. Otherwise the plain compile comes
/// next, and a loop the decision would refuse whatever kernel the search found
/// ([`before_search`]) is kept as it is without a search. The
/// assembly is the one the decision after the searches gives; where that depends on whether
/// a skipped search would have found a kernel (every loop refused or without a kernel, and
/// the build with nothing bound is not the plain one), the skipped loops are searched after
/// all. The searches the first compile asked for start right away in the background
/// (`SIR_CLOCK_EARLY`, [`clockk::with_early`]), on the threads the compiles before the search
/// leave; a request takes such a search's result only when it is the same search. The
/// stand-ins' compile and the plain compile run side by side ([`crate::par::beside`]).
pub fn gated(
    fb: Feedback<'_>,
    sir: impl Fn() -> Result<sir::Module, String> + Sync,
    back: impl Fn(&sir::Module) -> Result<String, String> + Sync,
) -> Result<String, String> {
    let compile = || back(&sir()?);
    if !weighs(fb) {
        return compile();
    }
    if fb.generate || !settings::not_off("SIR_CLOCK_PRESEARCH") {
        return searched(fb, &compile, (None, &Early::default()));
    }
    clockk::take_bids();
    clockk::with_early(|| {
        let (m, asks) = clockk::deferring(&sir);
        let m = m?;
        if asks.is_empty() {
            return back(&m);
        }
        // The stand-ins' compile and the plain one are independent: side by side
        // (crate::par::beside), the stand-ins' error first as one after the other.
        let (stood, plain) =
            crate::par::beside(|| back(&m), || settings::with("SIR_CLOCK", "0", compile));
        let (stood, plain) = (stood?, plain?);
        let early = before_search(&asks, (&stood, &plain), fb.profile);
        searched(fb, &compile, (Some(plain), &early))
    })
}

/// The loops the decision settles before their search ([`before_search`]): the kernels
/// (their symbols) it would refuse whatever the search found, those the search could not
/// give ([`clockk::make`] refuses them), and the note of each.
#[derive(Debug, Default)]
struct Early {
    refused: BTreeSet<String>,
    none: BTreeSet<String>,
    notes: Vec<String>,
}

impl Early {
    // TRLC-LINKS: REQ-TC-1092
    /// Every kernel whose search is skipped.
    fn skipped(&self) -> BTreeSet<String> {
        self.refused.union(&self.none).cloned().collect()
    }
}

// TRLC-LINKS: REQ-TC-949, REQ-TC-1020, REQ-TC-1092
/// The compile with the kernels of `early` skipped and the decision on the loops it bound
/// against the plain compile (`plain`, when already made).
/// Refused loops are compiled plain; when every bound loop is refused the plain compile is
/// the output.
fn searched(
    fb: Feedback<'_>,
    compile: &dyn Fn() -> Result<String, String>,
    (plain, early): (Option<String>, &Early),
) -> Result<String, String> {
    let plain_of = |p: Option<String>| match p {
        Some(p) => Ok(p),
        None => settings::with("SIR_CLOCK", "0", compile),
    };
    clockk::take_bids();
    let with = sir::clock::with_refused(early.skipped(), compile)?;
    let bids = clockk::take_bids();
    if bids.is_empty() {
        if early.refused.is_empty() {
            early
                .notes
                .iter()
                .for_each(|n| eprintln!("sharc-cc: note: {n}"));
            return Ok(with);
        }
        // Refused if found, else no kernel: the output is the plain compile or the one
        // with nothing bound, which only the search tells apart when they differ.
        let plain = plain_of(plain)?;
        if with == plain {
            early
                .notes
                .iter()
                .for_each(|n| eprintln!("sharc-cc: note: {n}"));
            return Ok(plain);
        }
        return searched(fb, compile, (Some(plain), &Early::default()));
    }
    early
        .notes
        .iter()
        .for_each(|n| eprintln!("sharc-cc: note: {n}"));
    let plain = plain_of(plain)?;
    let mut refused = refusals(&bids, (&with, &plain), fb);
    let out = if refused.len() == bids.len() {
        Ok(plain)
    } else if refused.is_empty() {
        Ok(with)
    } else {
        refused.extend(early.skipped());
        sir::clock::with_refused(refused, compile)
    };
    clockk::take_bids();
    out
}

// TRLC-LINKS: REQ-TC-1092, REQ-TC-1093
/// What the decision can settle of the loops `asks` before their searches, from the plain
/// compile `plain`, the compile with the kernels' stand-ins `stood` ([`clockk::deferring`])
/// and the profile. A loop has no cost estimate whatever kernel is found when its function's plain
/// code gives no `T` or no cost around its loop (no single hardware loop), or when its
/// exact iteration runs a loop or calls a function. A lower bound of the kernel's cost a
/// sample (its II's bound, the bound function's set-up at least the plain function's cost
/// around its loop less, the kernel's own cost a call and its way back at least nothing)
/// at no fire that is at least `T` never beats the plain loop; at every sample firing
/// (with the exact iteration's typical fire path) above the unprofiled bound times `T`
/// (4.30), at the default rate, the bound refuses it. Both use the plain loop's `T` read
/// from the listing, so neither applies to a loop whose function has a line in the profile
/// (its `T` may be measured). A stand-in's exact iteration is a kernel's but for where the
/// kernel's words are (the same instructions, other offsets), read only where the
/// kernel's instance is outside the program's (no reserve), as every kernel's then is.
/// A loop whose II bound is not below the estimate of today's code gets no kernel
/// ([`clockk::make`]). A loop's second kernel is weighed with its first, after the search.
fn before_search(
    asks: &[clockk::Ask],
    (stood, plain): (&str, &str),
    profile: Option<&Profile>,
) -> Early {
    let fp = functions(plain);
    let fs = functions(stood);
    let n = settings::number("SIR_CLOCK_BLOCK");
    let mut early = Early::default();
    for a in asks.iter().filter(|a| !a.paired) {
        let Some((refused, why)) = early_one(a, (&fs, &fp), (profile, n)) else {
            continue;
        };
        let set = if refused {
            &mut early.refused
        } else {
            &mut early.none
        };
        set.insert(a.kernel.clone());
        early
            .notes
            .push(format!("kernel {}: before the search: {why}", a.kernel));
    }
    early
}

// TRLC-LINKS: REQ-TC-1092, REQ-TC-1093
/// [`before_search`] of one loop: `Some((true, note))` refused whatever its kernel,
/// `Some((false, note))` no kernel, `None` searched.
fn early_one(
    a: &clockk::Ask,
    (fs, fp): (&BTreeMap<String, Code>, &BTreeMap<String, Code>),
    (profile, n): (Option<&Profile>, u32),
) -> Option<(bool, String)> {
    let (t, caller, exact) = match least_terms(a, (fs, fp)) {
        Ok(x) => x,
        Err(e) => {
            return Some((
                true,
                format!("no cost estimate ({e}); the loop stays plain"),
            ))
        }
    };
    if a.ii_floor == 0 {
        return None;
    }
    if a.ii_floor as usize >= a.today {
        let why = format!(
            "no kernel: II at least {} against {} instructions today",
            a.ii_floor, a.today
        );
        return Some((false, why));
    }
    if profile.is_some_and(|p| p.has_function(&a.func)) {
        return None;
    }
    unwinnable(a, (t, caller, exact), n).map(|why| (true, why))
}

// TRLC-LINKS: REQ-TC-1092, REQ-TC-1093
/// Why request `a`'s loop stays plain whatever kernel is found, from the lower bounds
/// ([`least_terms`]: the plain loop `t`, the caller's `caller`, the exact iteration's
/// `exact`) over `n` samples a call; `None` when they do not settle it.
fn unwinnable(a: &clockk::Ask, (t, caller, exact): (u32, i64, u32), n: u32) -> Option<String> {
    // A sample at no fire: II + (B + C) / n with B >= 0.
    let least = f64::from(a.ii_floor) + caller as f64 / f64::from(n.max(1));
    let plain = f64::from(t);
    let head = format!(
        "II at least {} and {caller:+} in the caller at least over {n} samples = at least \
         {least:.0} cycles a sample at no fire, the plain loop at least {t}",
        a.ii_floor
    );
    if least >= plain {
        return Some(format!("{head}: the loop stays plain at any fire rate"));
    }
    let rate = fire_rate(&a.func, n, None);
    let bound = unprofiled_bound().filter(|_| rate.unprofiled);
    let every = least + f64::from(exact);
    bound.filter(|b| every > b * plain).map(|b| {
        format!(
            "{head}; every sample firing at least {every:.0} with the exact iteration's \
             {exact}: the loop stays plain: no measured rate, and every sample firing costs \
             more than {b} times the plain loop ({:.0})",
            b * plain
        )
    })
}

// TRLC-LINKS: REQ-TC-1092
/// The lower bounds [`early_one`] weighs for request `a`, from the build with stand-ins
/// (`fs`) and the plain one (`fp`): the plain loop's least path `T`; the bound function's
/// cost around the call less the plain one's around its loop (the stand-in's: its words
/// the fewest, at the lowest offsets; at least minus the plain function's when the loop
/// was not bound to it); and the exact iteration's typical path (0 when not bound). An
/// error: no estimate (as the decision after the search has none).
fn least_terms(
    a: &clockk::Ask,
    (fs, fp): (&BTreeMap<String, Code>, &BTreeMap<String, Code>),
) -> Result<(u32, i64, u32), String> {
    let pc = get(fp, &a.func)?;
    let (t, around) = (plain_cost(pc)?.0, plain_around(pc)?);
    let bound = |s: &str| fs.get(s).filter(|c| !c.ins.is_empty() && !a.reserve);
    let exact = match bound(&a.exact) {
        Some(c) => {
            fire_paths(c, "")
                .map_err(|e| format!("the exact iteration: {e}"))?
                .typical
        }
        None => 0,
    };
    let caller = bound(&a.func)
        .and_then(|w| caller_cost(w, &a.kernel, pc).ok())
        .unwrap_or(-i64::from(around));
    Ok((t, caller, exact))
}

// TRLC-LINKS: REQ-TC-949, REQ-TC-1020
/// Whether the driver weighs bound loops: the pass on, and the decision on
/// (`SIR_CLOCK_GAIN`) or the build a profile run's.
fn weighs(fb: Feedback<'_>) -> bool {
    (settings::not_off("SIR_CLOCK_GAIN") || fb.generate) && sir::clock::enabled()
}

// TRLC-LINKS: REQ-TC-949, REQ-TC-1020
/// The kernels of `bids` the decision refuses, with a note for each bid (none in a profile
/// run's build); each loop with a key recorded for a profile run
/// ([`crate::clockprof::record`]).
fn refusals(bids: &[Bid], (with, plain): (&str, &str), fb: Feedback<'_>) -> BTreeSet<String> {
    let (fw, fp) = (functions(with), functions(plain));
    let decided = decisions(bids, (&fw, &fp), fb.profile);
    let mut refused = BTreeSet::new();
    for (b, d) in bids.iter().zip(&decided) {
        report(b, d, fb.generate);
        if !d.keep && !fb.generate {
            refused.insert(b.kernel.clone());
        }
    }
    refused
}

// TRLC-LINKS: REQ-TC-949, REQ-TC-1055
/// The decision on each of `bids`: a loop's two kernels weighed with the profile lines of
/// both, and its quiet kernel against its first ([`pair`]).
fn decisions(
    bids: &[Bid],
    code: (&BTreeMap<String, Code>, &BTreeMap<String, Code>),
    profile: Option<&Profile>,
) -> Vec<Decision> {
    let keys: Vec<Option<u64>> = bids.iter().map(|b| code_key(b, code.0, code.1)).collect();
    let found = |i: usize| profile.zip(keys[i]).map(|(p, k)| p.find(&bids[i].func, k));
    let mut decided: Vec<Decision> = (0..bids.len())
        .map(|i| {
            let f = partner(bids, i).map_or(found(i), |j| joined(found(i), found(j)));
            decide(&bids[i], code, (keys[i], f))
        })
        .collect();
    for i in 0..bids.len() {
        let first = partner(bids, i).filter(|_| bids[i].pairs_with.is_some());
        if let Some(j) = first {
            let leave = (bids[i].leaves).then(|| hand_offs((found(i), found(j)), &decided[i]));
            decided[i] = pair(decided[i].clone(), (&decided[j], leave));
        }
    }
    decided
}

// TRLC-LINKS: REQ-TC-1055
/// The loop's other kernel of bid `i`: its first for a quiet kernel, its quiet one for a
/// first (clocking.md 4.33).
fn partner(bids: &[Bid], i: usize) -> Option<usize> {
    let b = &bids[i];
    bids.iter().position(|o| match &b.pairs_with {
        Some(first) => &o.kernel == first,
        None => o.pairs_with.as_ref() == Some(&b.kernel),
    })
}

// TRLC-LINKS: REQ-TC-949, REQ-TC-1020
/// Prints the note of decision `d` on `b` and records its loop for a profile run.
fn report(b: &Bid, d: &Decision, generate: bool) {
    if generate {
        clockprof::kept();
    }
    let run = match (generate, d.key) {
        (true, Some(k)) => format!("; profile key {k:016x}, kept for the profile run"),
        (true, None) => "; kept for the profile run".to_string(),
        _ => String::new(),
    };
    eprintln!("sharc-cc: note: {}{run}", d.note);
    if let Some(key) = d.key {
        clockprof::record(Loop {
            func: b.func.clone(),
            kernel: b.kernel.clone(),
            routine: b.routine.clone(),
            exact: b.exact.clone(),
            key,
        });
    }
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
        assert_eq!(plain_cost(c), Ok((4, Some(7))));
        // The longest path: the three increments too.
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

    // TRLC-LINKS: REQ-TC-949, REQ-TC-1001
    #[test]
    fn the_decision_weighs_fires_and_calls() {
        let t = Terms {
            ii: 95,
            call: 230,
            call_max: 465,
            caller: 470,
            fire: 900,
            back: 40,
            fire_max: 2100,
            plain: 163,
            plain_max: Some(1000),
        };
        // 95 + (230 + 470) / 16 + 0.125 * 900 = 251.25 > 163: plain; break-even
        // (163 - 138.75) / 900.
        assert!((t.kernel(16, 0.125) - 251.25).abs() < 1e-9);
        let e = t.break_even(16).unwrap();
        assert!((e - 0.026_944).abs() < 1e-4);
        // Over 32 samples a call the caller's share halves: 95 + 21.875 = 116.875.
        assert!((t.kernel(32, 0.0) - 116.875).abs() < 1e-9);
        let slow = Terms { ii: 292, ..t };
        assert_eq!(slow.break_even(16), None);
    }

    /// A kernel as the binder emits it: an entry with a rare forced path, the loop with
    /// a guard that calls a local fire block, a drain, and the fire block that calls the
    /// routine and goes back to the dispatch.
    const KERNEL: &str = "\
_k:
    R0 = 1;
.L_k_dispatch:
    R1 = R0;
    IF LT JUMP .L_k_forced;
    R2 = 2;
    LCNTR = R4, DO .L_k_end UNTIL LCE;
    R5 = R5 + 1;
    IF LE CALL .L_k_fire;
.L_k_end: R6 = R6 + 1;
    R7 = 7;
.L_k_done:
    RTS;
.L_k_fire:
    R4 = CURLCNTR;
    CALL _k_cold;
    POP LOOP, POP PCSTK;
    JUMP .L_k_dispatch;
.L_k_forced:
    R8 = 8;
    R9 = 9;
    CALL _k_cold;
    JUMP .L_k_done;
";

    // TRLC-LINKS: REQ-TC-1000, REQ-TC-1001
    #[test]
    fn a_call_takes_the_kernel_s_common_path_and_a_fire_its_way_back() {
        let f = functions(KERNEL);
        let k = &f["_k"];
        // Entry, dispatch (R1, the test, R2, the DO), then R7 and the return; 15
        // instructions outside the loop, each once.
        assert_eq!(call_cost(k), Ok((7, 15)));
        // The fire block (four) and the dispatch's four to the DO.
        assert_eq!(reentry(k), Ok(8));
    }

    // TRLC-LINKS: REQ-TC-1000, REQ-TC-1035
    #[test]
    fn a_call_guard_s_fire_returns_into_the_loop() {
        // The call guard calls its routine (a function) from the loop and goes on there.
        let f = functions(
            "\
_k:
    LCNTR = R4, DO .L_k_end UNTIL LCE;
    R5 = R5 + 1;
    IF LE CALL _k_cold;
.L_k_end: R6 = R6 + 1;
    RTS;
",
        );
        assert_eq!(reentry(&f["_k"]), Ok(1));
    }

    // TRLC-LINKS: REQ-TC-1000
    #[test]
    fn a_fire_to_first_order_leaves_the_cheapest_path_once() {
        // Two groups: each tested, its work skipped when it did not change.
        let f = functions(
            "_e:\n    R0 = 1;\n    IF EQ JUMP .L_e_1;\n    R1 = 1;\n    R1 = 2;\n    R1 = 3;\n\
             .L_e_1:\n    COMP(R2, R0);\n    IF EQ JUMP .L_e_2;\n    R3 = 1;\n    R3 = 2;\n\
             .L_e_2:\n    RTS;\n",
        );
        let p = fire_paths(&f["_e"], "").unwrap();
        // No group: R0, the jump, the compare, the jump, the return (5); the costlier
        // group alone adds its three; both add five.
        assert_eq!(
            p,
            FirePaths {
                typical: 8,
                longest: 10
            }
        );
    }

    // TRLC-LINKS: REQ-TC-1001
    #[test]
    fn a_sharc_plus_call_comes_back_after_its_slots() {
        let f = functions(
            "_f:\n    R0 = 1;\n    JUMP _k (DB);\n    DM(I7, M7) = R2;\n    DM(I7, M7) = PC;\n\
             R1 = 2;\n    RTS;\n",
        );
        let c = &f["_f"];
        assert!(jump_call(c, 1) && !jump_call(c, 5));
        // Every instruction runs: the call returns to R1.
        assert_eq!(through(&collapsed(c), 1), Some(6));
        assert!(longest(c, "").is_err());
        assert_eq!(longest(c, "_k"), Ok(6));
    }

    // TRLC-LINKS: REQ-TC-1001
    #[test]
    fn the_caller_s_share_is_its_path_around_the_call_less_the_plain_one() {
        let with = functions(
            "_f:\n    R0 = 1;\n    R1 = 2;\n    CJUMP _k (DB);\n    NOP;\n    NOP;\n    R2 = 3;\n    RTS;\n",
        );
        let plain = functions(PLAIN);
        // Six around the call (the jump's slots run, R2, the return): seven instructions;
        // the plain function: R0, the DO, then the return and its slots (one loop).
        assert_eq!(caller_cost(&with["_f"], "_k", &plain["_f"]), Ok(7 - 5));
    }

    // TRLC-LINKS: REQ-TC-1055
    #[test]
    fn a_quiet_kernel_is_weighed_against_its_first() {
        let first = Terms {
            ii: 86,
            call: 230,
            call_max: 465,
            caller: 470,
            fire: 700,
            back: 40,
            fire_max: 2100,
            plain: 190,
            plain_max: Some(1000),
        };
        let rate = Rate {
            p: 0.04,
            n: 32,
            source: "test".into(),
            measured: None,
            unprofiled: false,
        };
        let decided = |keep, t: Terms| Decision {
            keep,
            note: String::new(),
            key: None,
            weighed: Some((t, rate.clone())),
        };
        let quiet = Terms { ii: 75, ..first };
        // Cheaper at the rate and when every sample fires: kept with its first only.
        let pair = |q, f: &Decision| pair(q, (f, None));
        assert!(pair(decided(true, quiet), &decided(true, first)).keep);
        assert!(!pair(decided(true, quiet), &decided(false, first)).keep);
        // Its fires cost more: refused, though its II is lower.
        let dear = Terms { fire: 900, ..quiet };
        assert!(!pair(decided(true, dear), &decided(true, first)).keep);
        // No estimate for either: refused.
        let none = Decision {
            weighed: None,
            ..decided(true, quiet)
        };
        assert!(!pair(none, &decided(true, first)).keep);
    }

    // TRLC-LINKS: REQ-TC-1104
    /// A quiet kernel that leaves pays a call of its first kernel at its own fire rate (at
    /// most once a call): kept when it is rare, refused when it fires on every call.
    #[test]
    fn a_leaving_quiet_kernel_pays_its_hand_off() {
        let first = Terms {
            ii: 86,
            call: 230,
            call_max: 465,
            caller: 470,
            fire: 700,
            back: 40,
            fire_max: 2100,
            plain: 190,
            plain_max: Some(1000),
        };
        let rate = Rate {
            p: 0.04,
            n: 32,
            source: "test".into(),
            measured: None,
            unprofiled: false,
        };
        let decided = |t: Terms| Decision {
            keep: true,
            note: String::new(),
            key: None,
            weighed: Some((t, rate.clone())),
        };
        let quiet = Terms { ii: 80, ..first };
        assert!((hand_off(&first, (32, 0.004)) - 2.8).abs() < 1e-9);
        assert!((hand_off(&first, (32, 1.0)) - 700.0 / 32.0).abs() < 1e-9);
        assert!(pair(decided(quiet), (&decided(first), Some(0.004))).keep);
        assert!(!pair(decided(quiet), (&decided(first), Some(0.5))).keep);
    }

    // TRLC-LINKS: REQ-TC-1055
    #[test]
    fn the_lines_of_two_kernels_add_up() {
        let e = |fires, calls, fire_cycles| Entry {
            samples: 4096,
            fires,
            calls,
            plain_cycles: 800_000,
            fire_cycles,
        };
        let j = joined(
            Some(Found::Measured(e(134, 112, 90_000))),
            Some(Found::Measured(e(30, 16, 13_000))),
        );
        assert_eq!(j, Some(Found::Measured(e(164, 128, 103_000))));
        let one = joined(
            Some(Found::NotRun),
            Some(Found::Measured(e(30, 16, 13_000))),
        );
        assert_eq!(one, Some(Found::Measured(e(30, 16, 13_000))));
    }
}
