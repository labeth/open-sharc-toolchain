// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Concrete replay of a solver model in the reference interpreter.
//!
//! A model is only reported as a counterexample when both functions, run in
//! [`sir::Interp`] on the model's arguments and initial memory words, give a different
//! return value, memory word, or trap. Otherwise the verdict is `Unconfirmed`: the difference
//! may come from the abstraction (uninterpreted floats or calls), but the replay runs one
//! callee and one input only, so it does not show that the pass is right. The source runs with
//! the checks of the producer's promises (`sir::facts`): a pass may rely on them (`noalias`,
//! `ronly`, ...), so a model that breaks one is `Unconfirmed` too, never a counterexample.
//!
//! External functions have no body in the interpreter: both runs call the same stand-in for
//! each ([`crate::callees`]). When the runs with the module's own callees show no difference,
//! two more have a stand-in for every function called, one that changes memory: a caller has to
//! be right for that callee too, and it shows a load that was moved past a call. Two runs that both stop before their end (an
//! unmodelled callee, fuel, stack depth) compare states in the middle of a run, which a
//! correct pass may change (a store sunk past a call): that model is `Unconfirmed`.

use crate::callees::{hook_externs, Written};
use crate::{Cex, Pair, Side, Verdict};
use sir::interp::{Interp, Layout, Trap, Val};
use sir::{Function, Module, Space};
use sir_smt::term::Op;
use sir_smt::{Ctx, T};
use std::collections::BTreeSet;

// TRLC-LINKS: REQ-TC-100
/// Reads of the initial memories `(dm0, pm0)` reachable from `roots`: (space, address
/// term, value term).
pub fn initial_reads(c: &Ctx, roots: &[T], mems: (T, T)) -> Vec<(Space, T, T)> {
    let mut seen: BTreeSet<T> = BTreeSet::new();
    let mut stack: Vec<T> = roots.to_vec();
    let mut out = Vec::new();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        out.extend(initial_read(c, t, mems));
        stack.extend(c.args(t).iter().copied());
    }
    out
}

// TRLC-LINKS: REQ-TC-100
/// `t` as a read of an initial memory.
fn initial_read(c: &Ctx, t: T, mems: (T, T)) -> Option<(Space, T, T)> {
    if !matches!(c.op(t), Op::Select) {
        return None;
    }
    let m = c.args(t)[0];
    let space = if m == mems.0 {
        Space::Dm
    } else if m == mems.1 {
        Space::Pm
    } else {
        return None;
    };
    Some((space, c.args(t)[1], t))
}

/// What a concrete run produced, and the lowest stack address it used.
#[derive(Debug, PartialEq)]
struct Run {
    result: Result<Option<Val>, Trap>,
    words: Vec<(Space, u32, u32)>,
    low: u32,
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101, REQ-TC-154, REQ-TC-550
/// Runs one side on the model; `facts`: with the checks of the producer's promises (the
/// source side: a model that breaks one is no calling context the producer allows). The
/// external functions change `written`.
fn run(
    side: Side,
    (cex, probe, written): (&Cex, &[(Space, u32)], &Written),
    (layout, facts): (&Layout, bool),
) -> Run {
    let mut it = Interp::with_layout(side.m, layout.clone());
    it.fuel = 5_000_000;
    hook_externs(&mut it, side.m, written);
    if facts {
        it.enable_fact_checks();
    }
    for (s, a, v) in &cex.mem {
        it.mem(*s).write(*a, *v);
    }
    let result = it.call(&side.f.name, &cex.args);
    let words = probe
        .iter()
        .map(|(s, a)| (*s, *a, it.mem(*s).read(*a)))
        .collect();
    Run {
        result,
        words,
        low: it.sp_low,
    }
}

// TRLC-LINKS: REQ-TC-550
/// Whether a run stopped before its end for a reason of the replay, not of the program: a
/// callee the interpreter cannot run, its fuel or stack depth.
fn stopped(r: &Result<Option<Val>, Trap>) -> bool {
    matches!(
        r,
        Err(Trap::UnknownFunction(_)
            | Trap::UnknownSymbol(_)
            | Trap::OutOfFuel
            | Trap::StackOverflow)
    )
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101
/// The words to compare: those the model reads, every global word (small modules; caps
/// the cost), and the address the solver found different.
fn probe_words(m: &Module, cex: &Cex) -> Vec<(Space, u32)> {
    let mut probe: Vec<(Space, u32)> = cex.mem.iter().map(|(s, a, _)| (*s, *a)).collect();
    let it = Interp::new(m);
    for g in &m.globals {
        if let Some(&(s, a)) = it.symbols.get(&g.name) {
            probe.extend((0..g.words.min(4096)).map(|k| (s, a + k)));
        }
    }
    if let Some(a) = cex.addr {
        probe.push((Space::Dm, a));
        probe.push((Space::Pm, a));
    }
    probe.sort();
    probe.dedup();
    probe
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101
/// Interpreter layouts to replay in, by stack top: the model's frame pointer first, then
/// the default stack top and the middle of the stack region (an input of the model may
/// point where the interpreter's frame lies for one top but not for another).
fn layouts(cex: &Cex) -> Vec<Layout> {
    let d = Layout::default();
    let bottom = d.stack_top - d.stack_words;
    let mut tops: Vec<u32> = cex.fp.into_iter().collect();
    tops.extend([d.stack_top, bottom + d.stack_words / 2]);
    let mut seen = BTreeSet::new();
    tops.into_iter()
        .filter(|t| *t > bottom && *t <= d.stack_top && seen.insert(*t))
        .map(|t| Layout {
            stack_top: t,
            stack_words: t - bottom,
            ..d.clone()
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101
/// Whether an input of the model (an argument, an initial memory address or word) lies
/// in the stack words `low..top` the runs used: a caller cannot hold a pointer into a
/// frame that does not exist yet, so such a replay is not a valid calling context.
fn inputs_alias(cex: &Cex, low: u32, top: u32) -> bool {
    let inside = |v: u32| v >= low && v < top;
    let args = cex
        .args
        .iter()
        .any(|a| matches!(a, Val::W(v) if inside(*v)));
    let mem = cex
        .mem
        .iter()
        .any(|(s, a, v)| (*s == Space::Dm && inside(*a)) || inside(*v));
    args || mem
}

// ENGMODEL-LINKS: STATE-TV-REPLAYING, TR-TV-REPLAY-CONFIRMS, TR-TV-REPLAY-REFUTES, STATE-TV-UNCONFIRMED, EVT-SM-TV-REPLAY-DIFFERS, EVT-SM-TV-REPLAY-AGREES
// TRLC-LINKS: REQ-TC-100, REQ-TC-101, REQ-TC-550
/// Replays the model on both functions, with the module's own callees and then with callees
/// that change memory; a confirmed difference is a counterexample.
pub fn confirm(p: Pair, cex: Cex) -> Verdict {
    // The function names must resolve in their modules: run the given bodies under the
    // module's name for them.
    let own = [p.before, p.after].map(|side| {
        let mut m = side.m.clone();
        put(&mut m, side.f);
        m
    });
    let probe = probe_words(&own[0], &cex);
    let differs = |modules: &[Module; 2], written: &Written| {
        let sides = [(&modules[0], p.before.f), (&modules[1], p.after.f)];
        let sides = sides.map(|(m, f)| Side { m, f });
        difference(sides, (&cex, &probe, written))
    };
    let shown = differs(&own, &Written::default()).or_else(|why| {
        let written = Written::new(&own[0], p.before.f, (&cex.args, &probe)).ok_or(why.clone())?;
        let outside = own.map(|m| crate::callees::outside(&m, &p.before.f.name));
        let shown = differs(&outside, &written).map_err(|_| why);
        shown.map(|(what, top)| (format!("{what} (with callees that change memory)"), top))
    });
    match shown {
        Ok((what, top)) => {
            let fp = Some(top);
            Verdict::Counterexample(Box::new(Cex { fp, what, ..cex }))
        }
        Err(why) => Verdict::Unconfirmed(why, Box::new(cex)),
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101, REQ-TC-550
/// What differs between the runs of the source and of the result, and the stack top of these
/// runs; otherwise why they show nothing.
fn difference(
    [before, after]: [Side; 2],
    on: (&Cex, &[(Space, u32)], &Written),
) -> Result<(String, u32), String> {
    for layout in layouts(on.0) {
        let rb = run(before, on, (&layout, true));
        let ra = run(after, on, (&layout, false));
        let top = layout.stack_top;
        if inputs_alias(on.0, rb.low.min(ra.low), top) {
            continue;
        }
        if let Some(why) = source_refutes(&rb) {
            return Err(why);
        }
        if stopped(&rb.result) && stopped(&ra.result) {
            let (b, a) = (&rb.result, &ra.result);
            return Err(format!("neither run reaches its end: {b:?}, {a:?}"));
        }
        let what = describe(&rb, &ra, top);
        return match what.is_empty() {
            true => Err("both runs give the same".into()),
            false => Ok((what, top)),
        };
    }
    Err("the inputs point into the interpreter's stack frame".into())
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101, REQ-TC-154
/// Why the source run `rb` is no valid execution of the model: it reaches `unreachable`, or
/// it breaks a producer promise (sir::facts) that the pass may rely on.
fn source_refutes(rb: &Run) -> Option<String> {
    match &rb.result {
        Err(Trap::Unreachable(_)) => Some("the source reaches unreachable".into()),
        Err(Trap::Fact(f)) => Some(format!(
            "it breaks a producer promise the pass may rely on: {f}"
        )),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101
/// What differs between two runs below stack top `top` (the result and up to five
/// words), empty when nothing does. The stack words the runs used are dead after the
/// return and not compared, and neither is a result or word whose source value points
/// into the source run's dead stack (a dangling pointer is indeterminate; the layouts of
/// the two frames differ).
fn describe(rb: &Run, ra: &Run, top: u32) -> String {
    let dead = |v: u32| v >= rb.low && v < top;
    let low = rb.low.min(ra.low);
    let mut what = Vec::new();
    let same_result = match (&rb.result, &ra.result) {
        (Ok(Some(Val::W(x))), Ok(Some(_))) if dead(*x) => true,
        (x, y) => x == y,
    };
    if !same_result {
        what.push(format!(
            "before returns {:x?}, after returns {:x?}",
            rb.result, ra.result
        ));
    }
    let differ = |x: &&(Space, u32, u32), y: &&(Space, u32, u32)| {
        let in_stack = x.0 == Space::Dm && x.1 >= low && x.1 < top;
        x != y && !in_stack && !dead(x.2)
    };
    for (x, y) in rb.words.iter().zip(&ra.words).filter(|(x, y)| differ(x, y)) {
        what.push(format!(
            "{}[0x{:x}]: before 0x{:x}, after 0x{:x}",
            x.0.name(),
            x.1,
            x.2,
            y.2
        ));
        if what.len() > 4 {
            break;
        }
    }
    what.join("; ")
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101
fn put(m: &mut Module, f: &Function) {
    match m.funcs.iter_mut().find(|g| g.name == f.name) {
        Some(g) => *g = f.clone(),
        None => m.funcs.push(f.clone()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-550
    #[test]
    fn only_replay_limits_count_as_stopped_runs() {
        assert!(stopped(&Err(Trap::UnknownFunction("_f".into()))));
        assert!(stopped(&Err(Trap::OutOfFuel)));
        assert!(!stopped(&Err(Trap::Intrinsic("trap".into()))));
        assert!(!stopped(&Ok(None)));
    }
}
