// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Concrete replay of a solver model in the reference interpreter.
//!
//! A model is only reported as a counterexample when both functions, run in
//! [`sir::Interp`] on the model's arguments and initial memory words, give a different
//! return value, memory word, or trap. Otherwise the difference came from the abstraction
//! (uninterpreted floats or calls) and the verdict is `Unknown`. The source runs with the
//! checks of the producer's promises (`sir::facts`): a pass may rely on them (`noalias`,
//! `ronly`, ...), so a model that breaks one is reported as `Unknown`, never as a
//! counterexample.
//!
//! External functions have no body in the interpreter. Both runs call the same host stand-in
//! for each ([`hook_externs`]): a function of its arguments only that leaves memory alone,
//! one of the callees the encoding's uninterpreted calls stand for, so a run goes on past
//! the call instead of stopping there. Two runs that both stop before their end (an
//! unmodelled callee, fuel, stack depth) compare states in the middle of a run, which a
//! correct pass may change (a store sunk past a call): that model is `Unknown`.

use crate::{Cex, Pair, Side, Verdict};
use sir::interp::{Interp, Layout, Trap, Val};
use sir::{Extern, Function, Module, Space, Type};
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
/// source side: a model that breaks one is no calling context the producer allows).
fn run(side: Side, (cex, probe): (&Cex, &[(Space, u32)]), (layout, facts): (&Layout, bool)) -> Run {
    let mut it = Interp::with_layout(side.m, layout.clone());
    it.fuel = 5_000_000;
    hook_externs(&mut it, side.m);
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
/// Gives every external function of `m` with a word or double-word result (or none) a host
/// stand-in: its result is hashed from its name and arguments ([`stand_in`]), and it reads
/// and writes no memory.
fn hook_externs(it: &mut Interp, m: &Module) {
    for e in &m.externs {
        let Extern::Func(name, sig) = e else { continue };
        let Some(ret) = stand_in_type(sig.ret) else {
            continue;
        };
        let key = name.clone();
        it.hook(
            name,
            Box::new(move |_, _, args| Ok(ret.map(|t| stand_in(t, &key, args)))),
        );
    }
}

// TRLC-LINKS: REQ-TC-550
/// The result types a stand-in can return (`Some(None)`: no result). Pointers are left out (a
/// made-up address is no object the caller may use), and so are accumulators, circular
/// pointers and lane pairs (no libm or runtime function returns one).
fn stand_in_type(ret: Option<Type>) -> Option<Option<Type>> {
    match ret {
        None => Some(None),
        Some(Type::Ptr(_) | Type::Acc | Type::Circ(_) | Type::V2(_)) => None,
        Some(t) => Some(Some(t)),
    }
}

// TRLC-LINKS: REQ-TC-550
/// The stand-in result of type `t` of external function `name` on `args`: a hash of both
/// (the same on both sides), a finite float of magnitude in [0.5, 1) for float types (so it
/// does not hide later differences behind a NaN).
fn stand_in(t: Type, name: &str, args: &[Val]) -> Val {
    use std::hash::{Hash, Hasher};
    let mut hs = std::collections::hash_map::DefaultHasher::new();
    (name, format!("{:?}", args)).hash(&mut hs);
    let h = hs.finish();
    let f32_bits = (h as u32 & 0x807F_FFFF) | 0x3F00_0000;
    match t {
        Type::I1 => Val::W(h as u32 & 1),
        Type::F32 => Val::W(f32_bits),
        Type::F40 | Type::N40 => Val::D((u64::from(f32_bits) << 8) | (h >> 56)),
        Type::F64 => Val::D((h & 0x800F_FFFF_FFFF_FFFF) | 0x3FE0_0000_0000_0000),
        Type::I64 | Type::U64 => Val::D(h),
        _ => Val::W(h as u32),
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

// ENGMODEL-LINKS: STATE-TV-REPLAYING, TR-TV-REPLAY-CONFIRMS, TR-TV-REPLAY-REFUTES, EVT-SM-TV-REPLAY-DIFFERS, EVT-SM-TV-REPLAY-AGREES
// TRLC-LINKS: REQ-TC-100, REQ-TC-101, REQ-TC-550
/// Replays the model on both functions; a confirmed difference is a counterexample.
pub fn confirm(p: Pair, cex: Cex) -> Verdict {
    // The function names must resolve in their modules: run the given bodies under the
    // module's name for them.
    let mut mb2 = p.before.m.clone();
    put(&mut mb2, p.before.f);
    let mut ma2 = p.after.m.clone();
    put(&mut ma2, p.after.f);
    let probe = probe_words(&mb2, &cex);
    let before = Side {
        m: &mb2,
        f: p.before.f,
    };
    let after = Side {
        m: &ma2,
        f: p.after.f,
    };
    for layout in layouts(&cex) {
        let rb = run(before, (&cex, &probe), (&layout, true));
        let ra = run(after, (&cex, &probe), (&layout, false));
        let top = layout.stack_top;
        if inputs_alias(&cex, rb.low.min(ra.low), top) {
            continue;
        }
        if let Some(v) = source_refutes(&rb, &cex) {
            return v;
        }
        if stopped(&rb.result) && stopped(&ra.result) {
            return Verdict::Unknown(format!(
                "solver model not confirmed (neither run reaches its end: {:?}, {:?}): {}",
                rb.result, ra.result, cex.what
            ));
        }
        let what = describe(&rb, &ra, top);
        if what.is_empty() {
            return Verdict::Unknown(format!(
                "solver model not confirmed by the interpreter (abstraction of floats/calls): {}",
                cex.what
            ));
        }
        let mut cex = cex;
        cex.what = what;
        cex.fp = Some(top);
        return Verdict::Counterexample(Box::new(cex));
    }
    Verdict::Unknown(format!(
        "solver model not replayable (its inputs point into the interpreter's stack frame): {}",
        cex.what
    ))
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101, REQ-TC-154
/// Why the source run `rb` is no valid execution of the model: it reaches `unreachable`, or
/// it breaks a producer promise (sir::facts) that the pass may rely on.
fn source_refutes(rb: &Run, cex: &Cex) -> Option<Verdict> {
    let why = match &rb.result {
        Err(Trap::Unreachable(_)) => "the source reaches unreachable".to_string(),
        Err(Trap::Fact(f)) => format!("it breaks a producer promise the pass may rely on: {}", f),
        _ => return None,
    };
    Some(Verdict::Unknown(format!(
        "solver model not confirmed ({}): {}",
        why, cex.what
    )))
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
    fn stand_ins_are_functions_of_their_arguments_with_finite_floats() {
        let a = [Val::W(7)];
        assert_eq!(
            stand_in(Type::F32, "_sinf", &a),
            stand_in(Type::F32, "_sinf", &a)
        );
        for k in 0..64 {
            let x = f32::from_bits(stand_in(Type::F32, "_sinf", &[Val::W(k)]).w());
            assert!(x.is_finite() && (0.5..1.0).contains(&x.abs()), "{x}");
            let d = f64::from_bits(stand_in(Type::F64, "_sin", &[Val::W(k)]).d());
            assert!(d.is_finite() && (0.5..1.0).contains(&d.abs()), "{d}");
        }
        assert_eq!(stand_in_type(Some(Type::Ptr(Space::Dm))), None);
        assert_eq!(stand_in_type(None), Some(None));
    }

    // TRLC-LINKS: REQ-TC-550
    #[test]
    fn only_replay_limits_count_as_stopped_runs() {
        assert!(stopped(&Err(Trap::UnknownFunction("_f".into()))));
        assert!(stopped(&Err(Trap::OutOfFuel)));
        assert!(!stopped(&Err(Trap::Intrinsic("trap".into()))));
        assert!(!stopped(&Ok(None)));
    }
}
