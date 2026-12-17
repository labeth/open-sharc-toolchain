// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! One kernel per mode (docs/design/clocking.md 4.33, REQ-TC-1050..1058).
//!
//! A frozen value (clocking.md 4.14) is computed at the edges from the mode words and a
//! guess of every compare it reads; its *level test* (a flip test, [`super::table::flip`])
//! fires when a guessed compare changes its truth while the compare matters, and it
//! matters only under a condition on the mode words (the guess's `on`). The **modes** of a
//! loop are those conditions: the frozen words the level tests read, joined into one mode
//! condition `on`. While `on` is false no level test is needed, and the guard of the plan
//! without them is still a superset of the exact rows.
//!
//! The **quiet plan** is the plan with its level tests dropped and one *force* in their
//! place: a test without a difference whose value is a coefficient word, `-1.0` while `on`
//! holds and `+inf` else (the force of clocking.md 4.9). Its hot path, words and stores
//! are the plan's; only the guard differs. It is sound in every mode, not only while the
//! modes are off: while `on` holds its guard fires on every iteration, so the routine runs
//! the exact iteration. The obligation of each dropped test (in the ledger, REQ-TC-1052)
//! is "the test is needed and the force is above zero" never holds.
//!
//! The binding (clocking.md 4.33) gives the loop two kernels: the quiet plan's while the
//! modes are off at the call's entry, the plan's (with its level tests) else. Which one runs
//! is a question of cost only: either one is exact in every mode.

use super::expr::Dag;
use super::plan::Plan;
use super::table::{self, Coef, KTest, ModeConj, ModeDnf, Sink, Src};
use crate::ir::*;

/// `-1.0`, the force while a mode is on.
const MINUS_ONE: u32 = 0xBF80_0000;
/// `+inf`, the force while every mode is off.
const INF: u32 = 0x7F80_0000;

// TRLC-LINKS: REQ-TC-1050
/// How many kernels a clocked loop gets (`SIR_CLOCK_MODES`): 0 one (today's), 1 the quiet
/// kernel beside the plan's, 2 the quiet kernel alone (a measuring setting: the exact
/// iteration on every sample while a mode is on).
pub(crate) fn setting() -> u32 {
    super::settings::number("SIR_CLOCK_MODES")
}

/// A plan split by its modes.
pub(crate) struct Quiet {
    /// The plan without its level tests, with the force in their place.
    pub plan: Plan,
    /// The modes: the condition on the frozen words under which a level test is needed.
    pub on: ModeDnf,
    /// The force's coefficient word: its bit 31 is set exactly while `on` holds (`-1.0`,
    /// else `+inf`), so it is the quiet kernel's leave word (clocking.md 4.36, REQ-TC-1102)
    /// and a leave needs no obligation beyond the force's own.
    pub force_word: u32,
}

// TRLC-LINKS: REQ-TC-1050
/// The mode condition under which level test `t` is needed: the condition of the cases of
/// its words (a flip test's words are its sign and the product of its edge side, both on
/// while the compare matters and off else). `None` for a test that is not a flip test.
pub(crate) fn need(t: &KTest) -> Option<ModeDnf> {
    if !t.rows.is_empty() || t.diffs.is_empty() || t.coefs.is_empty() {
        return None;
    }
    let mut on = ModeDnf::new();
    for c in &t.coefs {
        for (cond, _) in &c.cases {
            on.extend(cond.iter().cloned());
        }
    }
    Some(on)
}

// TRLC-LINKS: REQ-TC-1051
/// The force of the quiet plan: `-1.0` while `on` holds, `+inf` else.
fn force(on: &ModeDnf) -> KTest {
    KTest {
        coefs: vec![Coef {
            cases: vec![(on.clone(), Src::Bits(MINUS_ONE))],
            off: INF,
        }],
        diffs: Vec::new(),
        rows: Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-1052
/// The obligation of dropping a level test needed under `need` from a guard with `force`:
/// for any mode words, "the test is needed and the force is above zero" (so the guard
/// would not fire while the test may have to).
pub(crate) fn drop_obligation(dag: &Dag, (need, force): (&ModeDnf, &KTest)) -> Function {
    let mut ob = table::Ob::new(dag);
    let cv: Vec<Value> = force
        .coefs
        .iter()
        .map(|c| table::coef_value(&mut ob, c))
        .collect();
    let v = table::test_value(&mut ob, force, &cv);
    let mut bad = table::quiet(&mut ob, &[v]);
    let on = table::mode_cond(&mut ob, need);
    bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![bad, on]);
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-1052
/// The obligation of dropping a level test from the quiet plan of a loop with `n` modes
/// (`n` integer mode words, one level test needed while each is not zero), as
/// [`quiet`] builds it: the template the ledger holds for loops of 1 to 8 modes
/// (each loop's own obligations are recorded when it is compiled in update mode).
///
/// # Panics
///
/// When `n` is 0.
pub fn drop_obligation_of(n: usize) -> Function {
    assert!(n > 0, "clock: a loop with at least one mode");
    let mut dag = Dag::default();
    let words: Vec<_> = (0..n as u32).map(|k| dag.word(k, Type::I32)).collect();
    let lit = |w| ModeConj::from([(w, true)]);
    let on: ModeDnf = words.iter().map(|w| lit(*w)).collect();
    let need = ModeDnf::from([lit(words[0])]);
    drop_obligation(&dag, (&need, &force(&on)))
}

// TRLC-LINKS: REQ-TC-1050, REQ-TC-1051, REQ-TC-1052
/// The quiet plan of `plan`, or why there is none: no level tests, a level test needed in
/// every mode, or a dropped test whose obligation is not discharged.
pub(crate) fn quiet(plan: &Plan) -> Result<Quiet, String> {
    let (first, needs, on) = modes_of(plan)?;
    let force = force(&on);
    if !needs.iter().all(|need| dropped(&plan.dag, (need, &force))) {
        return Err("dropping a level test is not proved".into());
    }
    Ok(Quiet {
        plan: without(plan, first, force),
        on,
        force_word: force_at(plan, first),
    })
}

// TRLC-LINKS: REQ-TC-1052
/// Whether the ledger discharges dropping a level test needed in the modes `need` for
/// `force` ([`drop_obligation`]); the obligation printed when not, under
/// `SIR_CLOCK_TRACE=2`.
fn dropped(dag: &Dag, (need, force): (&ModeDnf, &KTest)) -> bool {
    let ob = drop_obligation(dag, (need, force));
    let ok = table::proved(&ob);
    if !ok && std::env::var("SIR_CLOCK_TRACE").is_ok_and(|v| v == "2") {
        eprintln!("clock: dropping a level test not proved:\n{ob}");
    }
    ok
}

/// Where the level tests of `plan` start, the modes each is needed in, and their union.
type Modes = (usize, Vec<ModeDnf>, ModeDnf);

// TRLC-LINKS: REQ-TC-1050, REQ-TC-1051
/// The modes of `plan`'s level tests ([`Modes`]), or why it has no quiet plan.
fn modes_of(plan: &Plan) -> Result<Modes, String> {
    let n = plan.tests.len();
    if plan.levels == 0 || plan.levels > n {
        return Err("no level tests".into());
    }
    if !plan.rows.is_empty() {
        return Err("rows beside the tests".into());
    }
    let first = n - plan.levels;
    let needs: Vec<ModeDnf> = plan.tests[first..]
        .iter()
        .map(need)
        .collect::<Option<_>>()
        .ok_or("a level test that is not a flip test")?;
    let on: ModeDnf = needs.iter().flatten().cloned().collect();
    if on.is_empty() || on.iter().any(ModeConj::is_empty) {
        return Err("a level test is needed in every mode".into());
    }
    Ok((first, needs, on))
}

// TRLC-LINKS: REQ-TC-1050, REQ-TC-1102
/// The force's coefficient word in [`without`]: after the words and the kept tests' words.
fn force_at(plan: &Plan, first: usize) -> u32 {
    let kept = &plan.tests[..first];
    plan.words.len() as u32 + kept.iter().map(|t| t.coefs.len() as u32).sum::<u32>()
}

// TRLC-LINKS: REQ-TC-1050
/// `plan` with its tests from `first` on (the level tests) replaced by `force`; the
/// force's coefficient word after the kept tests' words.
fn without(plan: &Plan, first: usize, force: KTest) -> Plan {
    let mut dag = plan.dag.clone();
    let kept = &plan.tests[..first];
    let at = force_at(plan, first);
    let mut test_vals = plan.test_vals[..first].to_vec();
    test_vals.extend(table::test_nodes(
        &mut dag,
        std::slice::from_ref(&force),
        at,
    ));
    let mut tests = kept.to_vec();
    tests.push(force);
    Plan {
        dag,
        rows: Vec::new(),
        tests,
        levels: 0,
        test_vals,
        words: plan.words.clone(),
        stores: plan.stores.clone(),
        carried: plan.carried.clone(),
        outs: plan.outs.clone(),
        shadows: plan.shadows.clone(),
        assumed: plan.assumed,
        hoisted: plan.hoisted,
        deadline: plan.deadline.clone(),
        budget: plan.budget,
        lazy_counters: plan.lazy_counters.clone(),
        lazy_latches: plan.lazy_latches.clone(),
    }
}

// TRLC-LINKS: REQ-TC-1053, REQ-TC-1058
/// The `i1` value of the modes `on` for the mode words as they are where `s` builds it.
/// When every mode is one integer word not zero (trk's valid flags), the words are or-ed
/// and compared once: an `or` of integers is zero exactly when each is.
pub(crate) fn modes_on<S: Sink>(s: &mut S, on: &ModeDnf) -> S::V {
    let words: Option<Vec<_>> = on
        .iter()
        .map(|c| match c.iter().collect::<Vec<_>>()[..] {
            [(n, true)] if s.node_ty(*n) == Type::I32 => Some(*n),
            _ => None,
        })
        .collect();
    let Some(words) = words.filter(|w| !w.is_empty()) else {
        return table::mode_cond(s, on);
    };
    let mut any = None;
    for n in words {
        let w = s.node(n);
        any = Some(match any {
            None => w,
            Some(a) => s.push((Opcode::Or, Type::I32), Imm::None, vec![a, w]),
        });
    }
    let zero = s.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
    let any = any.unwrap_or(zero);
    s.push(
        (Opcode::Cmp, Type::I1),
        Imm::Cond(Cond::Ne),
        vec![any, zero],
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::expr::Id;

    fn conj(lits: &[(Id, bool)]) -> ModeConj {
        lits.iter().copied().collect()
    }

    // TRLC-LINKS: REQ-TC-1050
    /// A flip test is needed under the cases of its words; a test with rows or a force is
    /// not a level test.
    #[test]
    fn a_flip_test_is_needed_under_its_cases() {
        let mut dag = Dag::default();
        let m = dag.word(0, Type::I32);
        let on = ModeDnf::from([conj(&[(m, true)])]);
        let flip = KTest {
            coefs: vec![
                Coef {
                    cases: vec![(on.clone(), Src::Bits(0x3F80_0000))],
                    off: 0,
                },
                Coef {
                    cases: vec![(on.clone(), Src::Bits(0))],
                    off: 0x3F80_0000,
                },
            ],
            diffs: vec![table::Diff {
                p: table::Side::Word(0),
                q: table::Side::Word(1),
                offset: None,
            }],
            rows: Vec::new(),
        };
        assert_eq!(need(&flip), Some(on.clone()));
        assert_eq!(need(&force(&on)), None);
        let rowed = KTest {
            rows: vec![(on, Vec::new())],
            ..flip
        };
        assert_eq!(need(&rowed), None);
    }
}
