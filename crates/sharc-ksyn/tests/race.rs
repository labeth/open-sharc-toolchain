// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The race of a kernel's forms (docs/design/ksyn.md 5.11, REQ-TC-1271, REQ-TC-1272): a form
//! the race searches gives what its search alone gives, a form it beats loses to the best of
//! the searches alone, so the form kept and its kernel are those of the searches one at a time.

mod common;

use sharc_isa::target::Cpu;
use sharc_ksyn::{
    cache, emit::emit, ksd, model::Model, prep::Ctx, search, search::Budget, spill::apply_rounds,
};

// TRLC-LINKS: REQ-TC-1271
/// The swing core's budget of the compiler's defaults over a short span, on `jobs` threads
/// within `effort`, with the scored sweep at `regp` and the descent at `descent`.
fn budget(jobs: u32, effort: u64, (regp, descent): (u8, u32)) -> Budget {
    Budget {
        ii_span: 12,
        stages: 3,
        core: 2,
        swing: true,
        chains: true,
        spill: (0, search::SPILLS_PER_ROUND),
        jobs,
        effort,
        regp,
        descent,
        ..Budget::default()
    }
}

// TRLC-LINKS: REQ-TC-1271
/// A search's result in one line (the layer, the II, the record's knobs and the kernel's
/// assembly), and its II (none: declined).
fn line(
    d: &sharc_ksyn::desc::Desc,
    cx: &Ctx,
    got: &Result<search::Found, search::Decline>,
) -> (String, Option<i32>) {
    let Ok(f) = got else {
        return ("declined".into(), None);
    };
    let rd = apply_rounds(d, &f.spills);
    let rcx = Ctx::rewritten(&rd, d, cx.m);
    let k = emit(&rcx, &f.sched).expect("emit");
    let text = format!(
        "{} {} {} {}",
        f.layer,
        f.sched.ii,
        cache::knobs_text(&f.knobs),
        k.asm
    );
    (text, Some(f.sched.ii))
}

// TRLC-LINKS: REQ-TC-1271, REQ-TC-1272
/// For `texts` raced as forms on `cpu` with budget `b`: each form searched gives its search
/// alone, each form beaten loses to the best form alone (the lower II, the earlier on a tie;
/// a declined form loses to any), and a race with the best form's result known, or with the
/// beaten forms' records of the first race, gives the same; searched whole, every form gives its
/// search alone. Errors as text.
fn races_like_alone(texts: &[&str], cpu: Cpu, b: &Budget) -> Result<(), String> {
    let descs: Vec<_> = texts
        .iter()
        .map(|t| ksd::parse(t).expect("parse"))
        .collect();
    let cxs: Vec<Ctx> = descs.iter().map(|d| Ctx::new(d, Model::new(cpu))).collect();
    let alone: Vec<(String, Option<i32>)> = descs
        .iter()
        .zip(&cxs)
        .map(|(d, cx)| line(d, cx, &search::search_why(cx, b.clone())))
        .collect();
    let rank = |k: usize| (alone[k].1.unwrap_or(i32::MAX), k);
    let best = (0..texts.len()).min_by_key(|&k| rank(k)).expect("forms");
    let name = |k: usize| {
        texts[k]
            .lines()
            .find(|l| !l.is_empty())
            .unwrap_or("")
            .to_string()
    };
    let check = |priors: &[search::Prior]| -> Result<Vec<Option<i32>>, String> {
        let forms: Vec<search::Form> = cxs
            .iter()
            .zip(priors)
            .map(|(cx, &prior)| search::Form {
                cx,
                b: b.clone(),
                prior,
            })
            .collect();
        let out = search::race_why(&forms, b.jobs).into_iter().enumerate();
        let checked = out.map(|(k, r)| {
            let at = format!(
                "{cpu:?} {} form {k} ({}) priors {priors:?}",
                b.jobs,
                name(k)
            );
            let searched =
                |got: &Result<search::Found, search::Decline>| line(&descs[k], &cxs[k], got);
            let wins = rank(k) <= rank(best);
            outcome_ok(r, (searched, &alone[k]), (wins, &priors[k]))
                .map_err(|e| format!("{at}: {e}"))
        });
        let above: Result<Vec<Option<i32>>, String> = checked.collect();
        above
    };
    // searched whole: every form as alone, none beaten (REQ-TC-1278)
    let whole = check(&vec![search::Prior::Whole; texts.len()])?;
    if whole.iter().any(Option::is_some) {
        return Err(format!("{cpu:?}: a form searched whole was beaten"));
    }
    let none = vec![search::Prior::None; texts.len()];
    let above = check(&none)?;
    // the best form's record known: the others capped by it from the start
    if let Some(ii) = alone[best].1 {
        let mut known = none.clone();
        known[best] = search::Prior::Found(ii);
        check(&known)?;
        // and the beaten forms' records of the first race: beaten without a run
        let again: Vec<search::Prior> = above
            .iter()
            .zip(&known)
            .map(|(a, &p)| a.map_or(p, search::Prior::Above))
            .collect();
        check(&again)?;
    }
    Ok(())
}

/// A search's result in one line and its II ([`line`]).
type Line = (String, Option<i32>);

// TRLC-LINKS: REQ-TC-1271, REQ-TC-1272
/// Whether a form's race outcome `r` is right: searched, its result in one line (`searched`)
/// is its search alone's (`alone`); beaten, it does not win alone (`wins`); known, it had a
/// record (`prior`). Its beaten mark, if any.
fn outcome_ok(
    r: search::Raced,
    (searched, alone): (
        impl Fn(&Result<search::Found, search::Decline>) -> Line,
        &Line,
    ),
    (wins, prior): (bool, &search::Prior),
) -> Result<Option<i32>, String> {
    match r {
        search::Raced::Searched(got) => {
            let got = searched(&got);
            let same = got == *alone;
            same.then_some(None)
                .ok_or_else(|| format!("searched {:?} alone {:?}", got.1, alone.1))
        }
        search::Raced::Beaten(ii) => (!wins)
            .then_some(Some(ii))
            .ok_or_else(|| format!("beaten below {ii} but wins alone")),
        search::Raced::Known => matches!(prior, search::Prior::Found(_))
            .then_some(None)
            .ok_or_else(|| "known without a record".to_string()),
    }
}

// TRLC-LINKS: REQ-TC-1271
/// The emission tests' descriptions raced in pairs and threes on both CPUs, on one thread and
/// on three: each form the race searches gives its search alone, each it beats loses.
#[test]
fn races_keep_the_searches_alone() {
    let texts = common::descriptions();
    let mut bad = Vec::new();
    let cases = [Cpu::Adsp2146x, Cpu::Adsp2156x]
        .into_iter()
        .flat_map(|cpu| [(cpu, 1), (cpu, 3)]);
    for group in texts.chunks(2).chain(texts.chunks(3)) {
        let group: Vec<&str> = group.iter().map(String::as_str).collect();
        let runs = cases
            .clone()
            .map(|(cpu, jobs)| races_like_alone(&group, cpu, &budget(jobs, 0, (0, 0))));
        bad.extend(runs.filter_map(Result::err));
    }
    assert!(bad.is_empty(), "{bad:#?}");
}

// TRLC-LINKS: REQ-TC-1271
/// The same with an effort budget, the scored sweep (REQ-TC-1112: the forms capped that much
/// higher) and the descent (REQ-TC-1200: none capped), on generated descriptions.
#[test]
fn races_keep_the_searches_alone_with_budgets_and_steps() {
    let texts: Vec<String> = (1..=4)
        .map(common::crowded)
        .chain((7..=10).map(common::random))
        .collect();
    let mut bad = Vec::new();
    let budgets = [
        budget(3, 0, (2, 0)),
        budget(3, 0, (0, 2)),
        budget(2, 20_000_000, (0, 0)),
    ];
    let cases: Vec<(Cpu, &Budget)> = [Cpu::Adsp2146x, Cpu::Adsp2156x]
        .into_iter()
        .flat_map(|cpu| budgets.iter().map(move |b| (cpu, b)))
        .collect();
    for pair in texts.chunks(2) {
        let pair: Vec<&str> = pair.iter().map(String::as_str).collect();
        let runs = cases
            .iter()
            .map(|&(cpu, b)| races_like_alone(&pair, cpu, b));
        bad.extend(runs.filter_map(Result::err));
    }
    assert!(bad.is_empty(), "{bad:#?}");
}
