// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The constructive core (docs/design/ksyn.md 5.5): its schedules validate, and the
//! guarantee as a property over the shared and generated descriptions.

mod common;

use common::{descriptions, failures, random, scattered};
use sharc_isa::target::Cpu;
use sharc_ksyn::{core, emit::emit, ksd, model::Model, prep::Ctx, search, spill, validate};

// TRLC-LINKS: REQ-TC-872, REQ-TC-878
/// The core alone (and the serial schedule as its last resort) on `text`: the layer, the II
/// and the serial length, the kernel validated against the description.
fn core_only(text: &str, cpu: Cpu) -> Result<(&'static str, i32, i32), String> {
    let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
    let cx = Ctx::new(&d, Model::new(cpu));
    let b = search::Budget {
        ii_span: 24,
        stages: 3,
        core: 2,
        ..Default::default()
    };
    let len = core::serial_length(&cx).ok_or(format!("{} {cpu:?}: no serial length", d.name))?;
    let f = search::search_why(&cx, b).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
    let rd = spill::apply_rounds(&d, &f.spills);
    let rcx = Ctx::rewritten(&rd, &d, Model::new(cpu));
    let k = emit(&rcx, &f.sched)?;
    validate::validate(&rcx, &f.sched, &k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
    Ok((f.layer, f.sched.ii, len))
}

// TRLC-LINKS: REQ-TC-872
/// The guarantee as a property: every shared description, forty generated ones and twenty
/// over a still record of many scattered words (REQ-TC-890) get a validated kernel from
/// the core on both CPUs, at an II no larger than the serial length of the description.
#[test]
fn serial_schedule_exists_for_every_description() {
    let mut texts = descriptions();
    texts.extend((7..=46).map(random));
    texts.extend((1..=20).map(scattered));
    let bad = failures(&texts, |t, cpu| {
        let (layer, ii, len) = core_only(t, cpu)?;
        if std::env::var_os("KSYN_CORE_TABLE").is_some() {
            let d = ksd::parse(t).map_err(|e| format!("{e:?}"))?;
            let cx = Ctx::new(&d, Model::new(cpu));
            let old = search::Budget {
                attempts: 40,
                ii_span: 24,
                stages: 3,
                climb: 100,
                seed: 1,
                ..Default::default()
            };
            let o = search::search(&cx, old).map_or(0, |f| f.sched.ii);
            eprintln!(
                "{:12} {cpu:?} bound {:3} core {ii:3} ({layer}) search {o:3} serial {len}",
                d.name,
                search::ii_bound(&cx)
            );
        }
        let fits = ii <= len;
        fits.then_some(())
            .ok_or(format!("{layer} ii {ii} above the serial length {len}"))
    });
    assert!(
        bad.is_empty(),
        "{} failures:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

// TRLC-LINKS: REQ-TC-892
/// Each plain loaded value of `d` read by two statements or more, loaded again for all its
/// readers after the first (one round), where a reader comes before a write of its object.
fn second_loads(d: &sharc_ksyn::desc::Desc) -> Vec<spill::Spill> {
    use sharc_ksyn::desc::Stmt;
    let loaded = d.stmts.iter().filter_map(|s| match *s {
        Stmt::Load { dst, obj, .. } if !d.scratch(obj) => Some(dst),
        _ => None,
    });
    let readers = |v: usize| {
        let reads = |s: &Stmt| match s {
            Stmt::Op { srcs, .. } => srcs.contains(&v),
            Stmt::Store { src, .. } => *src == v,
            _ => false,
        };
        let r: Vec<usize> = (0..d.stmts.len()).filter(|&j| reads(&d.stmts[j])).collect();
        r
    };
    let plan = loaded.filter_map(|val| {
        let r = readers(val);
        (r.len() >= 2).then(|| spill::Spill {
            val,
            direct: vec![r[0]],
            remat: false,
            again: true,
        })
    });
    plan.filter(|s| sharc_ksyn::reload::moved(d, s).is_some())
        .collect()
}

// TRLC-LINKS: REQ-TC-892
/// A second load reads the word the first read: every shared description and twenty
/// generated ones, each loaded value read twice or more loaded again for its later
/// readers, get a core schedule on both CPUs whose kernel validates against the
/// description before the rewrite; the rewrite adds a load and leaves the uses after a
/// write of the object on the first.
#[test]
fn second_loads_read_the_same_words() {
    let mut texts = descriptions();
    texts.extend((7..=26).map(random));
    let bad = failures(&texts, |t, cpu| {
        let d = ksd::parse(t).map_err(|e| format!("{e:?}"))?;
        let plan = second_loads(&d);
        if plan.is_empty() {
            return Ok(());
        }
        let rd = spill::apply_rounds(&d, std::slice::from_ref(&plan));
        if rd.stmts.len() <= d.stmts.len() {
            return Err(format!("{} {cpu:?}: no second load added", d.name));
        }
        let rcx = Ctx::rewritten(&rd, &d, Model::new(cpu));
        let b = search::Budget {
            ii_span: 24,
            stages: 3,
            core: 2,
            ..Default::default()
        };
        let f = search::search_why(&rcx, b).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
        let rd2 = spill::apply_rounds(&rd, &f.spills);
        let rcx2 = Ctx::rewritten(&rd2, &d, Model::new(cpu));
        let k = emit(&rcx2, &f.sched)?;
        validate::validate(&rcx2, &f.sched, &k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
        Ok(())
    });
    assert!(
        bad.is_empty(),
        "{} failures:\n{}",
        bad.len(),
        bad.join("\n")
    );
}
