// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Planned second loads (docs/design/ksyn.md 5.9): the setting is in the parameters and the
//! cache key (REQ-TC-1110), and every kernel the search finds with it validates; a changed
//! one is refused (REQ-TC-1111); level 2's second, scored trajectory (REQ-TC-1112) likewise.

mod common;

use sharc_isa::target::Cpu;
use sharc_ksyn::emit::{emit, Kernel};
use sharc_ksyn::rows::Params;
use sharc_ksyn::sched::Schedule;
use sharc_ksyn::{
    cache, ksd, model::Model, prep::Ctx, search, search::Budget, spill::apply_rounds, validate,
};

// TRLC-LINKS: REQ-TC-1111
/// The compiler's swing budget with the planned second loads on.
fn budget() -> Budget {
    budget_at(1)
}

// TRLC-LINKS: REQ-TC-1111, REQ-TC-1112
/// The compiler's swing budget with the planned second loads at `level`.
fn budget_at(level: u8) -> Budget {
    Budget {
        ii_span: 12,
        stages: 3,
        core: 2,
        swing: true,
        chains: true,
        regp: level,
        spill: (0, search::SPILLS_PER_ROUND),
        jobs: 1,
        ..Budget::default()
    }
}

// TRLC-LINKS: REQ-TC-1111
/// The kernel the search finds for `text` on `cpu` with [`budget`], validated against the
/// description before any second loads; `None` when the search declines.
fn found(text: &str, cpu: Cpu) -> Result<Option<(Schedule, Kernel)>, String> {
    found_at(text, cpu, 1)
}

// TRLC-LINKS: REQ-TC-1111, REQ-TC-1112
/// [`found`] with the planned second loads at `level`.
fn found_at(text: &str, cpu: Cpu, level: u8) -> Result<Option<(Schedule, Kernel)>, String> {
    let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
    let cx = Ctx::new(&d, Model::new(cpu));
    let Ok(f) = search::search_why(&cx, budget_at(level)) else {
        return Ok(None);
    };
    let rd = apply_rounds(&d, &f.spills);
    let rcx = Ctx::rewritten(&rd, &d, cx.m);
    let k = emit(&rcx, &f.sched)?;
    validate::validate(&rcx, &f.sched, &k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
    Ok(Some((f.sched, k)))
}

// TRLC-LINKS: REQ-TC-1110
/// `Params::regp` serializes `,l` only with the swing times, round-trips, and the budget's
/// setting changes the cache key.
#[test]
fn regp_in_params_and_cache_key() {
    let mut p = Params {
        gap: 6,
        stages: 3,
        regp: 1,
        ..Params::default()
    };
    assert!(!p.text().contains(",l"), "{}", p.text());
    p.swing = true;
    assert!(p.text().contains(",s,l"), "{}", p.text());
    assert_eq!(Params::parse(&p.text()), Some(p));

    let d = ksd::parse(common::EXIT).expect("parse");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let off = Budget {
        regp: 0,
        ..budget()
    };
    assert_ne!(cache::key(&cx, &off), cache::key(&cx, &budget()));
}

// TRLC-LINKS: REQ-TC-1111
/// Every description of the emission tests on both CPUs: the kernel found with the planned
/// second loads validates.
#[test]
fn regp_kernels_validate() {
    let made = std::cell::Cell::new(0);
    let bad = common::failures(&common::descriptions(), |text, cpu| {
        made.set(made.get() + usize::from(found(text, cpu)?.is_some()));
        Ok(())
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    assert!(made.get() >= 8, "{} kernels", made.get());
}

// TRLC-LINKS: REQ-TC-1111
/// A kernel found with the planned second loads whose loop body has one operation changed is
/// refused.
#[test]
fn changed_regp_kernel_fails() {
    changed_fails(1);
}

// TRLC-LINKS: REQ-TC-1112
/// As [`changed_regp_kernel_fails`] with level 2.
#[test]
fn changed_regp2_kernel_fails() {
    changed_fails(2);
}

// TRLC-LINKS: REQ-TC-1111, REQ-TC-1112
/// The kernel found at `level` with one add of its loop body made a subtract is refused.
fn changed_fails(level: u8) {
    let d = ksd::parse(common::PATCHES).expect("parse");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let (s, k) = found_at(common::PATCHES, Cpu::Adsp2146x, level)
        .expect("validates")
        .expect("schedules");
    let at = k.asm.find(".L_patch_end").expect("loop end");
    let off = k.asm[..at].rfind(" + F").expect("an add in the loop");
    let mut bad = k.clone();
    bad.asm = format!("{} - F{}", &k.asm[..off], &k.asm[off + 4..]);
    assert!(validate::validate(&cx, &s, &bad).is_err());
}

// TRLC-LINKS: REQ-TC-1112
/// Level 2 serializes `,l2`, round-trips, and has a cache key of its own.
#[test]
fn regp2_in_params_and_cache_key() {
    let p = Params {
        gap: 6,
        stages: 3,
        swing: true,
        regp: 2,
        ..Params::default()
    };
    assert!(p.text().contains(",s,l2"), "{}", p.text());
    assert_eq!(Params::parse(&p.text()), Some(p));

    let d = ksd::parse(common::EXIT).expect("parse");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    assert_ne!(cache::key(&cx, &budget_at(2)), cache::key(&cx, &budget()));
}

// TRLC-LINKS: REQ-TC-1112
/// Every description of the emission tests on both CPUs: the kernel found with level 2
/// validates, at an II no higher than level 1's.
#[test]
fn regp2_kernels_validate() {
    let bad = common::failures(&common::descriptions(), |text, cpu| {
        let one = found_at(text, cpu, 1)?.map(|(s, _)| s.ii);
        let two = found_at(text, cpu, 2)?.map(|(s, _)| s.ii);
        match (one, two) {
            (Some(a), Some(b)) if b > a => Err(format!("{cpu:?}: II {b} against {a}")),
            (Some(a), None) => Err(format!("{cpu:?}: none against II {a}")),
            _ => Ok(()),
        }
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}
