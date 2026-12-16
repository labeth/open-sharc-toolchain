// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The core's sweep over IIs (docs/design/ksyn.md 5.8): the same kernel at any thread count
//! (REQ-TC-1061), and an effort budget read the same way at any thread count (REQ-TC-1062).

mod common;

use sharc_isa::target::Cpu;
use sharc_ksyn::{
    cache, effort, emit::emit, ksd, model::Model, prep::Ctx, search, search::Budget,
    spill::apply_rounds,
};

// TRLC-LINKS: REQ-TC-1061
/// The swing core's budget of the compiler's defaults over a short span, on `jobs` threads
/// within `effort`.
fn budget(jobs: u32, effort: u64) -> Budget {
    Budget {
        ii_span: 12,
        stages: 3,
        core: 2,
        swing: true,
        chains: true,
        spill: (0, search::SPILLS_PER_ROUND),
        jobs,
        effort,
        ..Budget::default()
    }
}

// TRLC-LINKS: REQ-TC-1061, REQ-TC-1062
/// The search's result in one line: the layer, the II and the kernel's assembly.
fn found(text: &str, cpu: Cpu, b: Budget) -> String {
    let d = ksd::parse(text).expect("parse");
    let cx = Ctx::new(&d, Model::new(cpu));
    let Ok(f) = search::search_why(&cx, b) else {
        return "declined".into();
    };
    let rd = apply_rounds(&d, &f.spills);
    let rcx = Ctx::rewritten(&rd, &d, cx.m);
    let k = emit(&rcx, &f.sched).expect("emit");
    format!("{} {} {}", f.layer, f.sched.ii, k.asm)
}

// TRLC-LINKS: REQ-TC-1061
/// Every description of the emission tests on both CPUs: the same kernel on one thread and
/// on three.
#[test]
fn same_kernel_at_any_thread_count() {
    let texts = common::descriptions();
    let bad = common::failures(&texts, |text, cpu| {
        let one = found(text, cpu, budget(1, 0));
        let three = found(text, cpu, budget(3, 0));
        match one == three {
            true => Ok(()),
            false => Err(format!("{cpu:?}: {}", text.lines().next().unwrap_or(""))),
        }
    });
    assert!(bad.is_empty(), "{bad:?}");
}

// TRLC-LINKS: REQ-TC-1062
/// A budget the whole search fits in changes nothing; smaller budgets give the same result on
/// one thread and on three, and one spent in the first round leaves the first round's
/// schedule or none of the core's.
#[test]
fn budget_reads_the_same_at_any_thread_count() {
    for text in [common::EXIT, common::RESID] {
        reads_the_same(text, Cpu::Adsp2146x);
        reads_the_same(text, Cpu::Adsp2156x);
    }
}

// TRLC-LINKS: REQ-TC-1061, REQ-TC-1062
/// [`budget_reads_the_same_at_any_thread_count`] for one description and CPU: a budget above
/// the free search's effort finds its kernel, budgets below find the same at one and three
/// threads, and a tiny one finds it only when the bound's first round does.
fn reads_the_same(text: &str, cpu: Cpu) {
    let before = effort::now();
    let free = found(text, cpu, budget(1, 0));
    let spent = effort::now() - before;
    assert_eq!(found(text, cpu, budget(3, spent + 1)), free);
    for k in 1..4 {
        let b = spent * k / 4;
        assert_eq!(
            found(text, cpu, budget(1, b)),
            found(text, cpu, budget(3, b))
        );
    }
    let tiny = found(text, cpu, budget(2, 1));
    assert!(tiny == free || !tiny.starts_with("core"), "{tiny}");
}

// TRLC-LINKS: REQ-TC-1062
/// The budget is in the cache key; the thread count is not.
#[test]
fn budget_keys_and_jobs_do_not() {
    let d = ksd::parse(common::EXIT).expect("parse");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let key = |b: &Budget| cache::key(&cx, b);
    assert_eq!(key(&budget(1, 0)), key(&budget(4, 0)));
    assert_ne!(key(&budget(1, 0)), key(&budget(1, 1000)));
    assert_eq!(key(&budget(1, 1000)), key(&budget(4, 1000)));
}
