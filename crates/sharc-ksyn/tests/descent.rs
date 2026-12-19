// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The II descent (docs/design/ksyn.md 5.10, REQ-TC-1200): the setting is in the cache key
//! only when on, every kernel the search finds with it validates at an II no higher than
//! without it, it lowers the II of descriptions whose sweep leaves the registers short, and a
//! changed kernel is refused.

mod common;

use sharc_isa::target::Cpu;
use sharc_ksyn::emit::{emit, Kernel};
use sharc_ksyn::sched::Schedule;
use sharc_ksyn::{
    cache, ksd, model::Model, prep::Ctx, search, search::Budget, spill::apply_rounds, validate,
};

// TRLC-LINKS: REQ-TC-1200
/// The compiler's swing budget with the descent at `depth` (0: off).
fn budget(depth: u32) -> Budget {
    Budget {
        ii_span: 16,
        stages: 3,
        core: 2,
        swing: true,
        chains: true,
        descent: depth,
        spill: (0, search::SPILLS_PER_ROUND),
        jobs: 1,
        ..Budget::default()
    }
}

// TRLC-LINKS: REQ-TC-1200
/// The kernel the search finds for `text` on `cpu` with the descent at `depth`, validated
/// against the description before its rewrites; `None` when the search declines.
fn found(text: &str, cpu: Cpu, depth: u32) -> Result<Option<(Schedule, Kernel)>, String> {
    let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
    let cx = Ctx::new(&d, Model::new(cpu));
    let Ok(f) = search::search_why(&cx, budget(depth)) else {
        return Ok(None);
    };
    let rd = apply_rounds(&d, &f.spills);
    let rcx = Ctx::rewritten(&rd, &d, cx.m);
    let k = emit(&rcx, &f.sched)?;
    validate::validate(&rcx, &f.sched, &k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
    Ok(Some((f.sched, k)))
}

// TRLC-LINKS: REQ-TC-1200
/// The II found for `text` on `cpu` without the descent and with it at depth 2.
fn iis(text: &str, cpu: Cpu) -> Result<(Option<i32>, Option<i32>), String> {
    let off = found(text, cpu, 0)?.map(|(s, _)| s.ii);
    let on = found(text, cpu, 2)?.map(|(s, _)| s.ii);
    Ok((off, on))
}

// TRLC-LINKS: REQ-TC-1200
/// The descent changes the cache key, and a budget with it off has the key of one without it.
#[test]
fn descent_in_cache_key() {
    let d = ksd::parse(common::EXIT).expect("parse");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let plain = Budget {
        descent: 0,
        ..budget(0)
    };
    assert_eq!(cache::key(&cx, &plain), cache::key(&cx, &budget(0)));
    assert_ne!(cache::key(&cx, &budget(0)), cache::key(&cx, &budget(2)));
    assert_ne!(cache::key(&cx, &budget(1)), cache::key(&cx, &budget(2)));
}

// TRLC-LINKS: REQ-TC-1200
/// Every description of the emission tests on both CPUs: the kernel found with the descent
/// validates, at an II no higher than without it.
#[test]
fn descent_kernels_validate() {
    let bad = common::failures(&common::descriptions(), |text, cpu| match iis(text, cpu)? {
        (Some(a), Some(b)) if b > a => Err(format!("{cpu:?}: II {b} against {a}")),
        (Some(a), None) => Err(format!("{cpu:?}: none against II {a}")),
        _ => Ok(()),
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

// TRLC-LINKS: REQ-TC-1200
/// A generated description whose sweep ends above what its times allow: the descent lowers its
/// II on both CPUs (12 -> 10 on the adsp-2146x, 17 -> 14 on the adsp-2156x when written).
#[test]
fn descent_lowers_the_ii() {
    let text = common::random(7);
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (off, on) = iis(&text, cpu).expect("validates");
        let (off, on) = (off.expect("schedules"), on.expect("schedules"));
        assert!(on < off, "{cpu:?}: II {on} with the descent against {off}");
    }
}

// TRLC-LINKS: REQ-TC-1200
/// The kernel the descent finds with one add made a subtract is refused.
#[test]
fn changed_descent_kernel_fails() {
    let text = common::random(7);
    let d = ksd::parse(&text).expect("parse");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let (s, k) = found(&text, Cpu::Adsp2146x, 2)
        .expect("validates")
        .expect("schedules");
    let f = search::search_why(&cx, budget(2)).expect("schedules");
    let rd = apply_rounds(&d, &f.spills);
    let rcx = Ctx::rewritten(&rd, &d, cx.m);
    let off = k.asm.find(" + F").expect("an add");
    let mut bad = k.clone();
    bad.asm = format!("{} - F{}", &k.asm[..off], &k.asm[off + 4..]);
    assert!(validate::validate(&rcx, &s, &bad).is_err());
}
