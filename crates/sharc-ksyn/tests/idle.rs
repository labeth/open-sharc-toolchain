// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Searches in the background (docs/design/ksyn.md 5.13, REQ-TC-1380): a search started when a
//! foreground search's pool runs out of IIs, on the threads that pool leaves free, gives what
//! the same search gives in the foreground, at any thread count; a stopped one ends.

mod common;

use sharc_isa::target::Cpu;
use sharc_ksyn::{emit::emit, idle, ksd, model::Model, prep::Ctx, search, spill::apply_rounds};
use std::sync::atomic::AtomicBool;
use std::sync::{mpsc, Arc};

// TRLC-LINKS: REQ-TC-1380
/// The compiler's swing core over a short span on `jobs` threads.
fn budget(jobs: u32) -> search::Budget {
    search::Budget {
        ii_span: 12,
        stages: 3,
        core: 2,
        swing: true,
        chains: true,
        spill: (0, search::SPILLS_PER_ROUND),
        jobs,
        ..search::Budget::default()
    }
}

// TRLC-LINKS: REQ-TC-1380
/// The search's result in one line: the layer, the II and the kernel's assembly.
fn found(text: &str, cpu: Cpu, jobs: u32) -> String {
    let d = ksd::parse(text).expect("parse");
    let cx = Ctx::new(&d, Model::new(cpu));
    let Ok(f) = search::search_why(&cx, budget(jobs)) else {
        return "declined".into();
    };
    let rd = apply_rounds(&d, &f.spills);
    let rcx = Ctx::rewritten(&rd, &d, cx.m);
    let k = emit(&rcx, &f.sched).expect("emit");
    format!("{} {} {}", f.layer, f.sched.ii, k.asm)
}

// TRLC-LINKS: REQ-TC-1380
/// `back`'s search in the background (started when `front`'s foreground search has a thread
/// with no II left) and `front`'s, both on `jobs` threads: the two results.
fn behind(front: &str, back: &str, (cpu, jobs): (Cpu, u32)) -> (String, String) {
    let (tx, rx) = mpsc::channel();
    let text = back.to_string();
    idle::when_idle(Box::new(move || {
        let stop = Arc::new(AtomicBool::new(false));
        let got = idle::in_background(stop, || found(&text, cpu, jobs));
        let _ = tx.send(got);
    }));
    let first = found(front, cpu, jobs);
    let wait = std::time::Duration::from_secs(600);
    let second = rx.recv_timeout(wait).expect("the background search ran");
    (first, second)
}

// TRLC-LINKS: REQ-TC-1380
/// Pairs of the emission tests' descriptions on both CPUs: the one searched in the background
/// behind the other gives the kernel it gives alone in the foreground, on one thread and on
/// three, and the foreground one is unchanged.
#[test]
fn a_search_behind_another_gives_its_own_kernel() {
    let texts = common::descriptions();
    let pairs: Vec<(String, String)> = texts
        .iter()
        .zip(texts.iter().cycle().skip(1))
        .take(6)
        .map(|(a, b)| (a.clone(), b.clone()))
        .collect();
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        for (a, b) in &pairs {
            behind_alone(a, b, cpu);
        }
    }
}

// TRLC-LINKS: REQ-TC-1380
/// [`a_search_behind_another_gives_its_own_kernel`] for one pair on `cpu`.
fn behind_alone(a: &str, b: &str, cpu: Cpu) {
    let alone = (found(a, cpu, 1), found(b, cpu, 1));
    for jobs in [1, 3] {
        let got = behind(a, b, (cpu, jobs));
        let first = b.lines().next().unwrap_or("");
        assert_eq!(got, alone, "{cpu:?} at {jobs} threads: {first}");
    }
}

// TRLC-LINKS: REQ-TC-1380
/// A background search told to stop before it starts ends without running an II: its core
/// reads nothing (what it returns is no search's result; the caller drops it).
#[test]
fn a_stopped_search_ends() {
    let stop = Arc::new(AtomicBool::new(true));
    let d = ksd::parse(common::EXIT).expect("parse");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let got = idle::in_background(stop, || search::search_why(&cx, budget(2)));
    assert!(got.map_or(true, |f| f.layer != "core"));
}
