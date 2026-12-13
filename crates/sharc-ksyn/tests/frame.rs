// SPDX-License-Identifier: GPL-3.0-or-later
//! The kernel's state per instance and per call (REQ-TC-880..884): no engine-owned static
//! data in the emitted assembly, and the per-call and always-fire cycles of the emission
//! tests' kernels (`KSYN_FRAME_REPORT=1` prints them).

mod common;

use common::descriptions;
use sharc_isa::target::Cpu;
use sharc_ksyn::emit::{emit, Kernel};
use sharc_ksyn::{ksd, model::Model, prep::Ctx, search, timing};

/// Iterations of the costed calls.
const COUNT: u32 = 24;

// TRLC-LINKS: REQ-TC-883
/// The search budget of the timing tests.
fn budget() -> search::Budget {
    search::Budget {
        attempts: 20,
        ii_span: 16,
        seed: 3,
        stages: 1,
        climb: 0,
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-883
/// Each description's kernel for `cpu`, with its context and schedule.
fn kernels(cpu: Cpu) -> Vec<(String, Ctx<'static>, search::Found, Kernel)> {
    let b = budget();
    descriptions()
        .into_iter()
        .filter_map(|t| {
            let d: &'static _ = Box::leak(Box::new(ksd::parse(&t).ok()?));
            let cx = Ctx::new(d, Model::new(cpu));
            let f = search::search(&cx, b.clone())?;
            let k = emit(&cx, &f.sched).ok()?;
            Some((d.name.clone(), cx, f, k))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-883
/// `KSYN_FRAME_REPORT=1`: per kernel and CPU, the cycles of a call of [`COUNT`]
/// iterations, of one of `COUNT + 8`, and of a call whose guard fires in every iteration.
#[test]
fn cost_report() {
    if std::env::var("KSYN_FRAME_REPORT").is_err() {
        return;
    }
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        for (name, cx, f, k) in kernels(cpu) {
            let call = timing::call_cycles(&cx, &k, COUNT).unwrap_or(0);
            let more = timing::call_cycles(&cx, &k, COUNT + 8).unwrap_or(0);
            let fire = fire_of(&cx, &f, &k);
            println!("frame-cost {cpu:?} {name} call {call} call+8 {more} fire {fire}");
        }
    }
}

// TRLC-LINKS: REQ-TC-883
/// The cycles of a call whose guard fires in every iteration (-1: no guard).
fn fire_of(cx: &Ctx, f: &search::Found, k: &Kernel) -> i64 {
    let guard = |s: &sharc_ksyn::desc::Stmt| matches!(s, sharc_ksyn::desc::Stmt::Guard { .. });
    if !cx.d.stmts.iter().any(guard) {
        return -1;
    }
    timing::fire_cycles(cx, (&f.sched, k), COUNT).map_or(-1, |c| c as i64)
}

// TRLC-LINKS: REQ-TC-880
/// The per-call words of each `keepx` pair ascend: a SIMD store of the pair writes the
/// word and the next higher address.
fn pairs_ascend(k: &Kernel) -> Result<(), String> {
    for &(_, w) in &k.ctx.backup {
        if k.ctx_frame(w) != k.ctx_frame(w + 1).map(|j| j + 1) {
            return Err(format!("keepx pair {w} not ascending"));
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-880
/// Every kernel keeps its register saves and per-call words in its frame: no static save
/// area, and the frame reserved before any save.
#[test]
fn saves_and_call_words_in_the_frame() {
    let bad = common::failures(&descriptions(), |text, cpu| {
        let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
        let cx = Ctx::new(&d, Model::new(cpu));
        let f = search::search(&cx, budget()).ok_or("no schedule")?;
        let k = emit(&cx, &f.sched)?;
        pairs_ascend(&k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
        if k.asm.contains("_save") {
            return Err(format!("{} {cpu:?}: a static save area", d.name));
        }
        let first = k
            .asm
            .lines()
            .skip_while(|l| !l.starts_with(&format!("_{}:", d.name)));
        let reserve = first.clone().find(|l| l.contains("MODIFY(I7"));
        let save = first
            .clone()
            .position(|l| l.contains(", I6) =") || l.contains(", I12) ="));
        let at = first.clone().position(|l| l.contains("MODIFY(I7"));
        match (reserve, at, save) {
            (Some(_), Some(a), Some(s)) if a < s => Ok(()),
            (Some(_), _, None) => Ok(()),
            _ => Err(format!(
                "{} {cpu:?}: frame not reserved before the saves",
                d.name
            )),
        }
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

// TRLC-LINKS: REQ-TC-881
/// Spilled kernels keep their spill slots in the frame: no scratch block in the data.
#[test]
fn spill_slots_in_the_frame() {
    let framed = std::cell::Cell::new(0);
    let bad = common::failures(&descriptions(), |text, cpu| {
        let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
        let sd = sharc_ksyn::spill::apply(&d, &sharc_ksyn::spill::every(&d));
        let cx = Ctx::rewritten(&sd, &d, Model::new(cpu));
        let f = search::search(&cx, budget()).ok_or("no schedule")?;
        let k = emit(&cx, &f.sched)?;
        framed.set(framed.get() + usize::from(!k.frame_blocks.is_empty()));
        for &(b, _) in &k.frame_blocks {
            let sym = &k.layout.blocks[b].sym;
            if k.asm.contains(&format!("{sym}:")) {
                return Err(format!("{} {cpu:?}: {sym} in the data", d.name));
            }
        }
        Ok(())
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    assert!(
        framed.get() >= 8,
        "{} kernels with frame blocks",
        framed.get()
    );
}

// TRLC-LINKS: REQ-TC-882
/// The engine-owned static words of an emitted kernel: every `.space` in its data.
fn static_words(asm: &str) -> Vec<String> {
    asm.lines()
        .filter(|l| l.contains(": .space"))
        .map(str::to_string)
        .collect()
}

// TRLC-LINKS: REQ-TC-882, REQ-TC-886
/// No emitted kernel or guard routine owns static data: what it keeps from call to call is
/// in the instance the caller passes (docs/design/ksyn.md 5.6), its saves are in the call's
/// frame or below the stack pointer (REQ-TC-886).
#[test]
fn no_engine_static_data() {
    let mut texts = descriptions();
    texts.push(common::RARE.to_string());
    let bad = common::failures(&texts, |text, cpu| {
        let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
        let cx = Ctx::new(&d, Model::new(cpu));
        let f = search::search(&cx, budget()).ok_or("no schedule")?;
        let k = emit(&cx, &f.sched)?;
        let r = sharc_ksyn::remit::compile(&cx, &k)?.map_or(String::new(), |r| r.asm);
        match static_words(&(k.asm + &r)) {
            w if w.is_empty() => Ok(()),
            w => Err(format!("{} {cpu:?}: {}", d.name, w.join(" "))),
        }
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}
