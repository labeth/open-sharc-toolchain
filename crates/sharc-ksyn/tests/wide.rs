// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The wide addressing (docs/design/ksyn.md 5.5, REQ-TC-890) on the simulator: kernels of
//! the constructive core, whose accesses ride by any offset on still chains and
//! post-modify by immediates, compute the words the searched kernels compute.

#[allow(dead_code)]
mod common;
#[path = "common/sim.rs"]
mod sim;

use common::scattered_in;
use sharc::NullBus;
use sharc_isa::target::Cpu;
use sharc_ksyn::emit::{emit, Kernel};
use sharc_ksyn::{core, desc::Desc, ksd, model::Model, prep::Ctx, search, spill, validate};
use sim::{link, loaded, sym, BUF};

/// Iterations each kernel runs.
const COUNT: u32 = 7;

// TRLC-LINKS: REQ-TC-890
/// The serial schedule's kernel of `d` (the wide forms first) and the description it runs.
fn serial_kernel(d: &Desc, cpu: Cpu) -> (Kernel, Desc) {
    serial_kernel_on(d, Model::new(cpu))
}

// TRLC-LINKS: REQ-TC-890, REQ-TC-902
/// [`serial_kernel`] on model `m`.
fn serial_kernel_on(d: &Desc, m: Model) -> (Kernel, Desc) {
    let cx = Ctx::new(d, m);
    let hit = core::serial(&cx, false)
        .expect("no cap")
        .expect("a serial schedule");
    let rd = spill::apply_rounds(d, &hit.spills);
    let rcx = Ctx::rewritten(&rd, d, m);
    let k = emit(&rcx, &hit.sched).expect("emits");
    validate::validate(&rcx, &hit.sched, &k).expect("validates");
    (k, rd)
}

// TRLC-LINKS: REQ-TC-890
/// The searched kernel of `d` (the default addressing).
fn searched_kernel(d: &Desc, cpu: Cpu) -> Kernel {
    searched_kernel_on(d, Model::new(cpu))
}

// TRLC-LINKS: REQ-TC-890, REQ-TC-902
/// [`searched_kernel`] on model `m`.
fn searched_kernel_on(d: &Desc, m: Model) -> Kernel {
    let cx = Ctx::new(d, m);
    let b = search::Budget {
        attempts: 40,
        ii_span: 24,
        seed: 3,
        stages: 1,
        ..Default::default()
    };
    let f = search::search(&cx, b).expect("schedules");
    let rd = spill::apply_rounds(d, &f.spills);
    let rcx = Ctx::rewritten(&rd, d, m);
    let k = emit(&rcx, &f.sched).expect("emits");
    validate::validate(&rcx, &f.sched, &k).expect("validates");
    k
}

// TRLC-LINKS: REQ-TC-890
/// The record (`_buf0`) and output (`_buf2`) words after kernel `k` of `d` ran [`COUNT`]
/// iterations over a ramp input (`_buf1`).
fn run(k: &Kernel, d: &Desc, cpu: Cpu) -> Vec<u32> {
    let exe = link(k, (&format!("_{}", d.name), ""), cpu);
    let mut s = loaded(&exe, k, COUNT);
    let input: Vec<u32> = (0..BUF)
        .map(|w| (w as f32 * 0.25 - 3.0).to_bits())
        .collect();
    s.write_dm32(sym(&exe, "_buf1"), &input).expect("input");
    for w in &k.setup {
        let v = w.value.as_deref().unwrap_or("0");
        let bits = match v.strip_suffix('f') {
            Some(f) => f.parse::<f32>().expect("float entry").to_bits(),
            None => v.parse::<i32>().expect("integer entry") as u32,
        };
        // table words are instance words (REQ-TC-882)
        let part = match w.bus {
            sharc_ksyn::mrt::Bus::Pm => "_inst_pm",
            sharc_ksyn::mrt::Bus::Dm => "_inst",
        };
        s.write_dm32(sym(&exe, part) + w.word, &[bits])
            .expect("table");
    }
    while !s.core.idle {
        s.step(&mut NullBus).expect("runs");
    }
    ["_buf0", "_buf2"]
        .iter()
        .flat_map(|b| {
            let at = sym(&exe, b);
            (0..BUF).map(move |w| (at, w))
        })
        .map(|(at, w)| s.read_dm32(at + w).expect("output"))
        .collect()
}

// TRLC-LINKS: REQ-TC-890
/// Whether instruction text `t` holds a memory operand `(<imm>, Ii)` beyond the type-4
/// range or `(Ii, <imm>)` (post-modify by an immediate).
fn forms(t: &str) -> (bool, bool) {
    let mut far = false;
    let mut post = false;
    for op in t.split("M(").skip(1) {
        let inner = op.split(')').next().unwrap_or("");
        let (a, b) = inner.split_once(',').unwrap_or((inner, ""));
        let (a, b) = (a.trim(), b.trim());
        far |= a.parse::<i64>().is_ok_and(|v| !(-32..=31).contains(&v));
        post |= a.starts_with('I') && b.parse::<i64>().is_ok();
    }
    (far, post)
}

// TRLC-LINKS: REQ-TC-890
/// Scattered still-record kernels: the serial schedule's (wide addressing) and the
/// searched one (default addressing) leave the same words on both CPUs, and the wide
/// kernels use offsets beyond the type-4 range and immediate post-modifies.
#[test]
fn wide_addressing_computes_the_searched_words() {
    let (mut far, mut post) = (false, false);
    for seed in 1..=6 {
        let d = ksd::parse(&scattered_in(seed, 31)).expect("parses");
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let (wk, wd) = serial_kernel(&d, cpu);
            let sk = searched_kernel(&d, cpu);
            let f = forms(&wk.asm);
            (far, post) = (far || f.0, post || f.1);
            assert_eq!(run(&wk, &wd, cpu), run(&sk, &d, cpu), "{} {cpu:?}", d.name);
        }
    }
    assert!(far, "no offset beyond the type-4 range");
    assert!(post, "no post-modify by an immediate");
}

// TRLC-LINKS: REQ-TC-902
/// Conditional lane stores on the simulator: the serial schedule's kernels with lane
/// stores as `IF TF DM(imm, Ii) = R` (BTF set in PEx alone at the entry) leave the words the
/// searched kernels (a transfer to a scratch register and its one-word store) leave, on
/// both CPUs.
#[test]
fn conditional_lane_stores_compute_the_searched_words() {
    let mut tf = 0;
    for seed in 1..=6 {
        let d = ksd::parse(&scattered_in(seed, 31)).expect("parses");
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let (wk, wd) = serial_kernel_on(&d, Model::new(cpu).with_tf(true));
            let sk = searched_kernel_on(&d, Model::new(cpu).with_tf(false));
            assert!(!sk.asm.contains("IF TF "), "{} {cpu:?}", d.name);
            tf += wk.asm.matches("IF TF ").count();
            assert_eq!(run(&wk, &wd, cpu), run(&sk, &d, cpu), "{} {cpu:?}", d.name);
        }
    }
    assert!(tf > 0, "no conditional lane store");
}
