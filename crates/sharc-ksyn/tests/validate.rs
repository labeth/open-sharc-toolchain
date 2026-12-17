// SPDX-License-Identifier: GPL-3.0-or-later
//! Validation of emitted kernels (REQ-TC-784): every kernel of the shared descriptions, on
//! both CPUs, passes the symbolic lane-aware check; kernels with a changed instruction fail
//! it.

mod common;

use common::{descriptions, failures, PASS, PATCHES, RESID, SCATTER, SCATTER_RING};
use sharc_isa::target::Cpu;
use sharc_ksyn::desc::Stmt;
use sharc_ksyn::emit::{emit, Kernel};
use sharc_ksyn::sched::Schedule;
use sharc_ksyn::{ksd, model::Model, prep::Ctx, remat, search, spill, validate};

// TRLC-LINKS: REQ-TC-784
/// The kernel of `text` on `cpu`, with its schedule.
fn kernel(cx: &Ctx) -> (Schedule, Kernel) {
    let b = search::Budget {
        attempts: 20,
        ii_span: 16,
        seed: 3,
        stages: 1,
        ..Default::default()
    };
    let f = search::search(cx, b).expect("schedules");
    let k = emit(cx, &f.sched).expect("emits");
    (f.sched, k)
}

// TRLC-LINKS: REQ-TC-784
/// Emit `text` for `cpu` and validate the kernel.
fn validates(text: &str, cpu: Cpu) -> Result<(), String> {
    let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
    let cx = Ctx::new(&d, Model::new(cpu));
    let (s, k) = kernel(&cx);
    validate::validate(&cx, &s, &k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))
}

// TRLC-LINKS: REQ-TC-784
#[test]
fn emitted_kernels_validate() {
    let bad = failures(&descriptions(), validates);
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

// TRLC-LINKS: REQ-TC-784, REQ-TC-841
/// Every shared description scheduled over up to four stages with the rotation point at
/// time 1 (so iterations span several passes of the loop) validates on both CPUs, and some
/// kernels have more than one prologue pass.
#[test]
fn multi_stage_kernels_validate() {
    let deep = std::cell::Cell::new(0);
    let bad = failures(&descriptions(), |text, cpu| {
        let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
        let cx = Ctx::new(&d, Model::new(cpu));
        let b = search::Budget {
            attempts: 20,
            ii_span: 16,
            seed: 3,
            stages: 4,
            fix: search::parse_fix("rotation=1"),
            ..Default::default()
        };
        let f = search::search(&cx, b).ok_or("no schedule")?;
        let k = emit(&cx, &f.sched)?;
        deep.set(deep.get() + usize::from(k.spread > 1));
        validate::validate(&cx, &f.sched, &k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    assert!(deep.get() >= 4, "{} multi-stage kernels", deep.get());
}

// TRLC-LINKS: REQ-TC-843
/// Every shared description with all its computed values spilled (stores to scratch words
/// before an exit guard included), scheduled over up to three stages, validates against the
/// description without the spills on both CPUs.
#[test]
fn spilled_kernels_validate() {
    let spilled = std::cell::Cell::new(0);
    let bad = failures(&descriptions(), |text, cpu| {
        let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
        let sd = spill::apply(&d, &spill::every(&d));
        sharc_ksyn::check::check(&sd).map_err(|e| format!("{} check: {e}", d.name))?;
        let cx = Ctx::rewritten(&sd, &d, Model::new(cpu));
        let b = search::Budget {
            attempts: 20,
            ii_span: 24,
            seed: 3,
            stages: 3,
            fix: search::parse_fix("rotation=1"),
            ..Default::default()
        };
        let f = search::search(&cx, b).ok_or(format!("{} {cpu:?}: no schedule", d.name))?;
        let k = emit(&cx, &f.sched)?;
        spilled.set(spilled.get() + usize::from(sd.stmts.len() > d.stmts.len()));
        validate::validate(&cx, &f.sched, &k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    assert!(spilled.get() >= 8, "{} spilled kernels", spilled.get());
}

/// Every value of `d` that may be made again after its exit guard, as one round.
fn remat_all(d: &sharc_ksyn::desc::Desc) -> Vec<spill::Spill> {
    (0..d.vals.len())
        .filter(|&v| remat::cone(d, v).is_some() && remat::reads_after(d, v).is_some())
        .map(|val| spill::Spill {
            val,
            direct: Vec::new(),
            again: false,
            skip: false,
            remat: true,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-856
/// Every shared description with an exit guard, with every value that may be made again
/// after the guard made again, schedules and validates against the description before the
/// rewrite on both CPUs.
#[test]
fn rematerialized_kernels_validate() {
    let made = std::cell::Cell::new(0);
    let bad = failures(&descriptions(), |text, cpu| {
        let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
        let plan = remat_all(&d);
        if plan.is_empty() {
            return Ok(());
        }
        let rd = spill::apply(&d, &plan);
        sharc_ksyn::check::check(&rd).map_err(|e| format!("{} check: {e}", d.name))?;
        let cx = Ctx::rewritten(&rd, &d, Model::new(cpu));
        let b = search::Budget {
            attempts: 20,
            ii_span: 24,
            seed: 3,
            stages: 3,
            fix: search::parse_fix("rotation=1"),
            ..Default::default()
        };
        let f = search::search(&cx, b).ok_or(format!("{} {cpu:?}: no schedule", d.name))?;
        let k = emit(&cx, &f.sched)?;
        made.set(made.get() + usize::from(rd.stmts.len() > d.stmts.len()));
        validate::validate(&cx, &f.sched, &k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    assert!(made.get() >= 2, "{} rematerialized kernels", made.get());
}

// TRLC-LINKS: REQ-TC-843
/// A rewrite whose reload reads another value's scratch word gives a kernel that is refused:
/// the kernel is checked against the description before the rewrite.
#[test]
fn wrong_spill_reload_fails() {
    let d = ksd::parse(PASS).expect("parses");
    let mut sd = spill::apply(&d, &spill::every(&d));
    let reloads: Vec<usize> = (0..sd.stmts.len())
        .filter(|&j| matches!(sd.stmts[j], Stmt::Load { obj, .. } if sd.scratch(obj)))
        .collect();
    assert!(reloads.len() >= 2, "{} reloads", reloads.len());
    let other = match sd.stmts[reloads[1]] {
        Stmt::Load { obj, .. } => obj,
        _ => unreachable!(),
    };
    if let Stmt::Load { obj, .. } = &mut sd.stmts[reloads[0]] {
        *obj = other;
    }
    let cx = Ctx::rewritten(&sd, &d, Model::new(Cpu::Adsp2146x));
    let (s, k) = kernel(&cx);
    assert!(validate::validate(&cx, &s, &k).is_err());
}

// TRLC-LINKS: REQ-TC-784
/// A kernel whose loop body has one operation or one store's address step changed is
/// refused.
#[test]
fn changed_kernels_fail() {
    let d = ksd::parse(PATCHES).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let (s, k) = kernel(&cx);
    let edits: [(&str, &str); 2] = [(" + F", " - F"), (", M6) = R", ", M5) = R")];
    let mut tried = 0;
    for (from, to) in edits {
        let at = k.asm.find(".L_patch_end").expect("loop end");
        let Some(off) = k.asm[..at].rfind(from) else {
            continue;
        };
        tried += 1;
        let mut bad = k.clone();
        bad.asm = format!("{}{to}{}", &k.asm[..off], &k.asm[off + from.len()..]);
        assert!(
            validate::validate(&cx, &s, &bad).is_err(),
            "{from} -> {to} passes"
        );
    }
    assert!(tried > 0, "no edit applies");
}

// TRLC-LINKS: REQ-TC-781
/// The compute text of every opcode names its registers.
#[test]
fn compute_text() {
    use sharc_ksyn::desc::Opc;
    use sharc_ksyn::text::compute;
    let cases = [
        (Opc::FMax, "F1 = MAX(F3, F4)"),
        (Opc::FAddSub, "F1 = F3 + F4, F2 = F3 - F4"),
        (Opc::FloatBy, "F1 = FLOAT R3 BY R4"),
        (Opc::Swap, "R1 = S3"),
        (Opc::IAnd, "R1 = R3 AND R4"),
        (Opc::IMul, "R1 = R3 * R4 (SSI)"),
        (Opc::IMin, "R1 = MIN(R3, R4)"),
        (Opc::IMax, "R1 = MAX(R3, R4)"),
        (Opc::Recips, "F1 = RECIPS F3"),
        (Opc::Copy, "R1 = R3"),
    ];
    for (o, text) in cases {
        assert_eq!(compute(o, &[1, 2], &[3, 4]), text);
    }
}

// TRLC-LINKS: REQ-TC-786, REQ-TC-784
/// With accesses kept alone in their instructions, the pass addresses them by offset
/// (`(imm, Ii)`, broadcast ones through I1) and its kernel validates on both CPUs.
#[test]
fn offset_addressed_pass_validates() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let d = ksd::parse(PASS).expect("parses");
        let cx = Ctx::new(&d, Model::new(cpu));
        let b = search::Budget {
            attempts: 20,
            ii_span: 16,
            seed: 3,
            stages: 1,
            fix: search::parse_fix("lone=1"),
            ..Default::default()
        };
        let f = search::search(&cx, b).expect("schedules");
        let k = emit(&cx, &f.sched).expect("emits");
        assert!(
            k.asm.contains(", I1)"),
            "{cpu:?}: no offset broadcast load\n{}",
            k.asm
        );
        validate::validate(&cx, &f.sched, &k).unwrap_or_else(|e| panic!("{cpu:?}: {e}"));
    }
}

// TRLC-LINKS: REQ-TC-794
/// A producer's value references (`%7`, not C text) come back with the place of each table
/// word, lane x before lane y, every word once.
#[test]
fn table_words_carry_value_references() {
    let text = common::SMALL.replace("x=1.0f y=1.0f", "x=%7 y=%9");
    let d = ksd::parse(&text).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let (_, k) = kernel(&cx);
    let refs: Vec<Option<&str>> = k.setup.iter().map(|w| w.value.as_deref()).collect();
    assert!(!refs.is_empty() && refs.len().is_multiple_of(2), "{refs:?}");
    for pair in k.setup.chunks(2) {
        assert_eq!(pair[0].value.as_deref(), Some("%7"));
        assert_eq!(pair[1].value.as_deref(), Some("%9"));
        assert_eq!((pair[0].bus, pair[0].word + 1), (pair[1].bus, pair[1].word));
        let part = if pair[0].bus == sharc_ksyn::mrt::Bus::Pm {
            k.inst.pm
        } else {
            k.inst.dm
        };
        assert!(pair[1].word < part, "the word is in the instance");
    }
}

/// An exit guard on a chain of subtractions and a store of an early value.
const STORE_EARLY: &str = "
kernel early
lanes 1
region C table bus=any
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
obj C.k x=1.0f
u = load IN@0
k = load C.k
d = fsub u k
e = fsub d k
f = fsub e k
g = fsub f k
guard exit _rare if le on g
store OUT@0 d
";

// TRLC-LINKS: REQ-TC-820
/// The schedule times of the first store and of the guard of `s`.
fn store_and_guard(cx: &Ctx, s: &Schedule) -> (i32, i32) {
    use sharc_ksyn::ir::Kind;
    let at = |f: &dyn Fn(&Kind) -> bool| {
        s.parts
            .iter()
            .find(|p| f(&cx.g.ops[p.op].kind))
            .map_or(-1, |p| p.t)
    };
    (
        at(&|k| matches!(k, Kind::Store { .. })),
        at(&|k| *k == Kind::Guard),
    )
}

// TRLC-LINKS: REQ-TC-820, REQ-TC-784
/// Mutation: without the guard -> store order edges (a broken `ir::guard_edges`) the store
/// goes before the exit guard; the kernel is right while the guard does not fire but is
/// refused at the routine of a fired iteration (it finds the hot store done). With the edges
/// the store follows the guard and the kernel validates.
#[test]
fn store_before_exit_guard_fails() {
    let d = ksd::parse(STORE_EARLY).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let m = Model::new(cpu);
        let mut g = sharc_ksyn::ir::lower(&d, &m);
        let ops = g.ops.clone();
        let store = |k: usize| matches!(ops[k].kind, sharc_ksyn::ir::Kind::Store { .. });
        let guard = |k: usize| ops[k].kind == sharc_ksyn::ir::Kind::Guard;
        g.edges.retain(|e| !(guard(e.from) && store(e.to)));
        let cx = Ctx::with_graph(&d, m, g);
        let (s, k) = kernel(&cx);
        let (ts, tg) = store_and_guard(&cx, &s);
        assert!(
            ts < tg,
            "{cpu:?}: the store at {ts} is not before the guard at {tg}"
        );
        let e = validate::validate(&cx, &s, &k).expect_err("a hot store before the guard");
        assert!(e.contains("at the routine of iteration"), "{cpu:?}: {e}");
        let cx = Ctx::new(&d, Model::new(cpu));
        let (s, k) = kernel(&cx);
        let (ts, tg) = store_and_guard(&cx, &s);
        assert!(ts > tg, "{cpu:?}: store at {ts}, guard at {tg}");
        validate::validate(&cx, &s, &k).expect("validates");
    }
}

// TRLC-LINKS: REQ-TC-820
/// An exit guard after a store, or with a last-iteration patch, is refused by the check.
#[test]
fn exit_guard_contract() {
    let after = STORE_EARLY.replace(
        "guard exit _rare if le on g\nstore OUT@0 d\n",
        "store OUT@0 d\nguard exit _rare if le on g\n",
    );
    let patched = STORE_EARLY.replace("store OUT@0 d", "store OUT@0 d junky");
    for (text, why) in [(after, "before every store"), (patched, "junky")] {
        let e = ksd::parse(&text).expect_err("refused");
        assert!(e.to_string().contains(why), "{e}");
    }
}

// TRLC-LINKS: REQ-TC-978
/// An exit guard's branch (a CALL to the fire code of a counted loop, or a JUMP) is never
/// among the last instructions of the loop the assembler refuses a call or a branch in
/// (`Model::call_tail`: three on the adsp-2146x, five on SHARC+), and the kernel validates.
#[test]
fn exit_guard_stays_out_of_the_loop_tail() {
    for (text, cpu) in [common::EXIT, common::EXIT1]
        .into_iter()
        .flat_map(|t| [(t, Cpu::Adsp2146x), (t, Cpu::Adsp2156x)])
    {
        let d = ksd::parse(text).expect("parses");
        let cx = Ctx::new(&d, Model::new(cpu));
        let (s, k) = kernel(&cx);
        validate::validate(&cx, &s, &k).expect("validates");
        let n = cx.m.call_tail() as usize;
        for l in loop_tail(&k.asm, &d.name, n) {
            assert!(
                !l.contains("CALL") && !l.contains("JUMP"),
                "{} {cpu:?}: {l} among the last {n}",
                d.name
            );
        }
    }
}

/// The last `n` instructions of kernel `name`'s loop in listing `asm`.
fn loop_tail<'a>(asm: &'a str, name: &str, n: usize) -> Vec<&'a str> {
    let end = format!(".L_{name}_end:");
    let lines: Vec<&str> = asm.lines().collect();
    let at = lines
        .iter()
        .position(|l| l.starts_with(&end))
        .expect("loop end");
    let insn = |l: &&&str| {
        let t = l.trim();
        let t = t.split_once(": ").map_or(t, |(_, i)| i);
        !t.is_empty() && !t.ends_with(':') && !t.starts_with(".")
    };
    lines[..=at]
        .iter()
        .rev()
        .filter(insn)
        .take(n)
        .copied()
        .collect()
}

// TRLC-LINKS: REQ-TC-820, REQ-TC-784
/// Exit kernels with a changed fire or re-entry instruction are refused: a chain not moved
/// to the next iteration, a wrong count of iterations left, the loop or the call left on the
/// stacks, the one-iteration entry skipped.
#[test]
fn changed_exit_code_fails() {
    let edits: [(&str, &str); 6] = [
        ("    MODIFY(I", "    NOP;\n    NOP; //"),
        ("IF LT JUMP", "IF LE JUMP"),
        ("R0 = CURLCNTR;", "R0 = LCNTR;"),
        ("POP LOOP, POP PCSTK;", "POP PCSTK;"),
        ("    POP PCSTK;\n", "    NOP;\n"),
        ("IF EQ JUMP", "IF NE JUMP"),
    ];
    let mut tried = 0;
    for text in [common::EXIT, common::EXIT1] {
        let d = ksd::parse(text).expect("parses");
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            tried += exit_edits_fail(&d, cpu, &edits);
        }
    }
    assert!(tried >= 16, "{tried} edits apply");
}

// TRLC-LINKS: REQ-TC-820, REQ-TC-784
/// The edits of `edits` that apply to the fire code of `d`'s kernel on `cpu` (each one must
/// make validation fail).
fn exit_edits_fail(d: &sharc_ksyn::desc::Desc, cpu: Cpu, edits: &[(&str, &str)]) -> usize {
    let cx = Ctx::new(d, Model::new(cpu));
    let (s, k) = kernel(&cx);
    validate::validate(&cx, &s, &k).expect("validates");
    let at = k.asm.find("RFRAME").expect("return");
    let mut tried = 0;
    for (from, to) in edits {
        let Some(off) = k.asm[at..].find(from).map(|o| o + at) else {
            continue;
        };
        tried += 1;
        let mut bad = k.clone();
        bad.asm = format!("{}{to}{}", &k.asm[..off], &k.asm[off + from.len()..]);
        let r = validate::validate(&cx, &s, &bad);
        assert!(r.is_err(), "{} {cpu:?}: {from} -> {to} passes", d.name);
    }
    tried
}

// TRLC-LINKS: REQ-TC-821, REQ-TC-784
/// A lane store changed to a paired store (the other lane's word written), or to the other
/// lane's value, is refused.
#[test]
fn changed_lane_store_fails() {
    let d = ksd::parse(common::LANE).expect("parses");
    let mut tried = 0;
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let cx = Ctx::new(&d, Model::new(cpu));
        let (s, k) = kernel(&cx);
        validate::validate(&cx, &s, &k).expect("validates");
        let edits: Vec<(String, String)> = lane_transfers(&k.asm)
            .into_iter()
            .flat_map(|(u, r)| lane_edits(&u, &r))
            .collect();
        for (from, to) in edits {
            tried += 1;
            let bad = Kernel {
                asm: k.asm.replace(&from, &to),
                ..k.clone()
            };
            assert_ne!(bad.asm, k.asm, "{from}");
            let r = validate::validate(&cx, &s, &bad);
            assert!(r.is_err(), "{cpu:?}: {from} -> {to} passes");
        }
    }
    assert!(tried >= 12, "{tried} edits apply");
}

// TRLC-LINKS: REQ-TC-821
/// The edits of a lane store through scratch register `u` of value register `r`: the
/// store paired (both words written), the transfer of the other lane.
fn lane_edits(u: &str, r: &str) -> [(String, String); 2] {
    let other = if r.starts_with('S') { "R" } else { "S" };
    [
        (format!(") = {u};"), format!(") = R{};", &r[1..])),
        (format!("{u} = {r};"), format!("{u} = {other}{};", &r[1..])),
    ]
}

// TRLC-LINKS: REQ-TC-821
/// The lane stores' transfers of `asm`: (scratch DAG register, value register), once each.
fn lane_transfers(asm: &str) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = asm
        .lines()
        .flat_map(|l| l.trim().trim_end_matches(';').split(", "))
        .filter_map(|f| {
            let (u, r) = f.split_once(" = ")?;
            let dag = u.starts_with(['I', 'M']) && u[1..].parse::<u8>().is_ok();
            let data = r.starts_with(['R', 'S']) && r[1..].parse::<u8>().is_ok();
            (dag && data).then(|| (u.to_string(), r.to_string()))
        })
        .filter(|(u, _)| asm.contains(&format!(") = {u};")))
        .collect();
    out.sort();
    out.dedup();
    out
}

/// A gather whose index is loaded straight from memory (no compute between).
const GATHER_LOADED: &str = "
kernel gatherld
lanes 1
region S stream step=0 bus=dm
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
i = load IN@0
u = load S@8 idx i span 8
g = load S@1
t = fmul u g
store OUT@0 t
";

// TRLC-LINKS: REQ-TC-819
/// A gather index that is a load's value schedules (its load placed to arrive by the
/// transfer to the modify register) and validates on both CPUs.
#[test]
fn gather_index_from_a_load_validates() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        validates(GATHER_LOADED, cpu).expect("validates");
    }
}

// TRLC-LINKS: REQ-TC-850, REQ-TC-784
/// A scatter changed to a store of a fixed word, or its span's index register moved by a
/// word, is refused on both CPUs.
#[test]
fn changed_scatter_fails() {
    let mut tried = 0;
    for text in [SCATTER, SCATTER_RING] {
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            tried += scatter_mutants_fail(text, cpu);
        }
    }
    assert!(tried >= 6, "{tried} edits apply");
}

// TRLC-LINKS: REQ-TC-850
/// Validate description `text`'s kernel on `cpu`, then assert each [`scatter_edits`] edit
/// fails: the number of edits.
fn scatter_mutants_fail(text: &str, cpu: Cpu) -> usize {
    let d = ksd::parse(text).expect("parses");
    let cx = Ctx::new(&d, Model::new(cpu));
    let (s, k) = kernel(&cx);
    validate::validate(&cx, &s, &k).expect("validates");
    let edits = scatter_edits(&k.asm);
    for (from, to) in &edits {
        let bad = Kernel {
            asm: k.asm.replacen(from, to, 1),
            ..k.clone()
        };
        let r = validate::validate(&cx, &s, &bad);
        assert!(r.is_err(), "{} {cpu:?}: {from} -> {to} passes", d.name);
    }
    edits.len()
}

// TRLC-LINKS: REQ-TC-850
/// Edits of each scatter `DM(M4, Ii) = Rr`: the word at `Ii + 1` stored instead, and the
/// still index register `Ii` set a word further on.
fn scatter_edits(asm: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for l in asm.lines().map(str::trim) {
        let Some(rest) = l.strip_prefix("DM(M4, I") else {
            continue;
        };
        let Some((i, _)) = rest.split_once(") = R") else {
            continue;
        };
        out.push((l.to_string(), l.replace("DM(M4, ", "DM(1, ")));
        // the entry sets a still chain from the instance, then moves it to its start
        // (`Ii = ..` ... `MODIFY(Ii, start)`; the edits replace the first occurrence)
        let lines: Vec<&str> = asm.lines().map(str::trim).collect();
        let (set, step) = (format!("I{i} = "), format!("MODIFY(I{i}, "));
        let from = lines.iter().position(|x| x.starts_with(&set));
        let at = from.and_then(|j| lines[j..].iter().find(|x| x.starts_with(&step)));
        if let Some(m) = at {
            let n: i64 = m[step.len()..].trim_end_matches(");").parse().unwrap_or(0);
            out.push((m.to_string(), format!("{step}{});", n + 1)));
        }
    }
    out.sort();
    out.dedup();
    out
}

/// A residual call reading a store whose value comes late (three multiplies).
const LATE_STORE: &str = "
kernel latest
lanes 1
region C table bus=any
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
obj C.k x=1.0f
u = load IN@0
k = load C.k
d = fsub u k
t = fmul u u
t2 = fmul t t
t3 = fmul t2 t2
store OUT@0 t3
guard call _rare if le on d reads OUT@0 writes OUT@0
";

// TRLC-LINKS: REQ-TC-858, REQ-TC-870
/// Mutation: without the store -> call order edges (and the flag op's, which follow the
/// stores) and with the call ordered first, the store its routine reads follows the call; the
/// kernel is right while the guard does not fire but is refused in a fired course (the routine
/// finds the word unstored, or the late store overwrites its effect). With the edges
/// the store precedes the call and the kernel validates (fired iterations included).
#[test]
fn store_after_residual_call_fails() {
    use sharc_ksyn::ir::Kind;
    let d = ksd::parse(LATE_STORE).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let m = Model::new(cpu);
        let mut g = sharc_ksyn::ir::lower(&d, &m);
        let ops = g.ops.clone();
        let store = |k: usize| matches!(ops[k].kind, Kind::Store { .. });
        let late = |k: usize| ops[k].kind == Kind::Guard || ops[k].dsts.first() == Some(&2);
        g.edges.retain(|e| !(store(e.from) && late(e.to)));
        let (st, gk) = (
            ops.iter()
                .position(|o| matches!(o.kind, Kind::Store { .. })),
            ops.iter().position(|o| o.kind == Kind::Guard),
        );
        g.edges.push(sharc_ksyn::ir::Edge::order(
            gk.expect("call"),
            st.expect("store"),
            0,
        ));
        let cx = Ctx::with_graph(&d, m, g);
        let (s, k) = kernel(&cx);
        let (ts, tg) = store_and_guard(&cx, &s);
        assert!(
            ts > tg,
            "{cpu:?}: the store at {ts} is before the call at {tg}"
        );
        let e = validate::validate(&cx, &s, &k).expect_err("a read store after the call");
        assert!(
            !e.contains("fired []"),
            "{cpu:?}: refused without firing: {e}"
        );
        let cx = Ctx::new(&d, Model::new(cpu));
        let (s, k) = kernel(&cx);
        let (ts, tg) = store_and_guard(&cx, &s);
        assert!(ts < tg, "{cpu:?}: store at {ts}, call at {tg}");
        validate::validate(&cx, &s, &k).expect("validates");
    }
}

// TRLC-LINKS: REQ-TC-858
/// A residual call before an access of its routine's objects, with a patched store of
/// them, or as an exit is refused by the check.
#[test]
fn residual_call_contract() {
    let early = LATE_STORE.replace(
        "store OUT@0 t3\nguard call _rare if le on d reads OUT@0 writes OUT@0\n",
        "guard call _rare if le on d reads OUT@0 writes OUT@0\nstore OUT@0 t3\n",
    );
    let exit = LATE_STORE.replace("guard call", "guard exit");
    let cases = [
        (early, "after every access"),
        (exit, "no reads"),
        (RESID.replace("store S.s n", "store S.s n keepx"), "keepx"),
    ];
    for (text, why) in cases {
        let e = ksd::parse(&text).expect_err("refused");
        assert!(e.to_string().contains(why), "{e}");
    }
}

/// Values made before a residual call and read after it (the test orders them so).
const CROSS: &str = "
kernel cross
lanes 1
region C table bus=any
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
region T stream step=1 bus=dm
obj C.k x=1.0f
u = load IN@0
k = load C.k
d = fsub u k
a = fmul u u
b = fmul a u
c = fmul b u
store OUT@0 u
guard call _rare if le on d reads OUT@0 writes OUT@0
e = fadd a b
f = fadd e c
store T@0 f
";

// TRLC-LINKS: REQ-TC-859, REQ-TC-870
/// Mutation: a register the kernel holds across the residual call left out of
/// `Kernel::live` (the routine then need not save it, and the validator's routine leaves it
/// unknown) is caught in a fired iteration; the kernel as emitted validates.
#[test]
fn clobbered_live_register_fails() {
    const ABI: [u8; 10] = [3, 5, 6, 7, 9, 10, 11, 13, 14, 15];
    use sharc_ksyn::ir::{Edge, Kind};
    let d = ksd::parse(CROSS).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let m = Model::new(cpu);
        let mut g = sharc_ksyn::ir::lower(&d, &m);
        let gk = g
            .ops
            .iter()
            .position(|o| o.kind == Kind::Guard)
            .expect("call");
        let made = |v: &str| g.prod[d.vals.iter().position(|x| x == v).expect(v)].expect(v);
        let order = ["a", "b", "c"].map(|v| Edge::order(made(v), gk, 0));
        let after = Edge::order(gk, made("e"), 0);
        g.edges.extend(order.into_iter().chain([after]));
        let cx = Ctx::with_graph(&d, m, g);
        let (s, k) = kernel(&cx);
        validate::validate(&cx, &s, &k).expect("validates");
        let r = (0..16u8)
            .find(|r| k.live >> r & 1 != 0 && !ABI.contains(r))
            .unwrap_or_else(|| {
                panic!(
                    "{cpu:?}: no scratch register live at the call: {:#x}",
                    k.live
                )
            });
        let mut bad = k.clone();
        bad.live &= !(1 << r);
        let e = validate::validate(&cx, &s, &bad).expect_err("R{r} clobbered");
        assert!(
            !e.contains("fired []"),
            "{cpu:?}: refused without firing: {e}"
        );
    }
}

// TRLC-LINKS: REQ-TC-885, REQ-TC-889
/// Mutation: a callee-saved register the kernel's frame does not save, claimed as saved
/// (`Kernel::saves`: the routine then may write it, and the validator's routine leaves it
/// unknown), is caught in a fired iteration as a changed caller's register, for a data and
/// an index register; the kernel as emitted validates. Residual and exit guards.
#[test]
fn unsaved_callee_register_fails() {
    for (text, cpu) in [RESID, common::EXIT, common::EXIT1]
        .into_iter()
        .flat_map(|t| [(t, Cpu::Adsp2146x), (t, Cpu::Adsp2156x)])
    {
        let d = ksd::parse(text).expect("parses");
        let cx = Ctx::new(&d, Model::new(cpu));
        let (s, k) = kernel(&cx);
        validate::validate(&cx, &s, &k).expect("validates");
        let [kr, ki] = sharc_ksyn::remit::keeps(&k);
        let r = [3u8, 5, 6, 7, 9, 10, 11, 13, 14, 15]
            .into_iter()
            .find(|r| kr >> r & 1 != 0 && k.live >> r & 1 == 0 && cx.pinned >> r & 1 == 0)
            .expect("a callee-saved data register the kernel leaves");
        let chains = ki & !(1 << 6 | 1 << 7);
        let i = [0u8, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15]
            .into_iter()
            .find(|i| chains >> i & 1 != 0 && k.addressing.chains.iter().all(|c| c.ireg != *i))
            .expect("a callee-saved index register the kernel leaves");
        for (bank, n) in [(0, r), (1, i)] {
            let mut bad = k.clone();
            bad.saves[bank] |= 1 << n;
            let e = validate::validate(&cx, &s, &bad).expect_err("clobbered");
            let name = format!("{}{n} changed", ["R", "I"][bank]);
            assert!(e.contains(&name), "{cpu:?}: {e}");
            assert!(
                !e.contains("fired []"),
                "{cpu:?}: refused without firing: {e}"
            );
        }
    }
}

/// Two PM rings: their chains take I12 and I13, so after the loop no DAG2 register is spare
/// for the instance pointer (REQ-TC-888).
const TWO_PM_RINGS: &str = "
kernel ringk
lanes 1
region C table bus=any
region H ring len=8 step=1 bus=pm
region G ring len=8 step=1 bus=pm
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
obj C.k x=1.0f
obj H.a at=0
obj H.b at=4
obj G.a at=0
obj G.b at=4
u = load IN@0
k = load C.k
h = load H.b
g = load G.b
t = fmul u k
s = fadd t h
r = fadd s g
store H.a t
store G.a s
store OUT@0 r
";

// TRLC-LINKS: REQ-TC-888
/// With no DAG2 register spare after the loop, the kernel loads its DAG1 instance
/// registers through a data register (`R0 = DM(-k, I6); I4 = R0`), never through an index
/// register of their own DAG (PGR 9-13), and validates; the load made direct (`I4 =
/// DM(-k, I6)`) is refused. Both CPUs.
#[test]
fn no_spare_dag2_register_bounces_through_a_data_register() {
    let d = ksd::parse(TWO_PM_RINGS).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let cx = Ctx::new(&d, Model::new(cpu));
        // the command's search (seed 1, three stages): its rings take I12 and I13
        let b = search::Budget {
            attempts: 20,
            ii_span: 40,
            seed: 1,
            stages: 3,
            ..Default::default()
        };
        let s = search::search(&cx, b).expect("schedules").sched;
        let k = emit(&cx, &s).expect("emits");
        validate::validate(&cx, &s, &k).unwrap_or_else(|e| panic!("{cpu:?}: {e}"));
        let lines: Vec<&str> = k.asm.lines().map(str::trim).collect();
        let at = lines
            .windows(2)
            .position(|w| {
                w[0].starts_with("R0 = DM(") && w[0].ends_with(", I6);") && w[1].ends_with(" = R0;")
            })
            .unwrap_or_else(|| panic!("{cpu:?}: no data-register bounce\n{}", k.asm));
        let dst = lines[at + 1].trim_end_matches(" = R0;");
        assert!(dst.starts_with('I'), "{cpu:?}: {dst}");
        let word = lines[at].trim_start_matches("R0 = ");
        let mut bad = k.clone();
        bad.asm = k.asm.replacen(
            &format!("R0 = {word}\n    {dst} = R0;"),
            &format!("{dst} = {word}\n    NOP;"),
            1,
        );
        assert_ne!(bad.asm, k.asm, "{cpu:?}: the edit applies");
        let e = validate::validate(&cx, &s, &bad).expect_err("refused");
        assert!(e.contains("own DAG"), "{cpu:?}: {e}");
    }
}
/// A residual call whose routine writes the table object the kernel loads twice.
const TWO_COPIES: &str = "
kernel twocopies
lanes 1
region C table bus=any
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
obj C.k x=1.0f
u = load IN@0
k = load C.k
d = fsub u k
k2 = load C.k
e = fmul d k2
store OUT@0 e
guard call _rare if le on d reads C.k,OUT@0 writes C.k
";

// TRLC-LINKS: REQ-TC-893
/// A table object loaded on both buses has a copy in each block, and the routine of a
/// residual call writes every copy (docs/design/ksyn.md 3.4): the fired courses' later
/// iterations find the routine's value through either load. The kernel with its second
/// load moved to the other bus validates (before: the reference refreshed only the copy
/// it read, and refused it).
#[test]
fn residual_call_writes_every_copy() {
    use sharc_ksyn::ir::Kind;
    use sharc_ksyn::mrt::Bus;
    use sharc_ksyn::sched::PartKind;
    let d = ksd::parse(TWO_COPIES).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let cx = Ctx::new(&d, Model::new(cpu));
        let (mut s, _) = kernel(&cx);
        let table = |o: usize| matches!(cx.g.ops[o].kind, Kind::Load { obj: 0, .. });
        let loads: Vec<usize> = (0..s.parts.len())
            .filter(|&p| table(s.parts[p].op) && matches!(s.parts[p].kind, PartKind::Mem(_)))
            .collect();
        assert_eq!(loads.len(), 2, "{cpu:?}: two loads of C.k");
        let PartKind::Mem(first) = s.parts[loads[0]].kind else {
            unreachable!()
        };
        let other = if first == Bus::Dm { Bus::Pm } else { Bus::Dm };
        s.parts[loads[1]].kind = PartKind::Mem(other);
        let k = emit(&cx, &s).expect("emits");
        assert!(
            k.layout.place[0].iter().all(Option::is_some),
            "{cpu:?}: C.k on both buses"
        );
        validate::validate(&cx, &s, &k).expect("every copy written");
    }
}

// TRLC-LINKS: REQ-TC-893
/// Two terms that differ only below the depth a report shows read the same; the report
/// names the subterms where they first differ.
#[test]
fn mismatch_names_the_first_difference() {
    use sharc_ksyn::desc::Opc;
    use sharc_ksyn::sym::Terms;
    let mut t = Terms::default();
    let (a, b, c) = (t.leaf("a".into()), t.leaf("b".into()), t.leaf("c".into()));
    let deep = |t: &mut Terms, x| {
        let m = t.apply(Opc::FSub, vec![x, c]);
        let n = t.apply(Opc::FSub, vec![m, c]);
        t.apply(Opc::FSub, vec![n, c])
    };
    let (g, w) = (deep(&mut t, a), deep(&mut t, b));
    let got = [
        t.show(g, 1) == t.show(w, 1) && g != w,
        t.differing((g, w), 1) == " (first differing: a against b)",
        t.differing((g, g), 1).is_empty() && t.differing((a, b), 1).is_empty(),
    ];
    assert_eq!(
        got, [true; 3],
        "same display, first difference, none at the top"
    );
}

/// A two-lane SIMD exit kernel with a carried integer budget table word.
const BUDGET_EXIT: &str = "
kernel budexit
lanes 2
region C table bus=any
region S record bus=pm
region IN stream step=2 bus=dm
region OUT stream step=2 bus=dm
obj C.k x=1.0f y=1.0f
obj C.h x=0.5f y=0.25f
obj C.b x=4 y=4 int
obj S.s
u = load IN@0
k = load C.k
d = fsub u k
guard exit _rare if le on d writes C.k,C.h,C.b budget C.b
s = load S.s
h = load C.h
t = fmul u h
n = fadd t s
store S.s n
store OUT@0 t
";

/// A one-lane SISD exit kernel with a ring and a carried integer budget word.
const BUDGET_EXIT1: &str = "
kernel budexit1
lanes 1
region C table bus=any
region H ring len=8 step=1 bus=dm
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
obj C.k x=1.0f
obj C.h x=0.5f
obj C.b x=3 int
obj H.a at=0
obj H.b at=3
u = load IN@0
k = load C.k
d = fsub u k
guard exit _rare if le on d writes C.k,C.h,C.b budget C.b
a = load H.b
h = load C.h
t = fmul u h
y = fadd t a
store H.a y
store OUT@0 y
";

/// A two-lane residual call guard with `keep` and a carried integer budget word.
const BUDGET_CALL: &str = "
kernel budcall
lanes 2
region C table bus=any
region S record bus=pm
region IN stream step=2 bus=dm
region OUT stream step=2 bus=dm
obj C.k x=1.0f y=1.0f
obj C.h x=0.5f y=0.25f
obj C.b x=4 y=4 int
obj S.s
u = load IN@0
k = load C.k
s = load S.s
d = fsub u k
h = load C.h
t = fmul u h
n = fadd t s
store S.s n
store OUT@0 t
guard call _rare if le on d keep s writes C.k,C.h,C.b,S.s reads OUT@0 budget C.b
";

/// A two-lane exit kernel with `elapsed` tracking and no budget word.
const ELAPSED_EXIT: &str = "
kernel elexit
lanes 2
region C table bus=any
region S record bus=pm
region IN stream step=2 bus=dm
region OUT stream step=2 bus=dm
obj C.k x=1.0f y=1.0f
obj C.h x=0.5f y=0.25f
obj S.s
u = load IN@0
k = load C.k
d = fsub u k
guard exit _rare if le on d writes C.k,C.h elapsed
s = load S.s
h = load C.h
t = fmul u h
n = fadd t s
store S.s n
store OUT@0 t
";

// TRLC-LINKS: REQ-TC-939, REQ-TC-940, REQ-TC-941
/// Schedules, validates, and times tracked description `d` on `cpu` with `stages` stages.
fn check_tracked_kernel(d: &sharc_ksyn::desc::Desc, cpu: Cpu, stages: i32) {
    let cx = Ctx::new(d, Model::new(cpu));
    let b = search::Budget {
        attempts: 20,
        ii_span: 20,
        seed: 1,
        stages,
        ..Default::default()
    };
    let s = search::search_why(&cx, b)
        .unwrap_or_else(|e| panic!("{} {cpu:?} st={stages}: {e}", d.name))
        .sched;
    let k = emit(&cx, &s).expect("emits");
    validate::validate(&cx, &s, &k)
        .unwrap_or_else(|e| panic!("{} {cpu:?} st={stages}: {e}\n{}", d.name, k.asm));
    sharc_ksyn::timing::steady(&cx, &k)
        .unwrap_or_else(|e| panic!("{} {cpu:?} steady: {e}", d.name));
    sharc_ksyn::timing::fire_cycles(&cx, (&s, &k), 4)
        .unwrap_or_else(|e| panic!("{} {cpu:?} fire_cycles: {e}", d.name));
}

// TRLC-LINKS: REQ-TC-939, REQ-TC-940, REQ-TC-941
/// Budgeted and elapsed-tracked exit and call kernels (single- and multi-stage) schedule,
/// validate across forced-fire and guard-fire courses, and time on both CPUs.
#[test]
fn budget_and_elapsed_kernels_validate() {
    let configs = [
        (Cpu::Adsp2146x, 1),
        (Cpu::Adsp2146x, 3),
        (Cpu::Adsp2156x, 1),
        (Cpu::Adsp2156x, 3),
    ];
    for text in [BUDGET_EXIT, BUDGET_EXIT1, BUDGET_CALL, ELAPSED_EXIT] {
        let d = ksd::parse(text).expect("parses");
        let printed = ksd::print(&d);
        assert_eq!(
            ksd::parse(&printed).expect("reparses"),
            d,
            "round-trip {}",
            d.name
        );
        for (cpu, stages) in configs {
            check_tracked_kernel(&d, cpu, stages);
        }
    }
}

/// Mutation edits for [`changed_budget_code_fails`]: wrong clamp, skipped forced fires,
/// broken `k[elapsed]` zero-invariant, off-by-one elapsed/rem arithmetic, and wrong R0.
const BUDGET_MUTATIONS: [(&str, &str); 9] = [
    ("R1 = MIN(R0, R1);", "R1 = MAX(R0, R1);"),
    (
        "IF LT JUMP .L_budexit_forced;",
        "IF GT JUMP .L_budexit_forced;",
    ),
    (
        "IF GT JUMP .L_budexit_forced_seg;",
        "IF LT JUMP .L_budexit_forced_seg;",
    ),
    ("    R1 = 0;\n    PM(1, I", "    R1 = 1;\n    PM(1, I"),
    (
        "    CALL _rare;\n    R0 = 0;",
        "    CALL _rare;\n    R0 = 1;",
    ),
    (
        "    R1 = CURLCNTR;\n    R0 = R0 - R1;",
        "    R1 = CURLCNTR;\n    R0 = R0 + R1;",
    ),
    (
        "R0 = R0 + R1;\n    JUMP .L_budexit_next;",
        "R0 = R0 - R1;\n    JUMP .L_budexit_next;",
    ),
    (
        "R0 = R0 - 1;\n    JUMP .L_budexit_next;",
        "R0 = R0 + R0;\n    JUMP .L_budexit_next;",
    ),
    (
        "    I12 = DM(M7, I6);",
        "    R0 = 0;\n    I12 = DM(M7, I6);",
    ),
];

// TRLC-LINKS: REQ-TC-941
/// Mutation checks on budgeted kernels: wrong budget clamp, skipped forced fire (at `D == 0`
/// and at segment end), broken zero-invariant on `k[elapsed]`, elapsed off by one (in fire
/// stubs and at return), dropped `rem` addition, and wrong forced-fire `rem - 1` are all
/// refused by symbolic validation on both CPUs.
#[test]
fn changed_budget_code_fails() {
    let d = ksd::parse(BUDGET_EXIT).expect("parses");
    let mut tried = 0;
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let cx = Ctx::new(&d, Model::new(cpu));
        let (s, k) = kernel(&cx);
        validate::validate(&cx, &s, &k).expect("validates");
        for (from, to) in &BUDGET_MUTATIONS {
            let Some(off) = k.asm.find(from) else {
                continue;
            };
            tried += 1;
            let mut bad = k.clone();
            bad.asm = format!("{}{to}{}", &k.asm[..off], &k.asm[off + from.len()..]);
            let r = validate::validate(&cx, &s, &bad);
            assert!(r.is_err(), "{cpu:?}: {from:?} -> {to:?} passes");
        }
    }
    assert!(tried >= 16, "{tried} budget mutation edits applied");
}

// TRLC-LINKS: REQ-TC-939
/// Invalid `budget` / `elapsed` declarations are refused by description checking.
#[test]
fn invalid_budget_descriptions_refused() {
    let bad = [
        // Non-integer table word as budget.
        BUDGET_EXIT.replace("budget C.b", "budget C.k"),
        // Budget missing from writes.
        BUDGET_EXIT.replace("writes C.k,C.h,C.b", "writes C.k,C.h"),
        // Store after a tracked guard call.
        BUDGET_CALL.replace(
            "store OUT@0 t\nguard call _rare if le on d keep s writes C.k,C.h,C.b,S.s reads OUT@0 budget C.b",
            "guard call _rare if le on d keep s writes C.k,C.h,C.b,S.s reads OUT@0 budget C.b\nstore OUT@0 t",
        ),
    ];
    for text in bad {
        assert!(
            ksd::parse(&text).is_err(),
            "accepted bad description:\n{text}"
        );
    }
}

// TRLC-LINKS: REQ-TC-820, REQ-TC-821
/// An exit kernel whose first access after the guard on the record's chain is a lane-y
/// store: the chain's place at the guard is that store's word (the pair's second), so after
/// a fire the entry of the next iteration finds the chain where the steady body expects it.
#[test]
fn exit_lead_counts_a_lane_store_word() {
    let text = common::EXIT.replace("store S.s n\n", "store S.s n lane=y\n");
    assert_ne!(text, common::EXIT);
    let d = ksd::parse(&text).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let cx = Ctx::new(&d, Model::new(cpu));
        let (s, k) = kernel(&cx);
        validate::validate(&cx, &s, &k).expect("validates");
    }
}

/// The tracked kernels of [`budget_and_elapsed_kernels_validate`] with `leave C.q`: a
/// table word the routine writes, whose bit 31 after a fire makes the kernel leave.
fn leave_texts() -> [String; 3] {
    let q = |t: &str, writes: &str| {
        t.replace("obj C.h x=0.5f", "obj C.q x=1.0f y=1.0f\nobj C.h x=0.5f")
            .replace(writes, &format!("{writes},C.q"))
    };
    [
        q(BUDGET_EXIT, "writes C.k,C.h,C.b"),
        q(BUDGET_CALL, "writes C.k,C.h,C.b,S.s"),
        q(ELAPSED_EXIT, "writes C.k,C.h"),
    ]
    .map(|t| {
        t.replace(" budget C.b\n", " budget C.b leave C.q\n")
            .replace(" elapsed\n", " elapsed leave C.q\n")
    })
}

// TRLC-LINKS: REQ-TC-1100, REQ-TC-1101, REQ-TC-1105
/// Tracked kernels with `leave` (exit and call guards, budget and elapsed, one and three
/// stages, both CPUs) validate with the routine setting the leave word at every fire of
/// every course (prologue, loop, epilogue, the one-iteration entry, forced fires); the
/// description round-trips, and the search's cache key ignores `leave`.
#[test]
fn leave_kernels_validate_at_every_fire() {
    for text in leave_texts() {
        let d = ksd::parse(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        assert!(d.leave().is_some(), "{text}");
        assert_eq!(ksd::parse(&ksd::print(&d)).expect("reparses"), d);
        let plain = d.without_leave();
        let b = search::Budget::default();
        let configs = [Cpu::Adsp2146x, Cpu::Adsp2156x].map(|c| [(c, 1), (c, 3)]);
        for (cpu, stages) in configs.into_iter().flatten() {
            let key = |d| sharc_ksyn::cache::key(&Ctx::new(d, Model::new(cpu)), &b);
            assert_eq!(key(&d), key(&plain), "{} {cpu:?}: leave in the key", d.name);
            check_tracked_kernel(&d, cpu, stages);
        }
    }
}

// TRLC-LINKS: REQ-TC-1101
/// Mutations of the leave code are refused by validation on both CPUs: the test inverted
/// (leaving on every fire), the `left` store dropped, `left` off by one, the iteration base
/// advanced by the whole count.
#[test]
fn changed_leave_code_fails() {
    let text = &leave_texts()[0];
    let d = ksd::parse(text).expect("parses");
    let mut tried = 0;
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let cx = Ctx::new(&d, Model::new(cpu));
        let (s, k) = kernel(&cx);
        validate::validate(&cx, &s, &k).expect("validates");
        let left = k.left.expect("a left word");
        let store = k
            .asm
            .lines()
            .find(|l| l.contains(&format!("({left}, I")) && l.trim_end().ends_with("= R0;"))
            .expect("the left store")
            .to_string();
        let edits = [
            (
                "IF LT JUMP .L_budexit_leave;".to_string(),
                "IF GE JUMP .L_budexit_leave;".to_string(),
            ),
            (format!("{store}\n"), String::new()),
            (format!("{store}\n"), format!("    R0 = R0 + 1;\n{store}\n")),
            ("    R0 = R0 - R1;\n".to_string(), String::new()),
        ];
        for (from, to) in &edits {
            let Some(off) = k.asm.find(from.as_str()) else {
                continue;
            };
            tried += 1;
            let mut bad = k.clone();
            bad.asm = format!("{}{to}{}", &k.asm[..off], &k.asm[off + from.len()..]);
            let r = validate::validate(&cx, &s, &bad);
            assert!(r.is_err(), "{cpu:?}: {from:?} -> {to:?} passes");
        }
    }
    assert!(tried >= 6, "{tried} leave mutation edits applied");
}

// TRLC-LINKS: REQ-TC-1100
/// `leave` is refused on an untracked guard, on an object that is not a table word, on one
/// the routine does not write, and twice.
#[test]
fn invalid_leave_descriptions_refused() {
    let text = &leave_texts()[0];
    let bad = [
        text.replace(" budget C.b leave C.q", " leave C.q"),
        text.replace("leave C.q", "leave S.s"),
        text.replace("writes C.k,C.h,C.b,C.q", "writes C.k,C.h,C.b"),
        text.replace("leave C.q", "leave C.q leave C.q"),
    ];
    for t in bad {
        assert_ne!(&t, text);
        assert!(ksd::parse(&t).is_err(), "accepted bad description:\n{t}");
    }
}
