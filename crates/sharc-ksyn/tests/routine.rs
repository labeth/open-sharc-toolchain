// SPDX-License-Identifier: GPL-3.0-or-later
//! The routine compiler (REQ-TC-785): a description's rare routine is compiled for its
//! kernel on both CPUs and passes the per-block symbolic validation; a routine with any of
//! its instructions replaced by a NOP fails it.

#[allow(dead_code)]
mod common;

use common::RARE;
use sharc_isa::target::Cpu;
use sharc_ksyn::emit::{emit, Kernel};
use sharc_ksyn::remit::{self, RoutineOut};
use sharc_ksyn::{ksd, model::Model, prep::Ctx, rvalidate, search};

// TRLC-LINKS: REQ-TC-785
/// The kernel and the routine of `text` on `cpu`.
fn compiled(text: &str, cpu: Cpu) -> (Ctx<'static>, Kernel, RoutineOut) {
    let d = Box::leak(Box::new(ksd::parse(text).expect("parses")));
    let cx = Ctx::new(d, Model::new(cpu));
    let b = search::Budget {
        attempts: 20,
        ii_span: 16,
        seed: 3,
        stages: 1,
        ..Default::default()
    };
    let f = search::search(&cx, b).expect("schedules");
    let k = emit(&cx, &f.sched).expect("emits");
    let r = remit::compile(&cx, &k)
        .expect("compiles")
        .expect("has a routine");
    (cx, k, r)
}

// TRLC-LINKS: REQ-TC-785
#[test]
fn routine_compiles_and_validates() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (cx, k, r) = compiled(RARE, cpu);
        rvalidate::validate(&cx, &k, &r).unwrap_or_else(|e| panic!("{cpu:?}: {e}"));
    }
}

// TRLC-LINKS: REQ-TC-785
/// The routine with line `n` of its text replaced by `line`.
fn changed(r: &RoutineOut, n: usize, line: String) -> RoutineOut {
    let mut m: Vec<String> = r.asm.lines().map(ToString::to_string).collect();
    m[n] = line;
    RoutineOut {
        asm: m.join("\n"),
        ..r.clone()
    }
}

/// Conditions and their opposites.
const FLIPS: [(&str, &str); 8] = [
    ("LE", "GT"),
    ("GT", "LE"),
    ("LT", "GE"),
    ("GE", "LT"),
    ("EQ", "NE"),
    ("NE", "EQ"),
    ("NOT SZ", "SZ"),
    ("SZ", "NOT SZ"),
];

// TRLC-LINKS: REQ-TC-785
/// Line `l` with its condition flipped (none: not conditional).
fn flipped(l: &str) -> Option<String> {
    let rest = l.trim().strip_prefix("IF ")?;
    let (from, to) = FLIPS
        .iter()
        .find(|(a, _)| rest.starts_with(&format!("{a} ")))?;
    Some(format!("    IF {to}{}", &rest[from.len()..]))
}

// TRLC-LINKS: REQ-TC-785
#[test]
fn changed_routines_fail_validation() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (cx, k, r) = compiled(RARE, cpu);
        rvalidate::validate(&cx, &k, &r).expect("the routine validates");
        let lines: Vec<&str> = r.asm.lines().collect();
        let insns = lines
            .iter()
            .enumerate()
            .filter(|(_, l)| l.starts_with("    "));
        let removed = insns.filter(|(_, l)| l.trim() != "NOP;");
        let still: Vec<&str> = removed
            .filter(|(n, _)| {
                rvalidate::validate(&cx, &k, &changed(&r, *n, "    NOP;".into())).is_ok()
            })
            .map(|(_, l)| l.trim())
            .collect();
        assert!(
            still.is_empty(),
            "{cpu:?}: removing these still validates: {still:?}"
        );
        let flips = lines
            .iter()
            .enumerate()
            .filter_map(|(n, l)| Some((n, *l, flipped(l)?)));
        let mut count = 0;
        for (n, l, f) in flips {
            let bad = changed(&r, n, f);
            assert!(
                rvalidate::validate(&cx, &k, &bad).is_err(),
                "{cpu:?}: {l} flipped validates"
            );
            count += 1;
        }
        assert!(count > 0, "{cpu:?}: no conditions");
    }
}

// TRLC-LINKS: REQ-TC-885
/// Mutation: the routine with the restore of a register it must keep dropped (a
/// callee-saved index or data register the kernel's frame does not save, a kernel register,
/// or a caller-saved one of the kernel's that the run-time call may write) is refused: the
/// register is not kept at the return. Each saved register of the routine on both CPUs (the
/// line becomes a NOP).
#[test]
fn unsaved_kept_register_fails() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (cx, k, r) = compiled(RARE, cpu);
        let ki = remit::keeps(&k)[1];
        assert!(!r.facts.slots.is_empty(), "{cpu:?}: nothing saved");
        let ring = format!("I{}", r.facts.ring_i);
        assert!(
            ki >> r.facts.ring_i & 1 == 0 || r.facts.slots.contains(&ring),
            "{cpu:?}: {ring} is kept and not saved"
        );
        // the pointers loaded again after the division: pointers_come_back_after_the_division
        let again = |n: &str| {
            let i = n.strip_prefix('I').and_then(|i| i.parse::<u8>().ok());
            i.is_some_and(|i| r.facts.restored >> i & 1 != 0)
        };
        for name in r.facts.slots.iter().filter(|n| !again(n)) {
            let lines = without_restore(&r.asm, name);
            let bad = RoutineOut {
                asm: lines,
                ..r.clone()
            };
            let e = rvalidate::validate(&cx, &k, &bad).expect_err("refused");
            assert!(
                e.contains(&format!("{name} is not kept")),
                "{cpu:?} {name}: {e}"
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-885
/// Routine text `asm` with the restore of saved register `name` (`name = MEM;` for its
/// save `MEM = name;`) a NOP.
fn without_restore(asm: &str, name: &str) -> String {
    let tail = format!(" = {name};");
    let mem = asm
        .lines()
        .map(str::trim)
        .find_map(|l| l.strip_suffix(&tail));
    let restore = format!("{name} = {};", mem.expect("a save"));
    let nop = |l: &str| match l.trim() == restore {
        true => "    NOP;".to_string(),
        false => l.to_string(),
    };
    asm.lines().map(nop).collect::<Vec<_>>().join("\n")
}

// TRLC-LINKS: REQ-TC-886
/// Mutation: the routine's DAG1 instance register loaded through I6 (its own DAG, PGR 9-13)
/// instead of through a data register is refused.
#[test]
fn same_dag_load_fails() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (cx, k, r) = compiled(RARE, cpu);
        let lines: Vec<&str> = r.asm.lines().collect();
        let at = lines
            .windows(2)
            .position(|w| w[0].contains(", I6);") && w[1].trim().starts_with('I'))
            .expect("an instance load through a data register");
        let (dst, _) = lines[at + 1].trim().split_once(" = ").expect("a move");
        let (_, word) = lines[at].trim().split_once(" = ").expect("a load");
        let mut bad: Vec<String> = lines.iter().map(ToString::to_string).collect();
        bad[at] = format!("    {dst} = {word}");
        bad[at + 1] = "    NOP;".into();
        let bad = RoutineOut {
            asm: bad.join("\n"),
            ..r.clone()
        };
        let e = rvalidate::validate(&cx, &k, &bad).expect_err("refused");
        assert!(e.contains("own DAG"), "{cpu:?}: {e}");
    }
}

// TRLC-LINKS: REQ-TC-887
/// Mutation: RARE's routine word of its circular stream read at its offset from the pointer
/// (`DM(-1, I4)`, a pre-modify address that does not wrap) instead of through the pointer
/// moved there (`MODIFY(I4, -1); .. DM(0, I4)`) is refused: at the buffer's start it reads
/// below it. Both CPUs.
#[test]
fn unwrapped_circular_read_fails() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (cx, k, r) = compiled(RARE, cpu);
        let lines: Vec<&str> = r.asm.lines().collect();
        let at = lines
            .iter()
            .position(|l| l.trim().starts_with("MODIFY(I") && !l.contains("I7"))
            .expect("a circular stream pointer moved");
        let (i, off) = lines[at].trim()["MODIFY(".len()..]
            .trim_end_matches(");")
            .split_once(", ")
            .expect("MODIFY(I, k)");
        let zero = format!("DM(0, {i})");
        let mut bad: Vec<String> = lines.iter().map(ToString::to_string).collect();
        bad[at] = "    NOP;".into();
        let used = bad
            .iter()
            .position(|l| l.contains(&zero))
            .expect("a read at 0");
        bad[used] = bad[used].replace(&zero, &format!("DM({off}, {i})"));
        let bad = RoutineOut {
            asm: bad.join("\n"),
            ..r.clone()
        };
        let e = rvalidate::validate(&cx, &k, &bad).expect_err("refused");
        assert!(e.contains("description's"), "{cpu:?}: {e}");
    }
}

// TRLC-LINKS: REQ-TC-885
/// A kernel pointer in a caller-saved index register (RARE: the circular stream's I4) that
/// the routine reads is loaded again from its slot after the run-time division, so a block
/// after the call reads the pointer, not what the call left (trk1_rt on the 2146x: the ring
/// pointer I13 read after a division). Mutation: without those loads the validation refuses
/// the routine. Both CPUs.
#[test]
fn pointers_come_back_after_the_division() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (cx, k, r) = compiled(RARE, cpu);
        assert!(r.facts.restored != 0, "{cpu:?}: no pointer loaded again");
        let bad = RoutineOut {
            asm: without_reloads(&r.asm),
            ..r.clone()
        };
        let e = rvalidate::validate(&cx, &k, &bad).expect_err("refused");
        assert!(e.contains("loaded again after the calls"), "{cpu:?}: {e}");
    }
}

// TRLC-LINKS: REQ-TC-885
/// Routine `asm` with the pointer loads after the division's delay slots made `NOP`s: the
/// words that load an index register from the stack, or load `R2` and move it to one.
fn without_reloads(asm: &str) -> String {
    let lines: Vec<&str> = asm.lines().collect();
    let call = lines
        .iter()
        .position(|l| l.contains("__sharc_fdiv (DB)"))
        .expect("a division");
    let mut bad: Vec<String> = lines.iter().map(ToString::to_string).collect();
    for l in bad.iter_mut().skip(call + 3) {
        if !is_reload(l.trim()) {
            break;
        }
        *l = "    NOP;".into();
    }
    bad.join("\n")
}

// TRLC-LINKS: REQ-TC-885
/// Whether word `t` loads a pointer again: from the stack, or by `R2`.
fn is_reload(t: &str) -> bool {
    let load = t.starts_with('I') && t.contains("I7)") || t.starts_with("R2 = DM(");
    load || t.starts_with('I') && t.ends_with("= R2;")
}

// TRLC-LINKS: REQ-TC-902
/// A kernel that stores a lane on BTF (`IF NOT TF`, RARE with a lane-y record store, the
/// serial schedule with the setting on) gets a routine that sets BTF again (PEx set, PEy
/// clear) at its return, after the division that may change ASTAT; the kernel and the
/// routine validate. Mutation: without those bit operations the routine is refused. Both
/// CPUs.
#[test]
fn routine_sets_btf_back_for_conditional_lane_stores() {
    let text = RARE
        .replacen("obj S.s\n", "obj S.s\nobj S.q\n", 1)
        .replacen(
            "guard call _rare",
            "store S.q t lane=y\nguard call _rare",
            1,
        );
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let d = Box::leak(Box::new(ksd::parse(&text).expect("parses")));
        let cx = Ctx::new(d, Model::new(cpu).with_tf(true));
        let hit = sharc_ksyn::core::serial(&cx, true)
            .expect("no cap")
            .expect("a serial schedule");
        assert!(hit.spills.is_empty(), "{cpu:?}: spills");
        let k = emit(&cx, &hit.sched).expect("emits");
        sharc_ksyn::validate::validate(&cx, &hit.sched, &k).expect("the kernel validates");
        assert!(
            k.tf && k.asm.contains("IF NOT TF"),
            "{cpu:?}: no conditional lane store"
        );
        let r = remit::compile(&cx, &k)
            .expect("compiles")
            .expect("a routine");
        rvalidate::validate(&cx, &k, &r).unwrap_or_else(|e| panic!("{cpu:?}: {e}"));
        let bad: Vec<String> = (r.asm.lines())
            .map(|l| match l.contains("ASTAT") {
                true => "    NOP;".to_string(),
                false => l.to_string(),
            })
            .collect();
        let bad = RoutineOut {
            asm: bad.join("\n"),
            ..r.clone()
        };
        let e = rvalidate::validate(&cx, &k, &bad).expect_err("refused");
        assert!(e.contains("BTF"), "{cpu:?}: {e}");
    }
}
