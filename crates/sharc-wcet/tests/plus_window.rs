//! The SHARC+ stall window against the simulator: a hazard's producer, `d - 1` NOPs and its
//! consumer run on the simulator's SHARC+ core (ADSP-2156x); the cycles beyond the same
//! program with a harmless producer are the stall the simulator charges at distance `d`. The
//! analyser's pipeline model (`pipe::stalls_on` with the SHARC+ machine) must charge at least
//! that at every distance, out to the end of the window (4 for DAG loads, 6 for CJUMP), and
//! the ADSP-2146x model must stay as it was (2 and 1, nothing beyond).

use sharc::{NullBus, Sharc};
use sharc_isa::machine::Machine;
use sharc_isa::target::Cpu;
use sharc_isa::{decode, Insn, Space};
use sharc_obj::{Object, Width};
use sharc_wcet::pipe::{info_on, stalls_on, PipeState};

const PROLOGUE: &str = "    .section .data;\n_buf: .space 16;\n    .section .text;\n\
    .global _start;\n_start:\n    M4 = 0; M5 = 1; L4 = 0; L6 = 0; L7 = 0; I4 = _buf; R4 = _buf;\n\
    I7 = _buf; I6 = _buf; R0 = 0;\n    NOP; NOP; NOP; NOP; NOP; NOP; NOP; NOP;\n";

/// A test program's parts: setup code, the hazard's producer and its consumer.
struct Code<'a> {
    setup: &'a str,
    prod: &'a str,
    cons: &'a str,
}

/// `setup`, then `prod`, `d - 1` NOPs and `cons` (labelled `_prod`, `_cons`), then idles.
fn program(c: &Code, d: u32) -> String {
    let Code { setup, prod, cons } = c;
    let nops = "    NOP;\n".repeat(d as usize - 1);
    format!(
        "{PROLOGUE}{setup}\n_prod: {prod}\n{nops}_cons: {cons}\n\
         NOP; NOP; NOP; NOP; NOP; NOP; NOP; NOP;\n.Lh: IDLE;\n    JUMP .Lh;\n"
    )
}

fn link(asm: &str, cpu: Cpu) -> Object {
    let o = sharc_as::Options {
        cpu,
        ..Default::default()
    };
    let (obj, d) = sharc_as::assemble_str("w.s", asm, &o);
    let obj = obj.unwrap_or_else(|| panic!("{asm}\n{}", d.errors.join("\n")));
    let map = match cpu {
        Cpu::Adsp2146x => include_str!("../../sharc-ld/mem/adsp21469.mem"),
        Cpu::Adsp2156x => include_str!("../../sharc-ld/mem/adsp21569.mem"),
    };
    let mem = sharc_ld::memory::MemoryMap::parse(map).unwrap();
    let inputs = [sharc_ld::Input {
        name: "w.s".into(),
        obj,
    }];
    sharc_ld::link(&inputs, &mem, &sharc_ld::Options::default())
        .unwrap()
        .exe
}

fn sym(exe: &Object, n: &str) -> u32 {
    exe.symbols.iter().find(|s| s.name == n).unwrap().value
}

/// Simulated cycles from `_start` to the IDLE.
fn cycles(exe: &Object, cpu: Cpu) -> u64 {
    let mut s = Sharc::new(450_000_000);
    if cpu != Cpu::Adsp2146x {
        s.set_cpu(cpu);
    }
    for sec in exe
        .sections
        .iter()
        .filter(|x| x.flags.alloc && !x.flags.nobits)
    {
        match sec.width {
            Width::W48 => s.load_pm48(sec.addr, &sec.data).unwrap(),
            Width::W32 => {
                let w: Vec<u32> = sec.data.iter().map(|x| *x as u32).collect();
                s.write_dm32(sec.addr, &w).unwrap()
            }
            w => panic!("section {} width {w:?}", sec.name),
        }
    }
    s.core.pc = sym(exe, "_start");
    let (mut c, mut n) = (0u64, 0);
    while !s.core.idle {
        c += s.step(&mut NullBus).unwrap() as u64;
        n += 1;
        assert!(n < 10_000, "no IDLE");
    }
    c
}

/// The instruction at `a`.
fn insn_at(exe: &Object, a: u32) -> Insn {
    let sec = exe
        .sections
        .iter()
        .find(|s| s.width == Width::W48 && (s.addr..s.addr + s.data.len() as u32).contains(&a))
        .unwrap();
    decode(sec.data[(a - sec.addr) as usize], Space::Isa).unwrap()
}

/// The model's stall of `_cons` after `_prod` and the NOPs between them.
fn model(exe: &Object, cpu: Cpu) -> u32 {
    let m: &dyn Machine = cpu.machine();
    let (p, c) = (sym(exe, "_prod"), sym(exe, "_cons"));
    let mut st = PipeState::default();
    for a in p..c {
        st = st.push_on(m, info_on(m, &insn_at(exe, a), false));
    }
    stalls_on(m, (&insn_at(exe, c), &st), false)
}

/// (simulated stall, model stall) at distances 1..=`max`.
fn sweep(
    cpu: Cpu,
    (setup, prod, harmless, cons): (&str, &str, &str, &str),
    max: u32,
) -> Vec<(u32, u32)> {
    (1..=max)
        .map(|d| {
            let hit = link(&program(&Code { setup, prod, cons }, d), cpu);
            let base = link(
                &program(
                    &Code {
                        setup,
                        prod: harmless,
                        cons,
                    },
                    d,
                ),
                cpu,
            );
            let sim = cycles(&hit, cpu) - cycles(&base, cpu);
            (sim as u32, model(&hit, cpu))
        })
        .collect()
}

fn check(name: &str, v: &[(u32, u32)], sim_want: &[u32]) {
    eprintln!("{name}: (sim, model) by distance {v:?}");
    let sim: Vec<u32> = v.iter().map(|x| x.0).collect();
    assert_eq!(sim, sim_want, "{name}: the simulator's stalls changed");
    for (d, &(s, m)) in (1..).zip(v) {
        assert!(m >= s, "{name}: distance {d}: model {m} < simulator {s}");
    }
}

// TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
/// I and M register loads, then an address from them: 4, 3, 2, 1 on SHARC+.
#[test]
fn plus_dag_load_window() {
    let p = Cpu::Adsp2156x;
    let i = sweep(p, ("", "I4 = R4;", "R5 = R4;", "R1 = DM(I4, M4);"), 5);
    check("I load", &i, &[4, 3, 2, 1, 0]);
    let m = sweep(p, ("", "M4 = R0;", "R5 = R0;", "R1 = DM(I4, M4);"), 5);
    check("M load", &m, &[4, 3, 2, 1, 0]);
}

// TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
/// A conditional DAG load on a condition set just before: one more (5 down to 1).
#[test]
fn plus_conditional_dag_load_window() {
    let p = Cpu::Adsp2156x;
    let v = sweep(
        p,
        (
            "    R0 = R0 - R0;",
            "IF EQ I4 = R4;",
            "IF EQ R5 = R4;",
            "R1 = DM(I4, M4);",
        ),
        6,
    );
    check("cond I load", &v, &[5, 4, 3, 2, 1, 0]);
}

/// CJUMP (DB) at `_prod`, `use_` `d` instructions later (in a delay slot for d = 1, 2).
fn cjump_program(d: u32, use_: &str) -> String {
    let mut body = vec!["CJUMP .Lt (DB);".to_string(), "NOP;".into(), "NOP;".into()];
    body.extend((3..=d).map(|_| "NOP;".to_string()));
    body[d as usize] = format!("_cons: {use_}");
    body.insert(3, ".Lt:".into());
    let text = body.join("\n    ");
    program(
        &Code {
            setup: "",
            prod: &text,
            cons: "NOP;",
        },
        1,
    )
    .replace("_cons: NOP;", "NOP;")
}

// TRLC-LINKS: REQ-TC-698, REQ-TC-110, REQ-TC-095
/// CJUMP (DB), then I7 used for an address `d` instructions later: the model charges PRM table
/// 4-40 rows 1-2 (6 down to 1) and at least what the simulator charges.
#[test]
fn plus_cjump_i67_window() {
    let p = Cpu::Adsp2156x;
    let m = p.machine();
    let mut seen = vec![];
    for d in 1..=7u32 {
        let hit = link(&cjump_program(d, "R1 = DM(I7, M4);"), p);
        let base = link(&cjump_program(d, "R1 = DM(I4, M4);"), p);
        let sim = (cycles(&hit, p) - cycles(&base, p)) as u32;
        let (a, c) = (sym(&hit, "_prod"), sym(&hit, "_cons"));
        let mut st = PipeState::default();
        for x in a..c {
            st = st.push_on(m, info_on(m, &insn_at(&hit, x), false));
        }
        let model = stalls_on(m, (&insn_at(&hit, c), &st), false);
        seen.push((sim, model));
        assert_eq!(model, 7u32.saturating_sub(d), "distance {d}");
        assert!(
            model >= sim,
            "distance {d}: model {model} < simulator {sim}"
        );
    }
    eprintln!("cjump I7: (sim, model) by distance {seen:?}");
}

// TRLC-LINKS: REQ-TC-110
/// Both multiplier operands from one ALU result, N-1 and N-2 (PRM table 4-36 row 2).
#[test]
fn plus_mul_operands_window() {
    let p = Cpu::Adsp2156x;
    let v = sweep(
        p,
        (
            "",
            "R2 = R2 + R3, R3 = R2 - R3;",
            "R5 = R2 + R3, R6 = R2 - R3;",
            "R8 = R2 * R3 (SSI);",
        ),
        3,
    );
    for (d, &(s, m)) in (1..).zip(&v) {
        assert!(m >= s, "distance {d}: model {m} < simulator {s}");
    }
    eprintln!("mul operands: {v:?}");
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-090
/// The ADSP-2146x model is unchanged: DAG loads stall 2 and 1, nothing from N-3 on.
#[test]
fn adsp2146x_window_unchanged() {
    let a = Cpu::Adsp2146x;
    let v = sweep(a, ("", "I4 = R4;", "R5 = R4;", "R1 = DM(I4, M4);"), 3);
    check("2146x I load", &v, &[2, 1, 0]);
    assert_eq!(v.iter().map(|x| x.1).collect::<Vec<_>>(), [2, 1, 0]);
    assert_eq!(sharc_wcet::pipe::depth(a.machine()), 2);
    assert_eq!(sharc_wcet::pipe::depth(Cpu::Adsp2156x.machine()), 6);
}
