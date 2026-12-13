// SPDX-License-Identifier: GPL-3.0-or-later
//! Kernel instances on the `sharc` simulator of both CPUs (REQ-TC-884): two instances of one
//! kernel called in turn give each instance's results of its calls alone, and a call nested
//! in the guard's routine (as an interrupt would make it) leaves the outer call's results and
//! gives the nested instance's results of its calls alone. A kernel keeps nothing static
//! (REQ-TC-882), so neither the other instance nor the nesting can reach its state.

#[allow(dead_code)]
mod common;
#[path = "common/sim.rs"]
mod sim;

use sharc::Sharc;
use sharc_isa::target::Cpu;
use sharc_ksyn::emit::{emit, Kernel};
use sharc_ksyn::{ksd, model::Model, prep::Ctx, search};
use sim::{buffers, call, fill_inst, link, link_routine, link_text, loaded, sym, BUF};

/// Iterations of each call.
const COUNT: u32 = 6;

// TRLC-LINKS: REQ-TC-884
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

// TRLC-LINKS: REQ-TC-884
/// The kernel of description `text` for `cpu`.
fn kernel(text: &str, cpu: Cpu) -> (String, Kernel) {
    let d = ksd::parse(text).expect("parses");
    let cx = Ctx::new(&d, Model::new(cpu));
    let f = search::search(&cx, budget()).expect("schedules");
    (d.name.clone(), emit(&cx, &f.sched).expect("emits"))
}

/// An instance and its stream buffers: (DM part, PM part, buffer suffix).
type Inst = (&'static str, &'static str, &'static str);
const A: Inst = ("_inst", "_inst_pm", "");
const B: Inst = ("_inst2", "_inst2_pm", "B");

// TRLC-LINKS: REQ-TC-884
/// The call arguments of instance `i`: its DM part, its buffers, the count.
fn args(exe: &sharc_obj::Object, k: &Kernel, i: Inst) -> Vec<u32> {
    let mut a = vec![sym(exe, i.0)];
    let bufs = buffers(k);
    a.extend(
        bufs[..k.streams]
            .iter()
            .map(|b| sym(exe, &format!("{b}{}", i.2))),
    );
    a.push(COUNT);
    a
}

// TRLC-LINKS: REQ-TC-884
/// Set up instance `i` and its buffers: blocks 1.0, buffer word n `seed + n / 4`.
fn prepare(s: &mut Sharc, (exe, k): (&sharc_obj::Object, &Kernel), (i, seed): (Inst, f32)) {
    fill_inst(s, k, (sym(exe, i.0), sym(exe, i.1)));
    for b in buffers(k) {
        let words: Vec<u32> = (0..BUF)
            .map(|n| (seed + n as f32 / 4.0).to_bits())
            .collect();
        s.write_dm32(sym(exe, &format!("{b}{}", i.2)), &words)
            .expect("buffer");
    }
}

// TRLC-LINKS: REQ-TC-884
/// The words of instance `i`: both parts and its buffers.
fn words(s: &Sharc, (exe, k): (&sharc_obj::Object, &Kernel), i: Inst) -> Vec<u32> {
    let mut at = vec![(sym(exe, i.0), k.inst.dm), (sym(exe, i.1), k.inst.pm)];
    at.extend(
        buffers(k)
            .iter()
            .map(|b| (sym(exe, &format!("{b}{}", i.2)), BUF)),
    );
    at.iter()
        .flat_map(|&(a, n)| (0..n).map(move |w| a + w))
        .map(|a| s.read_dm32(a).expect("word"))
        .collect()
}

// TRLC-LINKS: REQ-TC-884
/// A loaded program of kernel `k` with both instances prepared (A from 0.5, B from 2.0).
fn program(exe: &sharc_obj::Object, k: &Kernel) -> Sharc {
    let mut s = loaded(exe, k, COUNT);
    prepare(&mut s, (exe, k), (A, 0.5));
    prepare(&mut s, (exe, k), (B, 2.0));
    s
}

// TRLC-LINKS: REQ-TC-884
/// The guard routine's symbol of description `text` (empty: none).
fn guard(text: &str) -> String {
    let d = ksd::parse(text).expect("parses");
    d.stmts
        .iter()
        .find_map(|s| match s {
            sharc_ksyn::desc::Stmt::Guard { sym, .. } => Some(sym.clone()),
            _ => None,
        })
        .unwrap_or_default()
}

// TRLC-LINKS: REQ-TC-884
/// Calls of two instances in turn (A, B, A, B) give each its words of two calls alone.
#[test]
fn two_instances_interleaved() {
    let texts = [
        common::RESID1,
        common::SCATTER_RING,
        common::EXIT,
        common::PATCHES,
    ];
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        for text in texts {
            interleaved(text, cpu);
        }
    }
}

// TRLC-LINKS: REQ-TC-884
/// [`two_instances_interleaved`] for one description and CPU.
fn interleaved(text: &str, cpu: Cpu) {
    let (name, k) = kernel(text, cpu);
    let exe = link(&k, (&format!("_{name}"), &guard(text)), cpu);
    let alone = |i: Inst| {
        let mut s = program(&exe, &k);
        call(&mut s, &exe, &args(&exe, &k, i));
        call(&mut s, &exe, &args(&exe, &k, i));
        words(&s, (&exe, &k), i)
    };
    let mut s = program(&exe, &k);
    for i in [A, B, A, B] {
        call(&mut s, &exe, &args(&exe, &k, i));
    }
    assert_eq!(words(&s, (&exe, &k), A), alone(A), "{name} {cpu:?}: A");
    assert_eq!(words(&s, (&exe, &k), B), alone(B), "{name} {cpu:?}: B");
}

/// Registers the nesting routine saves (one lane: no S registers): all an interrupt's
/// handler would, the frame and stack pointers (and their B and L) aside.
fn saved_regs() -> Vec<String> {
    let mut r: Vec<String> = (0..16).map(|n| format!("R{n}")).collect();
    r.extend(
        (0..16)
            .filter(|n| *n != 6 && *n != 7)
            .map(|n| format!("I{n}")),
    );
    r.extend((0..16).map(|n| format!("M{n}")));
    // B6 and B7 would set the frame and stack pointers (a B write sets its I)
    for g in ["B", "L"] {
        r.extend(
            (0..16)
                .filter(|n| *n != 6 && *n != 7)
                .map(|n| format!("{g}{n}")),
        );
    }
    r.extend(["MODE1", "ASTATX"].map(String::from));
    r
}

// TRLC-LINKS: REQ-TC-884
/// A guard routine that, when not nested itself (`_t_flag` 0), saves every register below
/// the stack pointer, sets the ABI's state (L registers 0, the constant M registers, no
/// broadcast or SIMD), counts itself in `_t_n` and calls `func` on instance B, then restores
/// everything. Nested, it returns at once.
fn nesting_routine(func: &str, k: &Kernel) -> String {
    let regs = saved_regs();
    // slots: 1 the stack argument, 2 R0, 3 ASTATX at the entry, 4 + j register j
    let n = regs.len() + 4;
    let mut s = format!("    MODIFY(I7, -{n});\n    DM(2, I7) = R0;\n    DM(3, I7) = ASTATX;\n");
    s += "    R0 = DM(_t_flag);\n    R0 = PASS R0;\n    IF NE JUMP .Lt_inner;\n";
    let (save, restore) = save_code(&regs);
    s += &save;
    s += "    R0 = 1;\n    DM(_t_flag) = R0;\n    R0 = DM(_t_n);\n    R1 = 1;\n";
    s += "    R0 = R0 + R1;\n    DM(_t_n) = R0;\n";
    s += "    BIT CLR MODE1 0xE00000;\n    NOP;\n";
    for l in 0..16 {
        s += &format!("    L{l} = 0;\n");
    }
    s += "    M5 = 0; M6 = 1; M7 = -1; M13 = 0; M14 = 1; M15 = -1;\n";
    s += &call_code(func, k);
    s += "    R0 = 0;\n    DM(_t_flag) = R0;\n";
    s += &restore;
    s += ".Lt_inner:\n    R0 = DM(2, I7);\n    ASTATX = DM(3, I7);\n";
    s + &format!("    MODIFY(I7, {n});\n    RTS;\n")
}

// TRLC-LINKS: REQ-TC-884
/// The saves of `regs` (but the first) at slots `4 + j` and their restores: DAG1 registers
/// through I15 (a register is not stored through one of its own DAG), the others through I7.
fn save_code(regs: &[String]) -> (String, String) {
    let dag1 = |r: &str| r[1..].parse::<u8>().is_ok_and(|n| n < 8) && "IMBL".contains(&r[..1]);
    let mem = |j: usize, r: &str| match dag1(r) {
        true => format!("PM({}, I15)", 4 + j),
        false => format!("DM({}, I7)", 4 + j),
    };
    let order: Vec<(usize, &String)> = regs.iter().enumerate().skip(1).collect();
    let (d1, rest): (Vec<_>, Vec<_>) = order.iter().partition(|(_, r)| dag1(r));
    let mut save = String::new();
    for (j, r) in rest.iter().chain([&(0, &String::new())]).chain(&d1) {
        save += &match r.is_empty() {
            true => "    I15 = I7;\n".to_string(),
            false => format!("    {} = {r};\n", mem(*j, r)),
        };
    }
    let mut restore = "    I15 = I7;\n".to_string();
    for (j, r) in d1.iter().rev().chain(rest.iter().rev()) {
        restore += &format!("    {r} = {};\n", mem(*j, r));
    }
    (save, restore)
}

// TRLC-LINKS: REQ-TC-884
/// The call of `func` on instance B (arguments in R4, R8, R12, then the stack).
fn call_code(func: &str, k: &Kernel) -> String {
    let mut a: Vec<String> = std::iter::once("_inst2".to_string())
        .chain(buffers(k)[..k.streams].iter().map(|b| format!("{b}B")))
        .collect();
    a.push(COUNT.to_string());
    let mut s = String::new();
    for (j, x) in a.iter().enumerate() {
        s += &match [4, 8, 12].get(j) {
            Some(r) => format!("    R{r} = {x};\n"),
            None => format!("    R0 = {x};\n    DM({}, I7) = R0;\n", j - 2),
        };
    }
    s + &format!("    CJUMP {func} (DB);\n    DM(I7, M7) = R2;\n    DM(I7, M7) = PC;\n")
}

// TRLC-LINKS: REQ-TC-884
/// A call nested in the guard's routine (every iteration's) on instance B leaves the outer
/// call's words those of a call whose routine returns at once, and gives B the words of as
/// many calls alone.
#[test]
fn nested_call_from_the_guard_routine() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let text = common::RESID1;
        let (name, k) = kernel(text, cpu);
        let func = format!("_{name}");
        let g = guard(text);
        let nest = nesting_routine(&func, &k);
        let exe = link_routine(&k, (&func, &g, &nest), cpu);
        let mut s = program(&exe, &k);
        for w in ["_t_flag", "_t_n"] {
            s.write_dm32(sym(&exe, w), &[0]).expect("flag");
        }
        call(&mut s, &exe, &args(&exe, &k, A));
        let nested = s.read_dm32(sym(&exe, "_t_n")).expect("count");
        assert!(nested > 0, "{name} {cpu:?}: the guard never fired");
        let outer = words(&s, (&exe, &k), A);
        let inner = words(&s, (&exe, &k), B);
        let plain = link(&k, (&func, &g), cpu);
        let mut r = program(&plain, &k);
        call(&mut r, &plain, &args(&plain, &k, A));
        assert_eq!(outer, words(&r, (&plain, &k), A), "{name} {cpu:?}: outer");
        let mut r = program(&plain, &k);
        for _ in 0..nested {
            call(&mut r, &plain, &args(&plain, &k, B));
        }
        assert_eq!(inner, words(&r, (&plain, &k), B), "{name} {cpu:?}: nested");
    }
}

/// Callee-saved registers (docs/abi.md) the test sets before the call: data, index (I0 aside:
/// the stub's argument pointer), modify.
const KEPT_R: [usize; 10] = [3, 5, 6, 7, 9, 10, 11, 13, 14, 15];
const KEPT_I: [usize; 10] = [1, 2, 3, 5, 8, 9, 10, 11, 14, 15];
const KEPT_M: [usize; 8] = [0, 1, 2, 3, 8, 9, 10, 11];

// TRLC-LINKS: REQ-TC-885
/// A guard routine for kernel `k` that writes every register the routine may
/// (`remit::keeps`): every other data register inverted (both PEs in SIMD), every other
/// index register (the frame and stack pointers aside) set to a junk address.
fn clobbering(cx: &Ctx, k: &Kernel) -> String {
    let [kr, ki] = sharc_ksyn::remit::keeps(k);
    let kr = kr | cx.pinned;
    let mut s: String = (0..16)
        .filter(|r| kr >> r & 1 == 0)
        .map(|r| format!("    R{r} = NOT R{r};\n"))
        .collect();
    s.extend(
        (0..16)
            .filter(|i| ki >> i & 1 == 0)
            .map(|i| format!("    I{i} = 0x{:X};\n", 0x5A50 + i)),
    );
    assert!(!s.is_empty(), "{}: nothing to clobber", cx.d.name);
    s + "    RTS;\n"
}

/// What a run leaves: the instance and buffer words, the registers checked, and the
/// guard routine's entries.
struct Left {
    words: Vec<u32>,
    regs: Vec<(String, u64)>,
    fired: u32,
}

// TRLC-LINKS: REQ-TC-885
/// One call of kernel `k` in `exe` (instance A, every buffer `input`) from the stub with
/// the callee-saved registers set to distinct values.
fn run_kept(exe: &sharc_obj::Object, k: &Kernel, (guard, input): (&str, &[f32])) -> Left {
    let mut s = program(exe, k);
    let bits: Vec<u32> = input.iter().map(|x| x.to_bits()).collect();
    for b in buffers(k) {
        s.write_dm32(sym(exe, &b), &bits).expect("input");
    }
    for r in KEPT_R {
        s.core.pe[0].r[r] = u64::from(0xA500_0000 + r as u32) << 8;
    }
    for i in KEPT_I {
        s.core.dag.i[i] = 0xB_0000 + i as u32;
    }
    for m in KEPT_M {
        s.core.dag.m[m] = 0xC0 + m as u32;
    }
    let args = args(exe, k, A);
    s.write_dm32(sym(exe, "__t_args"), &args).expect("args");
    s.core.pc = sym(exe, "_start");
    let at = sym(exe, guard);
    let mut fired = 0;
    let mut n = 0u32;
    while !s.core.idle {
        fired += u32::from(s.core.pc == at);
        s.step(&mut sharc::NullBus).expect("runs");
        n += 1;
        assert!(n < 2_000_000, "the call does not return");
    }
    let mut regs: Vec<(String, u64)> = KEPT_R
        .iter()
        .map(|&r| (format!("R{r}"), s.core.pe[0].r[r]))
        .collect();
    let d = &s.core.dag;
    regs.extend((0..16).map(|i| (format!("I{i}"), u64::from(d.i[i]))));
    regs.extend((0..16).map(|m| (format!("M{m}"), u64::from(d.m[m]))));
    regs.extend((0..16).map(|l| (format!("L{l}"), u64::from(d.l[l]))));
    regs.push(("MODE1".into(), u64::from(s.core.mode1)));
    Left {
        words: words(&s, (exe, k), A),
        regs,
        fired,
    }
}

// TRLC-LINKS: REQ-TC-885
/// The registers a call must leave as the stub set them (docs/abi.md): the callee-saved
/// data, index and modify registers, I0 past the arguments, the frame and stack pointers,
/// the constant M registers, L registers 0.
fn want_regs(exe: &sharc_obj::Object, k: &Kernel) -> Vec<(String, u64)> {
    let mut w: Vec<(String, u64)> = KEPT_R
        .iter()
        .map(|&r| (format!("R{r}"), u64::from(0xA500_0000 + r as u32) << 8))
        .collect();
    let sp = sym(exe, "__stack_end") - 17;
    let i0 = sym(exe, "__t_args") + (k.streams as u32 + 2).max(3);
    let fixed_i = [(0, i0), (6, sp), (7, sp)];
    let fixed_i = fixed_i
        .into_iter()
        .chain(KEPT_I.map(|i| (i, 0xB_0000 + i as u32)));
    w.extend(fixed_i.map(|(i, v)| (format!("I{i}"), u64::from(v))));
    let consts = [
        (5, 0),
        (6, 1),
        (7, u32::MAX),
        (13, 0),
        (14, 1),
        (15, u32::MAX),
    ];
    let m = consts
        .into_iter()
        .chain(KEPT_M.map(|m| (m, 0xC0 + m as u32)));
    w.extend(m.map(|(m, v)| (format!("M{m}"), u64::from(v))));
    w.extend((0..16).map(|l| (format!("L{l}"), 0)));
    w
}

// TRLC-LINKS: REQ-TC-885
/// The registers of `got` that differ from `want` (those `want` names).
fn changed(got: &[(String, u64)], want: &[(String, u64)]) -> Vec<String> {
    want.iter()
        .filter(|(n, v)| got.iter().any(|(g, x)| g == n && x != v))
        .map(|(n, _)| n.clone())
        .collect()
}

/// Stream words: pairs of -1.0 every third pair, else 1.0 (a guard fires on some words, in
/// SIMD on both lanes).
fn mixed() -> Vec<f32> {
    (0..BUF)
        .map(|n| if n / 2 % 3 == 0 { -1.0 } else { 1.0 })
        .collect()
}

// TRLC-LINKS: REQ-TC-885
/// A fired guard routine writing every register it may (`remit::keeps`) leaves the
/// caller's callee-saved registers, its frame and stack pointers, the constant M and zero L
/// registers and MODE1 as an empty routine does, and the kernel's words too: the kernel's
/// frame saves what the routine may write. Residual and exit kernels, both CPUs.
#[test]
fn clobbering_routine_keeps_the_callers_registers() {
    let texts = [common::RESID, common::RESID1, common::EXIT, common::EXIT1];
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        for text in texts {
            let d = ksd::parse(text).expect("parses");
            let cx = Ctx::new(&d, Model::new(cpu));
            let f = search::search(&cx, budget()).expect("schedules");
            let k = emit(&cx, &f.sched).expect("emits");
            let (func, g) = (format!("_{}", d.name), guard(text));
            let body = clobbering(&cx, &k);
            let input = mixed();
            let bad = run_kept(&link_routine(&k, (&func, &g, &body), cpu), &k, (&g, &input));
            let plain = link(&k, (&func, &g), cpu);
            let good = run_kept(&plain, &k, (&g, &input));
            let tag = format!("{} {cpu:?}", d.name);
            assert!(bad.fired > 0, "{tag}: the guard never fired");
            let lost = changed(&bad.regs, &want_regs(&plain, &k));
            assert!(lost.is_empty(), "{tag}: {lost:?} changed");
            let mode = |l: &Left| l.regs.iter().find(|r| r.0 == "MODE1").map(|r| r.1);
            assert_eq!(mode(&bad), mode(&good), "{tag}: MODE1");
            assert_eq!(bad.words, good.words, "{tag}: words");
        }
    }
}

// TRLC-LINKS: REQ-TC-885, REQ-TC-886, REQ-TC-887
/// RARE: its routine reads a word of the circular stream IO at an offset from the pointer
/// (wrapped, REQ-TC-887; unwrapped, a later call read below the buffer and halted).
fn rare_text() -> String {
    common::RARE.to_string()
}

// TRLC-LINKS: REQ-TC-885, REQ-TC-886
/// [`rare_text`]'s kernel for `cpu` (its instance's DM part with the routine's words) and
/// its compiled guard routine: (function, kernel, routine text).
fn rare(cpu: Cpu) -> (String, Kernel, String) {
    let d = ksd::parse(&rare_text()).expect("parses");
    let cx = Ctx::new(&d, Model::new(cpu));
    let f = search::search(&cx, budget()).expect("schedules");
    let mut k = emit(&cx, &f.sched).expect("emits");
    let r = sharc_ksyn::remit::compile(&cx, &k)
        .expect("compiles")
        .expect("a routine");
    assert!(
        !r.asm.contains(".data") && !r.asm.contains(".space"),
        "{cpu:?}: the routine has static data"
    );
    k.inst.dm = r.inst_dm;
    (format!("_{}", d.name), k, r.asm)
}

// TRLC-LINKS: REQ-TC-886
/// RARE's routine words: table `half`, states `cnt` and `last`.
const RARE_WORDS: u32 = 3;

// TRLC-LINKS: REQ-TC-886
/// A loaded RARE program: both instances prepared, every routine word of each 3 (an
/// integer: its count starts at 3), the buffers [`mixed`].
fn rare_program(exe: &sharc_obj::Object, k: &Kernel) -> Sharc {
    let mut s = program(exe, k);
    for i in [A, B] {
        let at = sym(exe, i.0) + k.inst.dm - RARE_WORDS;
        s.write_dm32(at, &[3; RARE_WORDS as usize])
            .expect("routine words");
        let bits: Vec<u32> = mixed().iter().map(|x| x.to_bits()).collect();
        for b in buffers(k) {
            s.write_dm32(sym(exe, &format!("{b}{}", i.2)), &bits)
                .expect("input");
        }
    }
    s
}

// TRLC-LINKS: REQ-TC-885
/// A KSYN-compiled guard routine (ring words, a run-time division, table and state words,
/// the instance) fired in a call leaves the caller's callee-saved registers, frame and stack
/// pointers, constant M and zero L registers as the stub set them. Both CPUs.
#[test]
fn compiled_routine_keeps_the_callers_registers() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (func, k, asm) = rare(cpu);
        let exe = link_text(&k, (&func, &asm), cpu);
        let g = guard(&rare_text());
        let left = run_kept(&exe, &k, (&g, &mixed()));
        assert!(left.fired > 0, "{cpu:?}: the guard never fired");
        let lost = changed(&left.regs, &want_regs(&exe, &k));
        assert!(lost.is_empty(), "{cpu:?}: {lost:?} changed\n{asm}");
    }
}

// TRLC-LINKS: REQ-TC-886
/// The compiled routine's words are per instance: calls of two instances in turn (A, B,
/// A, B), the routine firing, give each its words (the routine's included) of two calls
/// alone. Both CPUs.
#[test]
fn compiled_routine_instances_interleaved() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (func, k, asm) = rare(cpu);
        let exe = link_text(&k, (&func, &asm), cpu);
        let alone = |i: Inst| {
            let mut s = rare_program(&exe, &k);
            call(&mut s, &exe, &args(&exe, &k, i));
            call(&mut s, &exe, &args(&exe, &k, i));
            words(&s, (&exe, &k), i)
        };
        let mut s = rare_program(&exe, &k);
        for i in [A, B, A, B] {
            call(&mut s, &exe, &args(&exe, &k, i));
        }
        assert_eq!(words(&s, (&exe, &k), A), alone(A), "{cpu:?}: A");
        assert_eq!(words(&s, (&exe, &k), B), alone(B), "{cpu:?}: B");
        let dm = k.inst.dm as usize;
        let own = &alone(A)[dm - RARE_WORDS as usize..dm];
        assert_ne!(
            own, [3; RARE_WORDS as usize],
            "{cpu:?}: the routine's words stay"
        );
    }
}

// TRLC-LINKS: REQ-TC-886
/// A call nested in the compiled routine after its saves (as an interrupt would make it:
/// `CALL _t_nest`, the nesting routine of [`nested_call_from_the_guard_routine`], calls the
/// kernel on instance B, whose routine runs too) leaves the outer call's words, the
/// routine's included, those of a call without the nesting, and gives B the words of as
/// many calls alone: the routine's saves are per call. Both CPUs.
#[test]
fn nested_call_in_the_compiled_routine() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (func, k, asm) = rare(cpu);
        let entry = asm
            .lines()
            .position(|l| l.starts_with(".L"))
            .expect("a block label");
        let mut lines: Vec<String> = asm.lines().map(String::from).collect();
        lines.insert(entry, "    CALL _t_nest;".into());
        let nest = nesting_routine(&func, &k);
        let text = format!("{}\n.global _t_nest;\n_t_nest:\n{nest}\n", lines.join("\n"));
        let exe = link_text(&k, (&func, &text), cpu);
        let mut s = rare_program(&exe, &k);
        for w in ["_t_flag", "_t_n"] {
            s.write_dm32(sym(&exe, w), &[0]).expect("flag");
        }
        call(&mut s, &exe, &args(&exe, &k, A));
        let nested = s.read_dm32(sym(&exe, "_t_n")).expect("count");
        assert!(nested > 0, "{cpu:?}: the routine never fired");
        let plain = link_text(&k, (&func, &asm), cpu);
        let mut r = rare_program(&plain, &k);
        call(&mut r, &plain, &args(&plain, &k, A));
        let outer = words(&s, (&exe, &k), A);
        assert_eq!(outer, words(&r, (&plain, &k), A), "{cpu:?}: outer");
        let mut r = rare_program(&plain, &k);
        for _ in 0..nested {
            call(&mut r, &plain, &args(&plain, &k, B));
        }
        let inner = words(&s, (&exe, &k), B);
        assert_eq!(inner, words(&r, (&plain, &k), B), "{cpu:?}: nested");
    }
}
