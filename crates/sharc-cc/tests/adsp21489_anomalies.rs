// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! NR004008L (January 2018), pp. 3-5: 15000003, 15000004 and 15000010.
//! https://www.analog.com/media/en/dsp-documentation/integrated-circuit-anomalies/adsp-21483_21486_21487_21488_21489_sharc-anomaly.pdf

use sharc_cc::mir::{Addr, Comp, Imm, MFunc, Reg, Sys, MI};
use sharc_cc::{silicon, target};
use sharc_isa::target::Cpu;

// TRLC-LINKS: REQ-TC-091
/// What both 214xx parts get: NR003870L lists the same three for the ADSP-21467/21469.
fn after(insts: Vec<MI>) -> Vec<MI> {
    let on = |cpu| {
        target::with(cpu, || {
            let mut mf = MFunc {
                insts: insts.clone(),
                ..MFunc::default()
            };
            silicon::run(&mut mf);
            mf.insts
        })
    };
    let out = on(Cpu::Adsp21489);
    assert_eq!(on(Cpu::Adsp2146x), out);
    out
}

// TRLC-LINKS: REQ-TC-091
fn load(i: u8) -> MI {
    MI::Ld(Reg::R(0), false, Addr::PostImm(Reg::I(i), 1))
}

// TRLC-LINKS: REQ-TC-091
fn register(n: i32) -> Addr {
    Addr::Abs(String::new(), n)
}

// TRLC-LINKS: REQ-TC-091
fn iop() -> MI {
    MI::St(Reg::R(0), false, register(0x2450))
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn iop_separator_works_without_internal_only_simd_places() {
    assert_eq!(after(vec![load(4), iop()]), vec![load(4), MI::Nop, iop()]);
    assert_eq!(after(vec![load(6), iop()]), vec![load(6), iop()]);
    assert_eq!(after(vec![load(7), iop()]), vec![load(7), iop()]);
    let internal = MI::Ld(Reg::R(0), false, register(0x80000));
    assert_eq!(after(vec![internal.clone(), iop()]), vec![internal, iop()]);
    let external = MI::Ld(Reg::R(0), true, register(0x200000));
    assert_eq!(
        after(vec![external.clone(), iop()]),
        vec![external, MI::Nop, iop()]
    );
    let volatile = MI::Multi(vec![load(3), MI::Vol(1)]);
    assert_eq!(
        after(vec![load(4), volatile.clone()]),
        vec![load(4), MI::Nop, volatile]
    );
    // An unknown pointer can be external *and* an IOP address when volatile.
    // An explicit IOP access after it still needs the separator.
    assert_eq!(after(vec![load(3), iop()]).len(), 3);
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn explicit_modes_and_simd_toggles_keep_two_external_access_slots_clear() {
    for sys in [
        Sys::Mode1,
        Sys::Mode2,
        Sys::Mmask,
        Sys::Astatx,
        Sys::Astaty,
        Sys::Stkyx,
        Sys::Stkyy,
    ] {
        let set = MI::Li(Reg::Sys(sys), Imm::Num(1));
        assert_eq!(
            after(vec![set.clone(), load(4)]),
            vec![set.clone(), MI::Nop, MI::Nop, load(4)]
        );
        assert_eq!(after(vec![set.clone(), load(7)]), vec![set, load(7)]);
    }
    for toggle in [MI::SimdOn(vec![], 0), MI::SimdOff(0)] {
        assert_eq!(
            after(vec![toggle.clone(), load(4)]),
            vec![toggle, MI::Nop, load(4)]
        );
    }
    let filled = MI::SimdOff(sharc_cc::modefill::FILLED);
    let modify = MI::Modify(Reg::I(3), Reg::I(3), 1);
    assert_eq!(
        after(vec![filled.clone(), modify.clone(), load(4)]),
        vec![filled, modify, MI::Nop, load(4)]
    );
    assert_eq!(
        after(vec![MI::PopSts, load(4)]),
        vec![MI::PopSts, MI::Nop, MI::Nop, load(4)]
    );
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn enhanced_modify_is_padded_but_in_place_modify_is_not() {
    for enhanced in [
        MI::Modify(Reg::I(4), Reg::I(6), -2),
        MI::ModifyM(Reg::I(4), Reg::I(6), Reg::M(4)),
    ] {
        assert_eq!(
            after(vec![enhanced.clone(), load(4)]),
            vec![enhanced, MI::Nop, load(4)]
        );
    }
    // (the next instruction is the separator when it is a plain one without the result)
    let other = MI::Modify(Reg::I(4), Reg::I(3), 1);
    for (next, nop) in [
        (load(5), false),
        (MI::Mov(None, Reg::R(1), Reg::I(4)), true),
        (MI::Mov(None, Reg::I(4), Reg::R(1)), true),
        (MI::JumpInd(Reg::M(13), Reg::I(13), true), true),
    ] {
        let out = after(vec![other.clone(), next.clone()]);
        assert_eq!(out.len(), 2 + usize::from(nop), "{next:?}");
        assert_eq!(out.last(), Some(&next));
    }
    let same = MI::Modify(Reg::I(4), Reg::I(4), 2);
    assert_eq!(after(vec![same.clone(), load(4)]), vec![same, load(4)]);
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn loop_back_edges_and_branch_entry_labels_execute_the_separators() {
    let modify = MI::Modify(Reg::I(4), Reg::I(3), 1);
    assert_eq!(
        after(vec![
            MI::Do(Reg::R(1), 9),
            load(4),
            MI::Jump(None, 9, false),
            MI::Nop,
            MI::Nop,
            MI::Nop,
            MI::Label(8),
            MI::Label(9),
            modify.clone(),
        ]),
        vec![
            MI::Do(Reg::R(1), 10),
            load(4),
            MI::Jump(None, 9, false),
            MI::Nop,
            MI::Nop,
            MI::Nop,
            MI::Label(8),
            MI::Label(9),
            modify,
            MI::Label(10),
            MI::Nop,
        ]
    );
    assert_eq!(
        after(vec![load(4), MI::Label(8), iop()]),
        vec![load(4), MI::Label(8), MI::Nop, iop()]
    );
    // A mode change at the loop's end cannot affect the next iteration's first access.
    let mode = MI::Bit("SET", Sys::Mode1, 1);
    // A penultimate write reaches only the first slot, even across labels.
    let mut loop_body = vec![
        MI::Do(Reg::R(1), 9),
        load(4),
        mode.clone(),
        MI::Label(9),
        MI::Nop,
    ];
    let padded = after(loop_body.clone());
    loop_body.insert(1, MI::Nop);
    assert_eq!(padded, loop_body);
    assert_eq!(
        after(vec![
            MI::Do(Reg::R(1), 9),
            load(4),
            MI::Label(9),
            mode.clone()
        ]),
        vec![
            MI::Do(Reg::R(1), 9),
            MI::Nop,
            MI::Nop,
            load(4),
            MI::Label(9),
            mode
        ]
    );
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn delay_slots_stay_atomic_and_the_2137x_multiplier_rule_is_not_inherited() {
    target::with(Cpu::Adsp21489, || {
        assert!(!silicon::slot_ok(&iop()));
        assert!(!silicon::slot_ok(&MI::Modify(Reg::I(4), Reg::I(3), 1)));
        assert!(silicon::slot_ok(&load(4)));
    });
    let jump = MI::JumpInd(Reg::M(13), Reg::I(13), true);
    assert_eq!(
        after(vec![jump.clone(), load(4), load(3)]),
        vec![jump, load(4), load(3)]
    );
    let bundle = MI::Multi(vec![MI::Comp(None, Comp::MrClear(Reg::Mr(false))), load(4)]);
    assert_eq!(after(vec![bundle.clone()]), vec![bundle]);
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn a_processor_without_the_anomalies_is_unchanged() {
    target::with(Cpu::Adsp2156x, || {
        let original = vec![MI::Bit("SET", Sys::Mode1, 1), load(4), iop()];
        let mut mf = MFunc {
            insts: original.clone(),
            ..MFunc::default()
        };
        silicon::run(&mut mf);
        assert_eq!(mf.insts, original);
    });
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn c_compilation_and_assembly_use_the_final_workarounds() {
    use sharc_cc::driver::{assemble, parse_args, to_asm};
    for level in ["-O0", "-O2", "-Os"] {
        let opts = parse_args(&["-mcpu=adsp-21489".into(), level.into()]).unwrap();
        let src = "#include <sharc.h>\n\
            void f(volatile int *p) { *p = 1; *(volatile int *)0x2450 = 2; }\n\
            int *g(int x) { static int a[64]; return &a[x]; }\n\
            void count(volatile int *p) { __builtin_sysreg_write(SYSREG_LCNTR, *p); }\n\
            void scale(float *restrict d, const float *restrict s) {\n\
                for (int i = 0; i < 64; i++) d[i] = s[i] * 2.0f; }\n\
            void __attribute__((interrupt)) isr(void) { *(volatile int *)0x2450 = 1; }\n";
        let asm = to_asm(src, "anomaly.c", &opts).unwrap();
        assemble(&asm, "anomaly.s", &opts).unwrap_or_else(|e| panic!("{e}\n{asm}"));
        let code: Vec<_> = asm
            .lines()
            .map(|l| l.split("//").next().unwrap().trim())
            .filter(|l| !l.is_empty() && !l.starts_with('.'))
            .collect();
        // At -O0 the constant address is materialised in a DAG register. The MIR
        // tests above cover that volatile-pointer form; optimised code folds it.
        if level != "-O0" {
            let at = code
                .iter()
                .position(|l| l.contains("DM(0x2450)"))
                .unwrap_or_else(|| panic!("missing folded IOP access:\n{asm}"));
            assert!(!code[at - 1].contains("DM("), "{asm}");
        }
        assert!(asm.contains("RTI;"), "{asm}");
        assert!(!asm.contains("RTI (DB)"), "{asm}");
        // NR004008L p. 4, 15000005: no direct memory-to-loop-register load.
        assert!(!code.iter().any(|l| l.contains("LCNTR = DM(")), "{asm}");
    }
}
