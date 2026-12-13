// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
use super::*;
use sharc_isa::decode;

// TRLC-LINKS: REQ-TC-040, REQ-TC-020
fn obj(src: &str) -> Object {
    let (o, d) = sharc_as::assemble_str("t.s", src, &sharc_as::Options::default());
    o.unwrap_or_else(|| panic!("{:?}", d.errors))
}

const SRC: &str = ".global main, ext_fn\n.section .text\nmain: r0 = r1 + r2;\nloop: call ext_fn;\njump (pc, loop);\n\
                   r4 = buf;\n.section .data\nbuf: .word 1, main\n.section .bss\nz: .space 4\n.weak w\n.section .rodata\nk: .word 7\n";

// TRLC-LINKS: REQ-TC-040
#[test]
fn objdump_views() {
    let o = obj(SRC);
    let h = headers(&o);
    assert!(
        h.contains(".text") && h.contains("pm48") && h.contains("CODE"),
        "{h}"
    );
    let t = symbols(&o);
    assert!(t.contains(" g ") || t.contains("g "), "{t}");
    let r = relocs(&o);
    assert!(r.contains("R_SHARC_ADDR24") && r.contains("ext_fn"), "{r}");
    assert!(r.contains("R_SHARC_DATA32"), "{r}");
    let d = disassemble(&o);
    assert!(d.contains("<main>:") && d.contains("R0 = R1 + R2;"), "{d}");
    assert!(d.contains("JUMP (PC, -1);"), "{d}");
    let s = contents(&o);
    assert!(s.contains("Contents of section .data"), "{s}");
}

// TRLC-LINKS: REQ-TC-040
#[test]
fn nm_letters() {
    let o = obj(SRC);
    let n = nm(&o, false);
    for want in ["T main", "U ext_fn", "d buf", "b z", "r k", "t loop"] {
        assert!(n.contains(want), "missing '{want}' in\n{n}");
    }
}

// TRLC-LINKS: REQ-TC-002, REQ-TC-040
/// The disassembly of a linked program re-assembles to the same words.
#[test]
fn disassembly_reassembles() {
    let src = ".global _start\n.section .text\n_start: r0 = dm(i0, m1), r1 = pm(i8, m9);\n\
               if eq jump (pc, 3) (db);\nlcntr = 10, do e until lce;\nf0 = f1 * f4, f8 = f9 + f12, f10 = f9 - f12;\n\
               e: r2 = lshift r3 by -5;\nbit set mode1 0x1000;\npush loop, push sts;\nif ne rts (db), else r0 = r0 + 1;\nnop;\n";
    let o = obj(src);
    let mem = sharc_ld::memory::MemoryMap::parse(sharc_ld::memory::ADSP21469).unwrap();
    let exe = sharc_ld::link(
        &[sharc_ld::Input {
            name: "t.o".into(),
            obj: o,
        }],
        &mem,
        &Default::default(),
    )
    .unwrap()
    .exe;
    let text = &exe.sections[0];
    let mut asm = String::from(".section .text\n");
    for &w in &text.data {
        asm.push_str(&format!("{};\n", decode(w, Space::Isa).unwrap()));
    }
    let back = obj(&asm);
    assert_eq!(back.sections[0].data, text.data);
    assert!(disassemble(&exe).contains("<_start>:"));
}

// TRLC-LINKS: REQ-TC-040
#[test]
fn line_info_in_objdump_and_addr2line() {
    let src = ".global _start\n.file 1 \"m.c\"\n.section .text\n.loc 1 7\n_start: r0 = 1;\n.loc 1 8\nr1 = 2;\n.size _start, . - _start\n";
    let o = obj(src);
    let mem = sharc_ld::memory::MemoryMap::parse(sharc_ld::memory::ADSP21469).unwrap();
    let exe = sharc_ld::link(
        &[sharc_ld::Input {
            name: "t.o".into(),
            obj: o,
        }],
        &mem,
        &Default::default(),
    )
    .unwrap()
    .exe;
    let d = disassemble_opts(&exe, true);
    assert!(d.contains("m.c:7\n") && d.contains("m.c:8\n"), "{d}");
    let di = debug::DebugInfo::from_object(&exe).unwrap();
    assert_eq!(addr2line(&di, 0x8C101, true), "_start+0x1\nm.c:8");
    assert_eq!(addr2line(&di, 0x8C200, false), "??:0");
}

// TRLC-LINKS: REQ-TC-040
#[test]
fn visa_link_and_disassemble() {
    let a = obj(".global _start\n.section .text\n_start: call vf;\nhalt: jump halt;\n");
    let b = obj(".global vf\n.section .vtext, \"ax\", visa\nvf: r2 = r2 + r3;\nif eq jump (pc, out);\ncall vf;\nout: rts;\n");
    let mem = sharc_ld::memory::MemoryMap::parse(sharc_ld::memory::ADSP21469).unwrap();
    let exe = sharc_ld::link(
        &[
            sharc_ld::Input {
                name: "a.o".into(),
                obj: a,
            },
            sharc_ld::Input {
                name: "b.o".into(),
                obj: b,
            },
        ],
        &mem,
        &Default::default(),
    )
    .unwrap()
    .exe;
    let v = &exe.sections[exe.section_index(".vtext").unwrap()];
    // after 2 ISA instructions at 0x8C100: 48-bit address 0x8C102 = short word 0x124306 (2 + 3 * 0xC102 units into block 0)
    assert_eq!(v.addr, 0x124306);
    let d = disassemble(&exe);
    assert!(d.contains("CALL 0x124306;  // <vf>"), "{d}");
    assert!(d.contains("<vf>:") && d.contains("R2 = R2 + R3;"), "{d}");
    // the VISA call to vf (absolute short-word address) is relocated in its 48-bit frame
    assert!(
        d.contains("CALL 0x124306;  // <vf>") && d.matches("CALL 0x124306").count() == 2,
        "{d}"
    );
}

// TRLC-LINKS: REQ-TC-040
#[test]
fn size_report_per_block() {
    let o = obj(".global _start\n.section .text\n_start: nop; nop;\n.section .data\n.space 100\n.section .bss\n.space 1000\n");
    let mem = sharc_ld::memory::MemoryMap::parse(sharc_ld::memory::ADSP21469).unwrap();
    let exe = sharc_ld::link(
        &[sharc_ld::Input {
            name: "t.o".into(),
            obj: o,
        }],
        &mem,
        &Default::default(),
    )
    .unwrap()
    .exe;
    let r = size::size_report(&exe, &mem);
    // block 1: 1100 words = 2200 units = 4.3 KiB of 192 KiB (48K normal words, DS table 3)
    let b1 = r.lines().find(|l| l.starts_with("BLOCK1")).unwrap();
    assert!(b1.contains("4.3") && b1.contains("192.0"), "{r}");
    assert!(r.contains(".bss") && r.contains("(zero-filled)"), "{r}");
    let b0 = r.lines().find(|l| l.starts_with("BLOCK0")).unwrap();
    assert!(b0.contains("0.0"), "{r}"); // two instructions = 12 bytes
}

// TRLC-LINKS: REQ-TC-020
/// Tool data in a non-allocated word section (`.wcet.loops`, agreed with sharc-wcet): kept in
/// the executable with relocations resolved, not loaded.
#[test]
fn non_alloc_tool_section_is_kept_and_relocated() {
    let o = obj(".global _start, f\n.section .text\n_start: nop;\nf: nop;\nlh: nop;\n.section .wcet.loops, \"\", nw32\n.word f + 1, 16, 2\n.word lh, 8\n");
    let w = &o.sections[o.section_index(".wcet.loops").unwrap()];
    assert!(!w.flags.alloc && w.relocs.len() == 2);
    let mem = sharc_ld::memory::MemoryMap::parse(sharc_ld::memory::ADSP21469).unwrap();
    let exe = sharc_ld::link(
        &[sharc_ld::Input {
            name: "t.o".into(),
            obj: o,
        }],
        &mem,
        &Default::default(),
    )
    .unwrap()
    .exe;
    let back = Object::parse(&exe.to_bytes()).unwrap();
    let w = &back.sections[back.section_index(".wcet.loops").unwrap()];
    assert!(!w.flags.alloc);
    assert_eq!(w.data, vec![0x8C102, 16, 2, 0x8C102, 8]);
    // not loaded: the boot stream has no block for it
    let built = sharc_ldr::build::build(&back, &[], &Default::default()).unwrap();
    let s = sharc_ldr::stream::walk(&built.words, 0).unwrap();
    assert!(s
        .blocks
        .iter()
        .all(|b| b.addr != 0 || b.tag == sharc_ldr::stream::Tag::FinalInit));
    assert_eq!(s.blocks.len(), 2); // .text + FINAL_INIT
}

/// The ABI findings of an assembled source.
fn abi(src: &str) -> Vec<String> {
    loopcheck::check_object(&obj(src))
        .into_iter()
        .filter(|(_, _, f)| f.msg.contains("ABI"))
        .map(|(_, _, f)| f.msg)
        .collect()
}

const ABI_HEAD: &str = ".section .text\nf:\n";

// TRLC-LINKS: REQ-TC-020
/// ABI facts of hand-written code (abicheck): constant M registers, the frame registers and
/// the linkage words; `.abi_exempt` ranges waive one rule next to the code.
#[test]
fn abi_check_of_hand_written_code() {
    for bad in [
        "m6 = 2;",
        "i6 = 0x1000;",
        "b7 = r0;",
        "i7 = dm(i0, m6);",
        "dm(-1, i6) = r0;",
        "dm(0, i6) = r3;",
        "i4 = modify(i6, -1);",
        "i0 = i6;",
        "r0 = dm(i6, m6);",
    ] {
        let found = abi(&format!("{ABI_HEAD}{bad}\n"));
        assert!(!found.is_empty(), "{bad} not reported");
    }
    for good in [
        "modify(i7, -3);",
        "dm(i7, m7) = r2;",
        "dm(-2, i6) = r3;",
        "i4 = modify(i6, -5);",
        "i6 = i7;",
        "r2 = i6;",
        "rframe;",
    ] {
        let found = abi(&format!("{ABI_HEAD}{good}\n"));
        assert!(found.is_empty(), "{good}: {found:?}");
    }
}

/// A waiver covers its range and only its rule, also after linking (absolute ranges in the
/// executable).
#[test]
fn abi_exempt_ranges() {
    let head = ABI_HEAD;
    let waived = abi(&format!(
        "{head}.abi_exempt frame, \"start-up stack\"\ni7 = 0x1000;\ni6 = i7;\n.abi_exempt_end\nm6 = 1;\n"
    ));
    assert_eq!(waived.len(), 1, "{waived:?}");
    assert!(waived[0].contains("M6"), "{waived:?}");
    let o = obj(&format!(
        ".global _start\n{head}_start: .abi_exempt frame, \"start-up stack\"\ni7 = 0x1000;\n.abi_exempt_end\nnop;\n"
    ));
    let mem = sharc_ld::memory::MemoryMap::parse(sharc_ld::memory::ADSP21469).unwrap();
    let exe = sharc_ld::link(
        &[sharc_ld::Input {
            name: "t.o".into(),
            obj: o,
        }],
        &mem,
        &Default::default(),
    )
    .unwrap()
    .exe;
    let back = Object::parse(&exe.to_bytes()).unwrap();
    assert!(loopcheck::check_object(&back)
        .iter()
        .all(|(_, _, f)| !f.msg.contains("ABI")));
}

/// sharc-as rule R1 over code that did not come from sharc-as (a patched word): a same-DAG
/// store is an error, a same-DAG load a warning (PGR 9-13, 9-56, 6-15).
#[test]
fn same_dag_transfers_in_images() {
    let mut o = obj(".section .text\nf:\ndm(-2, i6) = i12;\ni12 = dm(-2, i6);\nnop;\n");
    let si = o.section_index(".text").unwrap();
    // type 15a: UREG is bits 38-32; I12 (0x1C) becomes I0 (0x10)
    for w in &mut o.sections[si].data[..2] {
        assert_eq!((*w >> 32) & 0x7F, 0x1C);
        *w = (*w & !(0x7F << 32)) | (0x10 << 32);
    }
    let f: Vec<_> = loopcheck::check_object(&o)
        .into_iter()
        .map(|(_, _, f)| f)
        .filter(|f| f.msg.contains("R1;"))
        .collect();
    assert_eq!(f.len(), 2, "{f:?}");
    assert!(f[0].error && f[0].msg.contains("stores I0"), "{f:?}");
    assert!(!f[1].error && f[1].msg.contains("loads I0"), "{f:?}");
}

// TRLC-LINKS: REQ-TC-091
/// A SHARC+ object (`-mcpu=adsp-2156x`, ELF e_flags) disassembles with the SHARC+ syntax.
#[test]
fn sharc_plus_disassembly() {
    let opts = sharc_as::Options {
        cpu: Cpu::Adsp2156x,
        ..Default::default()
    };
    let src = ".section .text\nSYNC;\nR2 = DM(0x12456) (BW);\nF5:4 = F1:0 + F3:2;\nMODE1STK = 0;\n";
    let (o, d) = sharc_as::assemble_str("t.s", src, &opts);
    let o = o.unwrap_or_else(|| panic!("{:?}", d.errors));
    let t = disassemble(&o);
    for want in [
        "SYNC;",
        "R2 = DM(0x12456) (BW);",
        "F5:4 = F1:0 + F3:2;",
        "MODE1STK = 0x0;",
    ] {
        assert!(t.contains(want), "{want} not in\n{t}");
    }
    // the same word in a 2146x object is the 2146x EMUIDLE
    let t = disassemble(&obj(".section .text\n.pmword 0x004000000000;\n"));
    assert!(t.contains("EMUIDLE;"), "{t}");
}
