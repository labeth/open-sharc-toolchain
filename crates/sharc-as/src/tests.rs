// ENGMODEL-OWNER-UNIT: FU-TC-AS
use super::*;
use crate::lex::{tokenize, Tok};
use sharc_isa::{decode, Space};
use sharc_obj::reloc::*;
use sharc_obj::*;
use std::collections::HashMap;

// TRLC-LINKS: REQ-TC-010
fn asm(src: &str) -> Object {
    asm_opts(src, &Options::default())
}
// TRLC-LINKS: REQ-TC-010
fn asm_opts(src: &str, opts: &Options) -> Object {
    let (o, d) = assemble_str("t.s", src, opts);
    assert!(d.errors.is_empty(), "{:?}", d.errors);
    o.unwrap()
}
// TRLC-LINKS: REQ-TC-010
fn asm_err(src: &str) -> Vec<String> {
    let (o, d) = assemble_str("t.s", src, &Options::default());
    assert!(o.is_none(), "expected failure");
    assert!(!d.errors.is_empty());
    d.errors
}
// TRLC-LINKS: REQ-TC-010
fn sec<'a>(o: &'a Object, n: &str) -> &'a Section {
    &o.sections[o
        .section_index(n)
        .unwrap_or_else(|| panic!("no section {n}"))]
}
// TRLC-LINKS: REQ-TC-010
fn sym<'a>(o: &'a Object, n: &str) -> &'a Symbol {
    o.symbols
        .iter()
        .find(|s| s.name == n)
        .unwrap_or_else(|| panic!("no symbol {n}"))
}
// TRLC-LINKS: REQ-TC-010
fn norm(s: &str) -> Vec<String> {
    tokenize(s)
        .unwrap()
        .into_iter()
        .map(|t| match t {
            // F0-F15 name R0-R15 (PGR 2-5); the disassembler prints R in data moves.
            Tok::Id(s) => {
                let u = s.to_ascii_uppercase();
                match u.strip_prefix('F') {
                    Some(d) if !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()) => {
                        format!("R{d}")
                    }
                    _ => u,
                }
            }
            Tok::Num(n) => format!("#{}", n as i32),
            o => o.to_string(),
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-010
#[test]
fn pgr_examples_assemble_verbatim() {
    let text = include_str!("../tests/data/pgr_examples.s");
    let mut checking = true;
    let mut n = 0;
    for line in text.lines() {
        if line.starts_with("// B") {
            checking = false;
            continue;
        }
        if line.starts_with("//") || line.trim().is_empty() {
            continue;
        }
        let no_loops = Options {
            no_loop_check: true,
            ..Default::default()
        };
        let o = asm_opts(&format!(".section .text\n{line}\n"), &no_loops);
        let t = sec(&o, ".text");
        assert_eq!(t.size, 1, "{line}");
        if checking {
            let src = line
                .split("/*")
                .next()
                .unwrap()
                .trim()
                .trim_end_matches(';');
            let dis = decode(t.data[0], Space::Isa).unwrap().to_string();
            assert_eq!(
                norm(src),
                norm(&dis),
                "'{line}' -> {:012X} '{dis}'",
                t.data[0]
            );
        }
        n += 1;
    }
    assert!(n > 60);
}

// TRLC-LINKS: REQ-TC-012
/// The sections named like `.text`, `.data`, `.bss`, `.pmdata`, `.rodata`.
fn check_sections_by_name(o: &Object) {
    let t = sec(o, ".text");
    assert_eq!(
        (t.width, t.flags.exec, t.flags.pm),
        (Width::W48, true, true)
    );
    let d = sec(o, ".data");
    assert_eq!(
        (d.width, d.flags.write, d.data.clone()),
        (Width::W32, true, vec![1])
    );
    let b = sec(o, ".bss");
    assert!(b.flags.nobits && b.size == 4 && b.data.is_empty());
    assert!(sec(o, ".pmdata").flags.pm);
    assert!(!sec(o, ".rodata").flags.write);
}

// TRLC-LINKS: REQ-TC-012
/// The sections with a qualifier (`/pm`, `/dm`) or flags and a view.
fn check_sections_by_qualifier_and_view(o: &Object) {
    assert_eq!(sec(o, "seg_pmco").width, Width::W48);
    assert_eq!(sec(o, "seg_dmda").data, vec![4]);
    assert_eq!(sec(o, ".sw").data, vec![1, 2, 3]);
    assert_eq!(sec(o, ".sw").width, Width::W16);
    assert_eq!(sec(o, ".lw").data, vec![0x1122334455667788]);
    assert_eq!(sec(o, ".ep").width, Width::W40);
}

// TRLC-LINKS: REQ-TC-012
#[test]
fn sections_by_name_qualifier_flags_view() {
    let o = asm(
        ".section .text\nnop;\n.section .data\n.word 1\n.section .bss\n.space 4\n.section .pmdata\n.word 2\n\
         .section .rodata\n.word 3\n.section/pm seg_pmco;\nnop;\n.section/dm seg_dmda;\n.word 4;\n\
         .section .sw, \"aw\", sw16\n.short 1, 2, 3\n.section .lw, \"a\", lw64\n.dword 0x1122334455667788\n\
         .section .ep, \"aw\", ep40\n.pmword 0x123456789A\n",
    );
    check_sections_by_name(&o);
    check_sections_by_qualifier_and_view(&o);
    // object round-trips through ELF
    let back = Object::parse(&o.to_bytes()).unwrap();
    assert_eq!(back.sections, o.sections);
}

/// A quoted section name may hold any character (GCC's `section(".data.my-buf")`); a name
/// that is not a code name holds code with flags "ax" and view pm48 (`section("mycode")`).
// TRLC-LINKS: REQ-TC-012
#[test]
fn quoted_section_names_and_code_in_any_name() {
    let o = asm(
        ".section \".data.my-buf\";\n.word 1;\n.section \".text.hot-path\";\nnop;\n\
         .section mycode, \"ax\", pm48;\nnop;\n.section .text.t, \"aw\", nw32;\n.word 2;\n",
    );
    let kind = |n: &str| (sec(&o, n).width, sec(&o, n).flags.exec);
    let kinds = [".data.my-buf", ".text.hot-path", "mycode", ".text.t"].map(kind);
    let (data, code) = ((Width::W32, false), (Width::W48, true));
    assert_eq!(kinds, [data, code, code, data]);
    assert!(asm_err(".section \"\";\n")[0].contains("needs a name"));
}

/// The kind a section name alone gives (what sharc-cc compares a named section's contents
/// with).
// TRLC-LINKS: REQ-TC-012
#[test]
fn section_flags_by_name() {
    let f = asm::section_flags_by_name;
    let got = [".exttext.x", "seg_pmco", ".bss.x"].map(|n| (f(n).exec, f(n).nobits));
    assert_eq!(got, [(true, false), (false, false), (false, true)]);
}

// TRLC-LINKS: REQ-TC-010
#[test]
fn data_directives() {
    let o = asm(
        ".section .data\na: .word 1, -1, 0x7FFFFFFF, 'A', 2*3+1\n.float 1.0, -2.5\n.string \"hi\"\n.ascii \"x\"\n\
         .space 2\n.fill 3, 7\n.align 4\nb: .word b - a\n.section .text\n.word32 0x12345678\n",
    );
    let d = sec(&o, ".data");
    assert_eq!(
        d.data,
        vec![
            1,
            0xFFFF_FFFF,
            0x7FFF_FFFF,
            65,
            7,
            0x3F80_0000,
            0xC020_0000,
            104,
            105,
            0,
            120,
            0,
            0,
            7,
            7,
            7,
            16
        ]
    );
    assert_eq!(sym(&o, "b").value, 16);
    assert_eq!(d.align, 4);
    assert_eq!(sec(&o, ".text").data, vec![0x1234_5678_0000]);
}

// TRLC-LINKS: REQ-TC-011
#[test]
fn data_directive_errors() {
    assert!(asm_err(".section .data\n.word 0x100000000\n")[0].contains("does not fit"));
    assert!(asm_err(".section .data\n.short 1\n")[0].contains(".short in a nw32"));
    assert!(asm_err(".section .data\nnop;\n")[0].contains("non-code section"));
    assert!(asm_err(".section .bss\n.word 1\n")[0].contains("NOBITS"));
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-012
#[test]
fn symbols_and_expressions() {
    let o = asm(
        ".equ K, 4\n.set L, K * 2\n.global f, K\n.weak w\n.type f, @function\n.section .text\n\
         f: R0 = L; R1 = K + 1;\n.Lx: jump (pc, .Lx);\nw: nop;\n.size f, . - f\n.section .data\n\
         .word ext + 2\n",
    );
    let t = sec(&o, ".text");
    assert_eq!(t.size, 4);
    let f = sym(&o, "f");
    assert_eq!((f.bind, f.kind, f.size), (Bind::Global, SymKind::Func, 4));
    assert_eq!(sym(&o, "w").bind, Bind::Weak);
    let k = sym(&o, "K");
    assert_eq!((k.section, k.value), (SymSection::Abs, 4));
    assert!(!o.symbols.iter().any(|s| s.name == ".Lx"));
    let dis = |w: u64| decode(w, Space::Isa).unwrap().to_string();
    assert_eq!(dis(t.data[0]), "R0 = 0x8");
    assert_eq!(dis(t.data[1]), "R1 = 0x5");
    assert_eq!(dis(t.data[2]), "JUMP (PC, 0)");
    let d = sec(&o, ".data");
    assert_eq!(d.relocs.len(), 1);
    let r = &d.relocs[0];
    assert_eq!((r.rtype, r.addend), (R_SHARC_DATA32, 2));
    assert_eq!(o.symbols[r.sym].name, "ext");
    assert_eq!(o.symbols[r.sym].section, SymSection::Undef);
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// A shift amount or bit number has no relocation: a name without a value is an error at its
/// line, not 0.
#[test]
fn undefined_shift_amount_is_an_error() {
    let f = ".section .text\nr0 = lshift r0 by SHIFT;\nr1 = bset r1 by BIT;\n\
             r2 = lshift r2 by r16;\nr3 = fext r3 by POS:8;\nf: r4 = ashift r4 by f;\n";
    let e = asm_err(f);
    let want = [
        "t.s:2: error: undefined symbol SHIFT",
        "t.s:3: error: undefined symbol BIT",
        "t.s:4: error: undefined symbol r16",
        "t.s:5: error: undefined symbol POS",
        "t.s:6: error: 'f' must be a constant",
    ];
    assert_eq!(e.len(), want.len(), "{e:?}");
    for (e, w) in e.iter().zip(want) {
        assert!(e.starts_with(w), "{e} / {w}");
    }
    // the same in short instructions, where the sizes are found first
    let e = asm_err(&f.replace(".section .text", ".section .vtext, \"ax\", visa"));
    assert_eq!(e.len(), want.len(), "{e:?}");
    let e = asm_err(".section .text\nf: nop;\n.size f, f_end - f\n");
    assert_eq!(e, ["t.s:3: error: .size f: undefined symbol f_end"]);
    // defined after its use, and a difference of labels, are constants
    let o = asm(
        ".section .text\nr0 = lshift r0 by N;\nr0 = lshift r0 by b - a;\n\
         .equ N, 3\na: nop;\nnop;\nb: nop;\n",
    );
    let same =
        asm(".section .text\nr0 = lshift r0 by 3;\nr0 = lshift r0 by 2;\nnop;\nnop;\nnop;\n");
    assert_eq!(sec(&o, ".text").data, sec(&same, ".text").data);
}

// TRLC-LINKS: REQ-TC-010
/// A use of a `.set` name has the value of the last `.set` before it.
#[test]
fn set_changes_only_what_follows() {
    let src = "nop;\n.set N, 1\nr0 = N;\n.set N, N + 4\nr1 = N;\nr2 = lshift r2 by N;\n";
    let want = "nop;\nr0 = 1;\nr1 = 5;\nr2 = lshift r2 by 5;\n";
    for s in [".section .text\n", ".section .vtext, \"ax\", visa\n"] {
        let (a, b) = (asm(&format!("{s}{src}")), asm(&format!("{s}{want}")));
        assert_eq!(a.sections[0].data, b.sections[0].data);
    }
    let o = asm(
        ".section .data\n.set i, 0\n.rept 4\n.word i\n.set i, i + 1\n.endr\n.word i\n\
         .fill 2, i\n.set i, 9\n",
    );
    assert_eq!(sec(&o, ".data").data, [0, 1, 2, 3, 4, 4, 4]);
    // an alias of a label or of an external symbol, a step of an alias, a definition by a name
    // that changes later, and a use before the only definition
    let o = asm(
        ".section .data\nt: .word 1\n.set p, t\n.word p\n.set p, p + 2\n.equ q, p + 1\n\
         .word p, q\n.set p, ext\n.word p, q, late\n.equ late, 7\n",
    );
    let d = sec(&o, ".data");
    let name = |k: usize| o.symbols[d.relocs[k].sym].name.as_str();
    let at: Vec<(&str, i64)> = (0..d.relocs.len())
        .map(|k| (name(k), d.relocs[k].addend))
        .collect();
    assert_eq!(
        at,
        [
            (".data", 0),
            (".data", 2),
            (".data", 3),
            ("ext", 0),
            (".data", 3)
        ]
    );
    assert_eq!(d.data[6], 7);
    // the symbol of the object has the last value
    let o = asm(".global G\n.set G, 1\n.set G, 2\n.section .data\n.word 0\n");
    assert_eq!(sym(&o, "G").value, 2);
    // a name defined by itself has no value
    assert!(
        asm_err(".section .text\n.set a, b\n.set b, a\nr0 = lshift r0 by a;\n")[0]
            .contains("undefined symbol a")
    );
}

// TRLC-LINKS: REQ-TC-010
/// `.` in a definition is the place of the definition, not of the use.
#[test]
fn here_in_a_definition_is_the_place_of_the_definition() {
    let code = |def: &str, lab: &str, to: &str| {
        format!(
            "f: r0 = 4;\n{def}{lab}r0 = r0 - 1;\nif ne jump {to};\nif ne jump (pc, {to});\nrts;\n"
        )
    };
    for s in [".section .text\n", ".section .vtext, \"ax\", visa\n"] {
        let want = asm(&format!("{s}{}", code("", ".Lagain: ", ".Lagain")));
        for def in [
            ".equ again, .\n",
            ".set again, $\n",
            ".equ again, . + 1 - 1\n",
        ] {
            let got = asm(&format!("{s}{}", code(def, "", "again")));
            assert_eq!(got.sections[0].data, want.sections[0].data, "{def}");
            assert_eq!(got.sections[0].relocs.len(), want.sections[0].relocs.len());
            let addend = |o: &Object| o.sections[0].relocs[0].addend;
            assert_eq!(addend(&got), addend(&want), "{def}");
        }
    }
    // a table after its name, used in another section; and a size with a later label
    let o = asm(
        ".section .data\n.equ tab, . + 2\n.word 1, 2, 3\n.size v, v_end - .\n\
         .global v\nv: .word 4\nv_end:\n.section .rodata\n.word 0, 0, 0, 0, tab\n",
    );
    let r = &sec(&o, ".rodata").relocs[0];
    assert_eq!((o.symbols[r.sym].name.as_str(), r.addend), (".data", 2));
    assert_eq!(sym(&o, "v").size, 1);
    assert_eq!(
        asm_err(".equ x, .\n.section .data\n.word x\n"),
        ["t.s:1: error: '.' outside a section"]
    );
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// A distance in VISA code counts the parcels as assembled, not three for each instruction.
#[test]
fn visa_distance_follows_the_instruction_sizes() {
    let code = "start: r2 = r2 + r3;\nrts;\n";
    let s = format!(".section .vtext, \"ax\", visa\n{code}");
    let o = asm(&format!(
        "{s}.equ len, . - start\n.equ twice, 2 * len\nend: r0 = lshift r0 by len;\n\
         .global glen\n.equ glen, end - start\n.section .data\n.word len, twice, end - start\n"
    ));
    let n = sym(&o, "end").value;
    assert!(n < 6, "{n}");
    assert_eq!(sec(&o, ".data").data, [n as u64, 2 * n as u64, n as u64]);
    assert_eq!(sym(&o, "glen").value, n);
    let shift = asm(&format!("{s}r0 = lshift r0 by {n};\n"));
    assert_eq!(sec(&o, ".vtext").data, sec(&shift, ".vtext").data);
    // pass 1 needs a count at once: an error where the sizes change it, and none where they
    // do not (words of data between the labels; 48-bit forms only; other sections)
    for d in [
        ".space 16 - (. - start)",
        ".rept . - start\nnop;\n.endr",
        ".equ k, . - start\n.space k",
    ] {
        let e = asm_err(&format!("{s}{d}\n"));
        assert_eq!(e.len(), 1, "{e:?}");
        assert!(
            e[0].contains("depends on the size of VISA instructions"),
            "{e:?}"
        );
    }
    let o = asm(&format!("{s}tab: .word 1, 2\n.space 8 - (. - tab)\n"));
    assert_eq!(sec(&o, ".vtext").size, n + 8);
    let long = Options {
        visa_long: true,
        ..Default::default()
    };
    let o = asm_opts(&format!("{s}.space 16 - (. - start)\n"), &long);
    assert_eq!(sec(&o, ".vtext").size, 16);
    let o = asm(&format!(".section .text\n{code}.space 16 - (. - start)\n"));
    assert_eq!(sec(&o, ".text").size, 16);
}

// TRLC-LINKS: REQ-TC-010
/// `.align` in running VISA code: the padding is whole instructions, and the one after it stays.
#[test]
fn visa_align_pads_with_short_nops() {
    use sharc_isa::target::Cpu;
    for (cpu, a, pad) in [
        (Cpu::Adsp2146x, 2, 1),
        (Cpu::Adsp2146x, 4, 3),
        (Cpu::Adsp2156x, 2, 1),
        (Cpu::Adsp2156x, 4, 3),
    ] {
        let opts = Options {
            cpu,
            ..Default::default()
        };
        let src = format!(
            ".section .vtext, \"ax\", visa\nr2 = r2 + r3;\n.align {a}\nr1 = 0x12345678;\nrts;\n"
        );
        let o = asm_opts(&src, &opts);
        let t = sec(&o, ".vtext");
        assert_eq!(t.data[1..=pad], vec![1; pad], "NOP is 0x0001 (PGR 10-26)");
        let load = asm_opts(".section .vtext, \"ax\", visa\nr1 = 0x12345678;\n", &opts);
        assert_eq!(t.data[1 + pad..4 + pad], load.sections[0].data);
        if cpu == Cpu::Adsp2146x {
            let v = visa_insns(t);
            assert!(
                v.iter()
                    .any(|(at, s, _)| *at == 1 + pad as u32 && s.contains("0x12345678")),
                "{v:?}"
            );
        }
    }
    // the last instructions of a loop must be 48-bit forms (PGR 4-54): the padding is seen
    let e = asm_err(
        ".section .vtext, \"ax\", visa\nr2 = r2 + r3;\nlcntr = 5, do e until lce;\nnop;\n\
         nop;\nnop;\nnop;\nr2 = r2 + r3;\n.align 4\nnop;\ne: nop;\nnop;\nrts;\n",
    );
    assert!(e.iter().any(|m| m.contains("t.s:9:")), "{e:?}");
}

// TRLC-LINKS: REQ-TC-010
/// A macro parameter whose name begins with the name of another one.
#[test]
fn macro_parameters_with_a_common_start() {
    let data = |def: &str| {
        sec(&asm(&format!(".section .data\n{def}")), ".data")
            .data
            .clone()
    };
    for params in ["x, x1", "x1, x"] {
        let args = if params == "x, x1" { "1, 7" } else { "7, 1" };
        let m = format!(".macro two {params}\n.word \\x1, \\x, \\x + 1\n.endm\ntwo {args}\n");
        assert_eq!(data(&m), [7, 1, 2], "{params}");
    }
    // a name followed by other text, and a parameter without an argument
    assert_eq!(
        data(".macro lab n, v\n.equ l_\\n, 2\n.word l_\\n, \\v 5\n.endm\nlab a\n"),
        [2, 5]
    );
    // an argument that is written like a parameter is not replaced by the next one
    let e = asm_err(".macro m a, b\n.string \"\\a\"\n.word \\c\n.endm\n.section .data\nm 1, 2\n");
    assert_eq!(e.len(), 1, "{e:?}");
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-012
#[test]
fn relocations_per_operand_kind() {
    let o = asm_opts(
        ".section .text\nstart: jump ext;\njump (pc, ext);\ncall buf;\nR0 = buf + 3;\nI0 = ext;\n\
         DM(buf) = R1;\nR2 = DM(ext, I1);\nlcntr = 4, do lend until lce;\nlend: jump start;\n\
         jump (pc, start);\ndo other until lce;\nif eq jump (pc, other2), r0 = r0 + 1;\n\
         .section .text.b\nother: other2: nop;\n.section .data\nbuf: .word start, other\n",
        // (the loop here ends in a jump: relocation kinds only, not a valid loop)
        &Options {
            no_loop_check: true,
            ..Default::default()
        },
    );
    let t = sec(&o, ".text");
    let rel: HashMap<u32, (&'static str, String, i64)> = t
        .relocs
        .iter()
        .map(|r| {
            (
                r.offset,
                (r.rtype.name, o.symbols[r.sym].name.clone(), r.addend),
            )
        })
        .collect();
    let want = |off: u32, (n, s, a): (&'static str, &str, i64)| {
        assert_eq!(
            rel.get(&off),
            Some(&(n, s.to_string(), a)),
            "offset {off}: {rel:?}"
        );
    };
    want(0, ("R_SHARC_ADDR24", "ext", 0));
    want(1, ("R_SHARC_PCREL24", "ext", 0));
    want(2, ("R_SHARC_ADDR24", ".data", 0));
    want(3, ("R_SHARC_ADDR32", ".data", 3));
    want(4, ("R_SHARC_ADDR32", "ext", 0));
    want(5, ("R_SHARC_ADDR32", ".data", 0));
    want(6, ("R_SHARC_ADDR32", "ext", 0));
    want(8, ("R_SHARC_ADDR24", ".text", 0));
    want(10, ("R_SHARC_PCREL24", ".text.b", 0));
    want(11, ("R_SHARC_PCREL6", ".text.b", 0));
    // Same-section PC-relative operands are resolved, not relocated.
    assert!(!rel.contains_key(&7) && !rel.contains_key(&9));
    assert_eq!(
        decode(t.data[7], Space::Isa).unwrap().to_string(),
        "LCNTR = 4, DO (PC, 1) UNTIL LCE"
    );
    assert_eq!(
        decode(t.data[9], Space::Isa).unwrap().to_string(),
        "JUMP (PC, -9)"
    );
    // Relocated fields are zero in the object.
    assert_eq!(t.data[0] & 0xFF_FFFF, 0);
    let d = sec(&o, ".data");
    assert_eq!(d.relocs.len(), 2);
}

// TRLC-LINKS: REQ-TC-011
#[test]
fn diagnostics_have_locations_and_suppress_output() {
    let e = asm_err(".section .text\nnop;\nr0 = r1 +;\nfoo bar;\n");
    assert_eq!(e.len(), 2, "{e:?}");
    assert!(e[0].starts_with("t.s:3: error:"), "{}", e[0]);
    assert!(e[1].starts_with("t.s:4: error:"), "{}", e[1]);
}

// TRLC-LINKS: REQ-TC-011
#[test]
fn diagnostic_messages() {
    assert!(asm_err(".section .text\nx: nop;\nx: nop;\n")[0].contains("defined twice"));
    assert!(asm_err(".section .text\nr0 = r1 + r2\n")[0].contains("missing ';'"));
    assert!(asm_err("nop;\n")[0].contains("outside a section"));
    assert!(asm_err(".bogus\n")[0].contains("unknown directive"));
}

// TRLC-LINKS: REQ-TC-011
#[test]
fn no_encoding_diagnostic() {
    assert!(
        asm_err(".section .text\nif eq jump (pc, 100), r0 = r0 + 1;\n")
            .iter()
            .any(|m| m.contains("no encoding"))
    );
}

// TRLC-LINKS: REQ-TC-010
#[test]
fn multi_line_instructions_and_labels() {
    let o =
        asm(".section .text\nloop:\n  r0 = r1 + r2,\n  dm(i0, m0) = r3;  a: b: nop; r4 = r5;\n");
    let t = sec(&o, ".text");
    assert_eq!(t.size, 3);
    assert_eq!(sym(&o, "loop").value, 0);
    assert_eq!((sym(&o, "a").value, sym(&o, "b").value), (1, 1));
    assert_eq!(
        decode(t.data[0], Space::Isa).unwrap().to_string(),
        "R0 = R1 + R2, DM(I0, M0) = R3"
    );
}

// TRLC-LINKS: REQ-TC-010
#[test]
fn macros_and_rept() {
    let o = asm(
        ".macro addk dst, k\n  \\dst = \\dst + \\k;\n.endm\n.section .text\naddk r1, r2\n.rept 3\nnop;\n.endr\naddk r3, r4\n",
    );
    let t = sec(&o, ".text");
    assert_eq!(t.size, 5);
    assert_eq!(
        decode(t.data[0], Space::Isa).unwrap().to_string(),
        "R1 = R1 + R2"
    );
    assert_eq!(
        decode(t.data[4], Space::Isa).unwrap().to_string(),
        "R3 = R3 + R4"
    );
}

// TRLC-LINKS: REQ-TC-920
/// Lines that define `count` macros or `.equ`s, each using the next one twice.
fn doubling(count: usize, line: impl Fn(usize) -> String) -> String {
    (0..count).map(line).collect()
}

// TRLC-LINKS: REQ-TC-920
#[test]
fn macro_expansion_is_bounded() {
    // A macro calling itself twice: one diagnostic instead of 2^32 expansions (a fuzz timeout).
    let e = asm_err(".section .text\n.macro m;\nm; m;\n.endm\nm;\n");
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].contains("too deep"), "{e:?}");
    let large = |src: &str| {
        let e = asm_err(src);
        assert_eq!(e.len(), 1, "{e:?}");
        assert!(e[0].contains("expansion too large"), "{e:?}");
    };
    // 25 macros, each calling the next twice (2^25 statements).
    large(&format!(
        ".section .text\n{}.macro m25\nnop;\n.endm\nm0;\n",
        doubling(25, |i| format!(
            ".macro m{i}\nm{}; m{};\n.endm\n",
            i + 1,
            i + 1
        ))
    ));
    // Nested .rept (10^10 repetitions of nothing).
    large(".section .text\n.rept 100000\n.rept 100000\n.endr\n.endr\n");
    // An argument that doubles with every level (a 2^30-character statement).
    large(&format!(
        ".section .text\n{}.macro a30 x;\nr0 = \\x;\n.endm\na0 1;\n",
        doubling(30, |i| format!(
            ".macro a{i} x;\na{} \\x+\\x;\n.endm\n",
            i + 1
        ))
    ));
}

// TRLC-LINKS: REQ-TC-920
#[test]
fn equ_evaluation_is_bounded() {
    // Each value is found once per expression however often it is used: 2^40 uses here.
    let chain = doubling(40, |i| format!(".equ e{i}, e{} | e{};\n", i + 1, i + 1));
    let o = asm(&format!(".section .text\n{chain}.equ e40, 1;\nr0 = e0;\n"));
    assert_eq!(
        decode(sec(&o, ".text").data[0], Space::Isa)
            .unwrap()
            .to_string(),
        "R0 = 0x1"
    );
    // Recursive definitions are never memoised: bounded, reported once.
    let e = asm_err(&format!(
        ".section .text\n{chain}.equ e40, e0;\n{}",
        "r0 = e0;\n".repeat(100)
    ));
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].contains("recursive definitions"), "{e:?}");
}

// TRLC-LINKS: REQ-TC-920
#[test]
fn preprocessor_expansion_is_bounded() {
    // #define d0 d1 d1 ... d40: 2^40 words, one diagnostic.
    let defs = doubling(40, |i| format!("#define d{i} d{} d{}\n", i + 1, i + 1));
    let e = asm_err(&format!(
        "{defs}.section .text\n{}",
        "r0 = d0;\n".repeat(100)
    ));
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].contains("macro expansion too large"), "{e:?}");
    // Function-like: f(x) uses x twice.
    let defs = doubling(40, |i| format!("#define f{i}(x) f{}(x x)\n", i + 1));
    let e = asm_err(&format!(
        "{defs}#define f40(x) x\n.section .text\nr0 = f0(1);\n"
    ));
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].contains("macro expansion too large"), "{e:?}");
}

struct Mem(HashMap<PathBuf, String>);
impl pp::Fs for Mem {
    // TRLC-LINKS: REQ-TC-010
    fn read(&self, p: &Path) -> Option<String> {
        self.0.get(p).cloned()
    }
}

// TRLC-LINKS: REQ-TC-010
#[test]
fn preprocessor_and_includes() {
    let mut m = HashMap::new();
    m.insert(
        "inc/regs.h".into(),
        "#define SYSCTL 0x30024\n#define BIT(n) (1 << (n))\n".to_string(),
    );
    m.insert("src/k.inc".into(), ".equ KK, 3\n".to_string());
    let fs = Mem(m);
    let opts = Options {
        include_dirs: vec!["inc".into()],
        defines: vec![("FAST".into(), "1".into())],
        ..Default::default()
    };
    let (o, d) = assemble_with_fs(
        (
            Path::new("src/a.s"),
            "#include \"regs.h\"\n.include \"k.inc\"\n.section .text\n#if FAST && defined(__SHARC__)\nr0 = dm(SYSCTL);\n#else\nidle;\n#endif\nr1 = BIT(KK);\n",
        ),
        &opts,
        &fs,
    );
    assert!(d.errors.is_empty(), "{:?}", d.errors);
    let o = o.unwrap();
    let t = sec(&o, ".text");
    assert_eq!(
        decode(t.data[0], Space::Isa).unwrap().to_string(),
        "R0 = DM(0x30024)"
    );
    assert_eq!(
        decode(t.data[1], Space::Isa).unwrap().to_string(),
        "R1 = 0x8"
    );
}

// TRLC-LINKS: REQ-TC-010
#[test]
fn nop_is_zero_word() {
    // `.space` in code pads with zero words; check that zero decodes as NOP.
    assert_eq!(decode(0, Space::Isa).unwrap().to_string(), "NOP");
}

// TRLC-LINKS: REQ-TC-012
#[test]
fn line_info_from_loc_and_g() {
    use sharc_obj::debug::{read_line_program, DEBUG_LINE};
    let src = ".file 1 \"main.c\"\n.file 2 \"inc/util.h\"\n.section .text\n.loc 1 10\nr0 = r1 + r2;\nr3 = r4 + r5;\n\
               .loc 2 3 7\nnop;\n.loc 1 11\nrts;\n";
    let o = asm(src);
    let d = sec(&o, DEBUG_LINE);
    assert_eq!(d.width, Width::W8);
    assert_eq!(d.relocs.len(), 1);
    assert_eq!(d.relocs[0].rtype, R_SHARC_BYTE32);
    assert_eq!(o.symbols[d.relocs[0].sym].name, ".text");
    let bytes: Vec<u8> = d.data.iter().map(|&b| b as u8).collect();
    let rows = read_line_program(&bytes).unwrap();
    let v: Vec<(u32, &str, u32, u32)> = rows
        .iter()
        .map(|r| (r.addr, r.file.as_str(), r.line, r.col))
        .collect();
    assert_eq!(
        v,
        vec![
            (0, "main.c", 10, 0),
            (2, "inc/util.h", 3, 7),
            (3, "main.c", 11, 0)
        ]
    );
    assert_eq!(rows[0].seq_end, 4);
    // -g: the assembly source lines themselves
    let (o, e) = assemble_str(
        "hand.s",
        ".section .text\nnop;\n\nr0 = r1;\n",
        &Options {
            debug: true,
            ..Default::default()
        },
    );
    assert!(e.errors.is_empty());
    let o = o.unwrap();
    let bytes: Vec<u8> = sec(&o, DEBUG_LINE).data.iter().map(|&b| b as u8).collect();
    let rows = read_line_program(&bytes).unwrap();
    assert_eq!(
        rows.iter().map(|r| (r.addr, r.line)).collect::<Vec<_>>(),
        vec![(0, 2), (1, 4)]
    );
    assert_eq!(rows[0].file, "hand.s");
    // no debug info without .loc or -g
    assert!(asm(".section .text\nnop;\n")
        .section_index(DEBUG_LINE)
        .is_none());
    assert!(asm_err(".section .text\n.loc 3 1\nnop;\n")[0].contains("not declared"));
}

// TRLC-LINKS: REQ-TC-010
/// Parcels of a VISA section from `off`: decode instruction by instruction.
fn visa_insns(s: &Section) -> Vec<(u32, String, u8)> {
    let mut v = Vec::new();
    let mut k = 0usize;
    while k < s.data.len() {
        let mut frame = 0u64;
        for j in 0..3 {
            frame |= s.data.get(k + j).copied().unwrap_or(0) << (32 - 16 * j);
        }
        let i = decode(frame, Space::Visa).unwrap();
        v.push((k as u32, i.to_string(), i.size()));
        k += i.size() as usize;
    }
    v
}

// TRLC-LINKS: REQ-TC-010
#[test]
fn visa_sections_relax_and_relocate() {
    let src = ".section .vtext, \"ax\", visa\nstart: r2 = r2 + r3;\nr0 = 5;\nr1 = 0x12345;\n\
               if eq jump (pc, fwd);\nnop;\nfwd: call ext;\nlcntr = 3, do lend until lce;\nr4 = r4 + r5;\nlend: nop;\n.size start, . - start\n";
    let o = asm(src);
    let t = sec(&o, ".vtext");
    assert_eq!((t.width, t.flags.exec), (Width::W16, true));
    let v = visa_insns(t);
    let sizes: Vec<u8> = v.iter().map(|x| x.2).collect();
    // the loop body (last four instructions of a loop) stays 48-bit (PGR 4-54)
    assert_eq!(sizes, vec![1, 2, 3, 2, 1, 3, 3, 3, 3], "{v:?}");
    // the short PC-relative jump spans the 16-bit NOP: offset in short words
    assert_eq!(v[3].1, "IF EQ JUMP (PC, 3)");
    assert_eq!(v[6].1, "LCNTR = 3, DO (PC, 6) UNTIL LCE");
    assert_eq!((sym(&o, "fwd").value, sym(&o, "start").size), (9, 21));
    let r = &t.relocs[0];
    assert_eq!(
        (r.offset, r.rtype, o.symbols[r.sym].name.as_str()),
        (9, R_SHARC_V_ADDR24, "ext")
    );
    // --visa-long: every instruction 48-bit
    let (o2, d) = assemble_str(
        "t.s",
        src,
        &Options {
            visa_long: true,
            ..Default::default()
        },
    );
    assert!(d.errors.is_empty(), "{:?}", d.errors);
    assert!(visa_insns(sec(&o2.unwrap(), ".vtext"))
        .iter()
        .all(|x| x.2 == 3));
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
#[test]
fn loop_restrictions_are_errors() {
    // the sharc-cc CRC-table bug: a branch from the body to the label after the loop end
    let e = asm_err(
        ".section .text\nlcntr = 8, do last until lce;\nr0 = r0 + 1;\nif eq jump after;\nr1 = r1 + 1;\nr2 = r2 + 1;\nlast: r3 = r3 + 1;\nafter: nop;\n",
    );
    assert!(
        e.iter()
            .any(|m| m.starts_with("t.s:4: error: JUMP to 0x6 leaves the loop body")),
        "{e:?}"
    );
    // a loop abort is fine, and --no-loop-check turns the check off
    asm(".section .text\nlcntr = 8, do last until lce;\nr0 = r0 + 1;\nif eq jump after (la);\nr1 = r1 + 1;\nr2 = r2 + 1;\nlast: r3 = r3 + 1;\nafter: nop;\n");
    let (o, _) = assemble_str(
        "t.s",
        ".section .text\nlcntr = 8, do last until lce;\nlast: jump last;\n",
        &Options {
            no_loop_check: true,
            ..Default::default()
        },
    );
    assert!(o.is_some());
    // jumps to other sections leave the body
    let e = asm_err(
        ".section .text\nlcntr = 8, do last until lce;\njump ext;\nnop;\nnop;\nnop;\nlast: nop;\n",
    );
    assert!(
        e.iter().any(|m| m.contains("JUMP out of the loop body")),
        "{e:?}"
    );
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// Rule R1 (restrict.rs): same-DAG transfers (PGR 9-13, 9-56, 6-15).
#[test]
fn same_dag_transfers() {
    // the PGR's own example, and the other store forms (type 3, 15, I/M/L/B, DM and PM)
    for s in [
        "DM(M2, I1) = I0;",
        "DM(-2, I6) = I0;",
        "DM(I7, M7) = I6;",
        "DM(I7, M7) = L3;",
        "DM(0, I4) = B5;",
        "DM(1, I2) = M3;",
        "PM(I12, M14) = I13;",
        "PM(3, I15) = L9;",
        // a load into the index register the access post-modifies
        "I0 = DM(I0, M1);",
        "I12 = PM(I12, M13);",
    ] {
        let e = asm_err(&format!(".section .text\n{s}\n"));
        assert!(e.iter().any(|x| x.contains("R1;")), "{s}: {e:?}");
    }
    // other same-DAG loads: a warning, an error with strict_dag
    for s in ["I6 = DM(0, I6);", "B3 = DM(2, I0);", "M12 = PM(M13, I15);"] {
        let src = format!(".section .text\n{s}\n");
        let (o, d) = assemble_str("t.s", &src, &Options::default());
        assert!(o.is_some(), "{s}: {:?}", d.errors);
        assert!(d.warnings.iter().any(|x| x.contains("R1;")), "{s}");
        let strict = Options {
            strict_dag: true,
            ..Default::default()
        };
        let (o, d) = assemble_str("t.s", &src, &strict);
        assert!(
            o.is_none() && d.errors.iter().any(|x| x.contains("R1;")),
            "{s}"
        );
    }
    // across DAGs (the PGR's allowed examples), absolute addresses and data registers
    asm(".section .text\nDM(M2, I1) = I12;\nL7 = PM(M12, I12);\nDM(0x9000) = I0;\nDM(-2, I6) = R2;\nPM(1, I12) = I0;\n");
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// Rules R2-R9 (restrict.rs, parse.rs): PGR combinations the assembler rejects.
#[test]
fn pgr_restrictions() {
    let bad = [
        ("R0 = 0x123456789A;", "R2;"),
        ("DM(I0, M0) = 0x100000000;", "R2;"),
        ("DM(0x100000000) = R0;", "R2;"),
        ("MODIFY(I0, 0x100000000);", "R2;"),
        ("BIT SET MODE1 0x100000000;", "R2;"),
        ("R0 = -2147483649;", "R2;"),
        ("CALL (PC, 3) (LA);", "R3;"),
        ("CALL (PC, 3) (CI);", "R3;"),
        ("JUMP (PC, 3) (LA, CI);", "R3;"),
        ("JUMP (PC, 5) (DB);\nJUMP (PC, 3);\nNOP;", "R4;"),
        ("CALL (PC, 5) (DB);\nPUSH PCSTK;\nNOP;", "R4;"),
        ("JUMP (PC, 5) (DB);\nNOP;\nPCSTK = R0;", "R4;"),
        ("RTS (DB);\nNOP;\nRTS;", "R4;"),
        ("PUSH LOOP, POP STS;", "R5;"),
        ("JUMP (PC, 3), ELSE R0 = R1 + R2;", "R6;"),
        ("RTS, ELSE R0 = R1 + R2;", "R6;"),
        ("DM(I0, M0) = MRF;", "R7;"),
        ("R0 = MRB;", "R7;"),
        ("PC = R0;", "R8;"),
        ("DADDR = 5;", "R8;"),
        ("R0 = BITEXT 33;", "R9;"),
    ];
    for (s, rule) in bad {
        let e = asm_err(&format!(".section .text\n{s}\n"));
        assert!(e.iter().any(|x| x.contains(rule)), "{s}: {e:?}");
    }
    // the edges and the exceptions still assemble
    asm(".section .text\nR0 = 0xFFFFFFFF;\nR1 = -2147483648;\nIF EQ JUMP (PC, 5) (DB);\nIF NE JUMP (PC, 4) (DB);\nNOP;\nNOP;\nJUMP (M14, I12) (DB);\nNOP;\nRFRAME;\nIF EQ JUMP (PC, 3), ELSE R0 = R1 + R2;\nPUSH LOOP, PUSH STS;\nR0 = BITEXT 32;\nCALL (PC, 3) (DB);\nNOP;\nNOP;\n");
    let (o, d) = assemble_str("t.s", ".section .text\nEMUCLK = 5;\n", &Options::default());
    assert!(o.is_some() && d.warnings.iter().any(|x| x.contains("R8;")));
}

// TRLC-LINKS: REQ-TC-011, REQ-TC-033
/// Rules R10-R12 (restrict.rs).
#[test]
fn pgr_restrictions_loops_cache_flags() {
    let no_loops = Options {
        no_loop_check: true,
        ..Default::default()
    };
    let diag = |src: &str| {
        let (o, d) = assemble_str("t.s", &format!(".section .text\n{src}\n"), &no_loops);
        (o.is_some(), d.errors, d.warnings)
    };
    // R10: two levels at once is an error; no loop, or a target inside, a warning
    let (ok, e, _) = diag("LCNTR = 4, DO o UNTIL LCE;\nLCNTR = 4, DO i UNTIL LCE;\nIF EQ JUMP x (LA);\nNOP;\ni: NOP;\nNOP;\no: NOP;\nx: NOP;");
    assert!(!ok && e.iter().any(|x| x.contains("R10;")), "{e:?}");
    let (ok, _, w) = diag("LCNTR = 4, DO o UNTIL LCE;\nLCNTR = 4, DO i UNTIL LCE;\nIF EQ JUMP y (LA);\nNOP;\ni: NOP;\ny: NOP;\no: NOP;");
    assert!(ok && !w.iter().any(|x| x.contains("R10;")), "{w:?}");
    let (ok, _, w) = diag("JUMP x (LA);\nx: NOP;");
    assert!(ok && w.iter().any(|x| x.contains("R10;")), "{w:?}");
    // R11
    let (ok, e, _) = diag("BIT SET MODE2 0x10;\nR0 = PM(I8, M8);");
    assert!(!ok && e.iter().any(|x| x.contains("R11;")), "{e:?}");
    let (ok, ..) = diag("BIT SET MODE2 0x10;\nNOP;\nR0 = PM(I8, M8);");
    assert!(ok);
    // R12
    let (ok, e, _) = diag("BIT SET FLAGS 0x30;");
    assert!(!ok && e.iter().any(|x| x.contains("R12;")), "{e:?}");
    let (ok, ..) = diag("BIT SET FLAGS 0x20;\nBIT SET FLAGS 0x10;");
    assert!(ok);
}

// TRLC-LINKS: REQ-TC-1465
/// `.double_size` / `.long_double_size` record the formats in `e_flags`; a bad size and a
/// contradicting second directive are errors, a repeated one is not.
#[test]
fn float_size_directives_set_e_flags() {
    let o = asm(".double_size 40;\n.long_double_size 64;\n.double_size 40;\n");
    assert_eq!(float_abi_of(o.flags), (40, 64));
    let plain = asm(".section .text;\nnop;\n");
    assert_eq!(o.flags & 0xFF, plain.flags & 0xFF);
    assert_eq!(float_abi_of(plain.flags), (0, 0));
    for (src, msg) in [
        (".double_size 48;", "32, 40 or 64 expected"),
        (
            ".double_size 32;\n.double_size 40;",
            "contradicts an earlier one",
        ),
    ] {
        let (o, d) = assemble_str("t.s", src, &Options::default());
        assert!(o.is_none());
        assert!(d.errors.iter().any(|e| e.contains(msg)), "{:?}", d.errors);
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-091
/// The ADSP-2137x runs the 48-bit instructions of the 214xx core without the parts that the PGR
/// marks "ADSP-214xx" (tables 1-1 and 1-2).
#[test]
fn adsp2137x_refuses_what_it_lacks() {
    let opts = Options {
        cpu: sharc_isa::target::Cpu::Adsp2137x,
        ..Default::default()
    };
    let o = asm_opts(
        ".section .text\n#ifdef __ADSP2137X__\nmodify(i4, 2);\nr1 = r2 + r3, r4 = dm(i4, m6);\n#endif\n",
        &opts,
    );
    assert_eq!(o.flags & 0xFF, EF_SHARC_2137X);
    assert_eq!(sec(&o, ".text").size, 2);
    for bad in [
        ".section .text\ni4 = modify(i5, 2);\n",
        ".section .text\ni4 = bitrev(i5, 2);\n",
        ".section .text\nr1 = bitext r2;\n",
        ".section .text\nif sf jump 0x90100;\n",
        ".section .vtext, \"ax\", visa\nnop;\n",
    ] {
        let (o, d) = assemble_str("t.s", bad, &opts);
        assert!(o.is_none() && !d.errors.is_empty(), "{bad}");
        asm(bad);
    }
}

// TRLC-LINKS: REQ-TC-010
/// Several qualifiers of a section, in either case; the `double` size is not one of them.
#[test]
fn section_qualifiers_combine() {
    let o = asm(".SECTION/PM/DOUBLE32 code;\nnop;\n.section/dm/doubleany values;\n.word 1;\n");
    assert!(sec(&o, "code").flags.exec);
    assert!(!sec(&o, "values").flags.exec);
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// After a PEYEN change: a move between index registers needs no mode, a compute only runs once
/// more in PEy (a warning); what the old mode changes in PEx stays an error.
#[test]
fn peyen_hazards_are_errors_only_where_the_result_changes() {
    const CLR: &str = "bit clr mode1 0x200000;";
    const SET: &str = "bit set mode1 0x200000;";
    const CLR_RND32: &str = "bit clr mode1 0x210000;";
    let judged = |change: &str, next: &str| {
        let src = format!(".section .text\nf: {change}\n{next}\nnop;\nnop;\n");
        let (_, d) = assemble_str("t.s", &src, &Options::default());
        let hazard = |v: &[String]| v.iter().any(|m| m.contains("MODE1 change"));
        (hazard(&d.errors), hazard(&d.warnings))
    };
    let cases = [
        (CLR, "i4 = i5;", (false, false)),
        (SET, "m4 = i5;", (false, false)),
        (CLR, "i4 = r5;", (true, false)),
        (CLR, "r4 = i5;", (true, false)),
        (CLR, "if eq i4 = i5;", (true, false)),
        (CLR, "r0 = r1 + r2;", (false, true)),
        (CLR, "if eq r0 = r1 + r2;", (false, true)),
        (SET, "r0 = r1 + r2;", (true, false)),
        (CLR, "r0 = r1 + r2, i4 = i5;", (true, false)),
        (CLR, "r0 = r1 + r2, r3 = dm(i4, m4);", (true, false)),
        (CLR, "jump (m14, i12), r0 = r1 + r2;", (false, true)),
        (CLR, "if eq jump (m14, i12), r0 = r1 + r2;", (true, false)),
        (CLR, "if eq r0 = r1 + r2, modify(i4, m4);", (true, false)),
        (CLR, "r0 = r1 + r2, modify(i4, m4);", (false, true)),
        (CLR_RND32, "f0 = f1 + f2;", (true, false)),
        (CLR_RND32, "r0 = lshift r1 by 3;", (false, true)),
    ];
    for (change, next, want) in cases {
        assert_eq!(judged(change, next), want, "{change} {next}");
    }
}
