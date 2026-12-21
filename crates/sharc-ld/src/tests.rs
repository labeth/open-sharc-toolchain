// ENGMODEL-OWNER-UNIT: FU-TC-LD
use super::*;
use link::BRANCH_PAD;
use sharc_obj::reloc::*;

// TRLC-LINKS: REQ-TC-020
fn code(name: &str) -> Section {
    Section::new(
        name,
        Width::W48,
        SecFlags {
            alloc: true,
            exec: true,
            pm: true,
            ..Default::default()
        },
    )
}
// TRLC-LINKS: REQ-TC-020
fn data(name: &str, w: Width) -> Section {
    Section::new(
        name,
        w,
        SecFlags {
            alloc: true,
            write: true,
            ..Default::default()
        },
    )
}
// TRLC-LINKS: REQ-TC-020
fn global(name: &str, sec: usize, v: u32) -> Symbol {
    Symbol {
        bind: Bind::Global,
        ..Symbol::new(name, SymSection::Sec(sec), v)
    }
}
// TRLC-LINKS: REQ-TC-020
fn undef(name: &str) -> Symbol {
    Symbol {
        bind: Bind::Global,
        ..Symbol::new(name, SymSection::Undef, 0)
    }
}
// TRLC-LINKS: REQ-TC-020
/// Section `s` holding the words 0, 1, ... `n - 1`.
fn filled(mut s: Section, n: u64) -> Section {
    for k in 0..n {
        s.push(k);
    }
    s
}
// TRLC-LINKS: REQ-TC-020
fn mem() -> MemoryMap {
    MemoryMap::parse(memory::ADSP21469).unwrap()
}

// TRLC-LINKS: REQ-TC-020
/// a.o: _start in .text, calls `f` (ADDR24), loops back to itself (PCREL24), loads `buf`.
fn obj_a() -> Object {
    let mut o = Object::default();
    let mut t = code(".text");
    t.push(0x0000_0000_0000); // nop
    t.push(0x0624_0000_0000); // call f      (ADDR24 -> f)
    t.push(0x0700_0000_0000); // jump (pc,_start)  PCREL24
    t.push(0x0F00_0000_0000); // ureg = buf  ADDR32
    t.relocs = vec![
        Reloc {
            offset: 1,
            rtype: R_SHARC_ADDR24,
            sym: 1,
            addend: 0,
        },
        Reloc {
            offset: 2,
            rtype: R_SHARC_PCREL24,
            sym: 0,
            addend: 0,
        },
        Reloc {
            offset: 3,
            rtype: R_SHARC_ADDR32,
            sym: 2,
            addend: 1,
        },
    ];
    o.sections.push(t);
    o.symbols = vec![global("_start", 0, 0), undef("f"), undef("buf")];
    o
}

// TRLC-LINKS: REQ-TC-020
/// b.o: f in .text, buf in .data, a .bss and a short-word section, `.word f` in data.
fn obj_b() -> Object {
    let mut o = Object::default();
    let mut t = code(".text");
    t.push(0x0A3E_0000_0000); // rts
    t.push(0x0700_0000_0000); // jump (pc, f)  PCREL24 backwards by 1
    t.relocs.push(Reloc {
        offset: 1,
        rtype: R_SHARC_PCREL24,
        sym: 0,
        addend: 0,
    });
    let mut d = data(".data", Width::W32);
    d.push(1);
    d.push(0);
    d.relocs.push(Reloc {
        offset: 1,
        rtype: R_SHARC_DATA32,
        sym: 0,
        addend: 0,
    });
    let bss = Section {
        size: 100,
        ..Section::new(
            ".bss",
            Width::W32,
            SecFlags {
                alloc: true,
                write: true,
                nobits: true,
                ..Default::default()
            },
        )
    };
    let mut sw = data(".data.sw", Width::W16);
    sw.push(0xAAAA);
    sw.push(0xBBBB);
    sw.push(0xCCCC);
    o.sections = vec![t, d, bss, sw];
    o.symbols = vec![
        global("f", 0, 0),
        global("buf", 1, 0),
        Symbol::new("local_b", SymSection::Sec(1), 1),
    ];
    o
}

// TRLC-LINKS: REQ-TC-020
fn inputs() -> Vec<Input> {
    vec![
        Input {
            name: "a.o".into(),
            obj: obj_a(),
        },
        Input {
            name: "b.o".into(),
            obj: obj_b(),
        },
    ]
}

// TRLC-LINKS: REQ-TC-020
#[test]
fn links_and_relocates() {
    let out = link(&inputs(), &mem(), &Options::default()).unwrap();
    let e = &out.exe;
    let text = &e.sections[e.section_index(".text").unwrap()];
    assert_eq!((text.addr, text.size), (0x8C100, 6));
    let relocated = [text.data[1], text.data[2], text.data[3], text.data[5]];
    assert_eq!(
        relocated,
        [
            0x0624_0008_C104, // call f: f = 0x8C104
            0x0700_00FF_FFFE, // jump (pc,_start) at 0x8C102 -> -2
            0x0F00_000B_2001, // buf+1: .data at 0xB2000
            0x0700_00FF_FFFF, // jump (pc, f) at 0x8C105 -> -1
        ]
    );
    let d = &e.sections[e.section_index(".data").unwrap()];
    assert_eq!((d.addr, &d.data[..]), (0xB2000, &[1, 0x8C104][..]));
    assert_eq!(e.entry, 0x8C100);
    // Short-word data follows .data in the short view; .bss realigns to a normal word.
    let addr = |n: &str| e.sections[e.section_index(n).unwrap()].addr;
    assert_eq!((addr(".data.sw"), addr(".bss")), (0xB2002 * 2, 0xB2004));
    // Linker symbols.
    let sym = |n: &str| e.symbols.iter().find(|s| s.name == n).map(|s| s.value);
    assert_eq!(
        ["__stack_end", "__start_bss", "__stop_bss", "local_b"].map(sym),
        [
            Some(0xE8000),
            Some(0xB2004),
            Some(0xB2004 + 100),
            Some(0xB2001)
        ]
    );
    assert!(out.map.contains(".text"));
    assert!(out.map.contains("b.o(.data)"));
    // The executable round-trips through ELF.
    let back = Object::parse(&e.to_bytes()).unwrap();
    assert_eq!(back.sections, e.sections);
    assert_eq!(back.entry, e.entry);
}

// TRLC-LINKS: REQ-TC-020
#[test]
fn undefined_symbol() {
    let i = vec![Input {
        name: "a.o".into(),
        obj: obj_a(),
    }];
    let e = link(&i, &mem(), &Options::default()).err().unwrap();
    assert!(e.0.contains("undefined symbol f"), "{e}");
}

// TRLC-LINKS: REQ-TC-020
#[test]
fn duplicate_symbol() {
    let mut i = inputs();
    i.push(Input {
        name: "c.o".into(),
        obj: obj_b(),
    });
    let e = link(&i, &mem(), &Options::default()).err().unwrap();
    assert!(e.0.contains("duplicate symbol"), "{e}");
}

// TRLC-LINKS: REQ-TC-020
#[test]
fn weak_is_overridden() {
    let mut i = inputs();
    let mut c = obj_b();
    for s in &mut c.symbols {
        if s.bind == Bind::Global {
            s.bind = Bind::Weak;
        }
    }
    i.insert(
        0,
        Input {
            name: "weak.o".into(),
            obj: c,
        },
    );
    let out = link(&i, &mem(), &Options::default()).unwrap();
    // The strong `f` (from b.o, second input after the weak one) wins.
    let f = out.exe.symbols.iter().find(|s| s.name == "f").unwrap();
    let text = &out.exe.sections[0];
    assert_eq!(text.size, 2 + 4 + 2);
    assert_eq!(f.value, 0x8C100 + 2 + 4);
}

// TRLC-LINKS: REQ-TC-020
#[test]
fn pcrel_overflow_is_an_error() {
    let mut a = obj_a();
    a.sections[0].relocs = vec![Reloc {
        offset: 0,
        rtype: R_SHARC_PCREL6,
        sym: 2,
        addend: 0,
    }];
    let i = vec![
        Input {
            name: "a.o".into(),
            obj: a,
        },
        Input {
            name: "b.o".into(),
            obj: obj_b(),
        },
    ];
    let e = link(&i, &mem(), &Options::default()).err().unwrap();
    assert!(e.0.contains("does not fit"), "{e}");
}

// TRLC-LINKS: REQ-TC-021
#[test]
fn region_overflow() {
    let m = MemoryMap::parse(
        "memory B internal base 0x80000 normal 0x80000 .. 0x8FFFF\n\
         region R B pm48 0x80000 .. 0x80002\nplace .text R\n",
    )
    .unwrap();
    let mut o = Object::default();
    let mut t = code(".text");
    for _ in 0..4 {
        t.push(0);
    }
    o.sections.push(t);
    let e = link(
        &[Input {
            name: "x.o".into(),
            obj: o,
        }],
        &m,
        &Options::default(),
    )
    .err()
    .unwrap();
    assert!(e.0.contains("overflow"), "{e}");
}

/// An orphan (no `place` matches) is an error naming it and its kind when the memory file has
/// no `orphan` statement for that kind.
// TRLC-LINKS: REQ-TC-020
#[test]
fn orphan_section() {
    let mut o = Object::default();
    let mut t = code(".weird");
    t.push(0);
    o.sections.push(t);
    let no_orphans: String = memory::ADSP21469
        .lines()
        .filter(|l| !l.starts_with("orphan"))
        .map(|l| format!("{l}\n"))
        .collect();
    let e = link(
        &[Input {
            name: "x.o".into(),
            obj: o,
        }],
        &MemoryMap::parse(&no_orphans).unwrap(),
        &Options::default(),
    )
    .err()
    .unwrap();
    assert!(e.0.contains("no place statement"), "{e}");
    assert!(e.0.contains("x.o(.weird, code)"), "{e}");
    assert!(e.0.contains("orphan code|data REGION"), "{e}");
}

/// The default maps' `orphan` statements place sections named by the program (GCC's
/// `section("mycode")`, `section("seg_pmco")`) by their flags: code after `.text` in CODE,
/// data after `.data` in DATA; `.text` and `.data` keep their addresses.
// TRLC-LINKS: REQ-TC-020
#[test]
fn orphan_sections_placed_by_kind() {
    let mut o = Object::default();
    let codes = [(".text", 2), ("mycode", 3), ("seg_pmco", 1)].map(|(n, w)| filled(code(n), w));
    let datas = [("mydata", 2), (".data", 1)].map(|(n, w)| filled(data(n, Width::W32), w));
    o.sections.extend(codes.into_iter().chain(datas));
    let inputs = [Input {
        name: "x.o".into(),
        obj: o,
    }];
    let out = link(&inputs, &mem(), &Options::default()).unwrap();
    let addr = |n: &str| out.exe.sections[out.exe.section_index(n).unwrap()].addr;
    assert_eq!(
        [".text", "mycode", "seg_pmco", ".data", "mydata"].map(addr),
        [0x8C100, 0x8C102, 0x8C105, 0xB2000, 0xB2001]
    );
    let e = MemoryMap::parse("orphan code NOWHERE\n").unwrap_err();
    assert!(e.msg.contains("unknown region"), "{e}");
    let twice = format!("{}orphan code CODE\n", memory::ADSP21469);
    assert!(MemoryMap::parse(&twice).is_err());
}

// TRLC-LINKS: REQ-TC-020
#[test]
fn alignment_in_48bit_view() {
    let mut a = Object::default();
    let mut t = code(".text");
    t.push(1);
    a.sections.push(t);
    let mut b = Object::default();
    let mut t = code(".text");
    t.align = 8;
    t.push(2);
    b.sections.push(t);
    b.symbols.push(global("g", 0, 0));
    let out = link(
        &[
            Input {
                name: "a".into(),
                obj: a,
            },
            Input {
                name: "b".into(),
                obj: b,
            },
        ],
        &mem(),
        &Options {
            entry: Some("g".into()),
        },
    )
    .unwrap();
    let text = &out.exe.sections[0];
    assert_eq!(text.addr, 0x8C100);
    assert_eq!(text.data, vec![1, 0, 0, 0, 0, 0, 0, 0, 2]);
    assert_eq!(out.exe.entry, 0x8C108);
}

/// An object with one function `name` of `words` instructions in `.text` and a `.debug_line`
/// program giving its first two words lines `line` and `line + 1` of `file`.
struct LineObj<'a> {
    name: &'a str,
    file: &'a str,
    line: u32,
    words: usize,
}

impl LineObj<'_> {
    // TRLC-LINKS: REQ-TC-020
    fn object(&self) -> Object {
        use sharc_obj::debug::*;
        let n = self.words;
        let mut o = Object::default();
        let mut t = code(".text");
        for _ in 0..n {
            t.push(0);
        }
        o.sections.push(t);
        o.symbols.push(Symbol {
            kind: SymKind::Section,
            ..Symbol::new(".text", SymSection::Sec(0), 0)
        });
        o.symbols.push(Symbol {
            kind: SymKind::Func,
            size: n as u32,
            ..global(self.name, 0, 0)
        });
        let row = |off: u32, line: u32| Row {
            off,
            file: 1,
            line,
            col: 0,
        };
        let seq = Sequence {
            sym: 0,
            rows: vec![row(0, self.line), row(1, self.line + 1)],
            end: n as u32,
        };
        let (bytes, relocs) = write_line_program(&[self.file.to_string()], &[seq]);
        let mut d = Section::new(DEBUG_LINE, Width::W8, SecFlags::default());
        d.size = bytes.len() as u32;
        d.data = bytes.into_iter().map(u64::from).collect();
        d.relocs = relocs;
        o.sections.push(d);
        o
    }
}

// TRLC-LINKS: REQ-TC-020
/// a.o (`_start`, 3 words, a.c from line 5) and b.o (`f`, 2 words, b.c from line 20).
fn line_inputs() -> Vec<Input> {
    let a = LineObj {
        name: "_start",
        file: "a.c",
        line: 5,
        words: 3,
    };
    let b = LineObj {
        name: "f",
        file: "b.c",
        line: 20,
        words: 2,
    };
    vec![
        Input {
            name: "a.o".into(),
            obj: a.object(),
        },
        Input {
            name: "b.o".into(),
            obj: b.object(),
        },
    ]
}

// TRLC-LINKS: REQ-TC-020
#[test]
fn debug_line_is_relocated_and_queryable() {
    use sharc_obj::debug::*;
    let ins = line_inputs();
    let out = link(&ins, &mem(), &Options::default()).unwrap();
    let elf = out.exe.to_bytes();
    let d = DebugInfo::from_elf(&elf).unwrap();
    let lines =
        [0x8C100, 0x8C102, 0x8C103, 0x8C105].map(|a| d.line(a).map(|l| (l.file, l.line, l.col)));
    assert_eq!(
        lines,
        [
            Some(("a.c", 5, 0)),
            Some(("a.c", 6, 0)),
            Some(("b.c", 20, 0)),
            None
        ]
    );
    assert_eq!(
        (
            d.symbol(0x8C104),
            d.lookup_symbol("_start"),
            d.address_of("b.c", 21)
        ),
        (Some(("f", 1)), Some(0x8C100), vec![0x8C104])
    );
    assert!(d
        .sections()
        .iter()
        .any(|s| s.name == ".text" && s.addr == 0x8C100 && s.width == Width::W48));
    assert!(d
        .symbols()
        .any(|(n, a, sz, k)| n == "f" && a == 0x8C103 && sz == 2 && k == SymKind::Func));
}

// TRLC-LINKS: REQ-TC-022
#[test]
fn overlays_share_run_address_and_get_load_images() {
    let text = format!(
        "{}region OVL BLOCK3 nw32 0xE4000 .. 0xE4FFF\noverlay OVL EXT2 .ov1 .ov2\n",
        memory::ADSP21469.replace(
            "region STACK  BLOCK3 nw32 0xE4000 .. 0xE7FFF",
            "region STACK  BLOCK3 nw32 0xE5000 .. 0xE7FFF"
        )
    );
    let m = MemoryMap::parse(&text).unwrap();
    let mut o = Object::default();
    for (n, k) in [(".ov1", 3), (".ov2", 5)] {
        let mut t = code(n);
        for w in 0..k {
            t.push(0x1000 + w);
        }
        o.sections.push(t);
    }
    o.symbols.push(global("f1", 0, 0));
    o.symbols.push(global("f2", 1, 0));
    let out = link(
        &[Input {
            name: "o".into(),
            obj: o,
        }],
        &m,
        &Options::default(),
    )
    .unwrap();
    let e = &out.exe;
    let s1 = &e.sections[e.section_index(".ov1").unwrap()];
    let s2 = &e.sections[e.section_index(".ov2").unwrap()];
    assert_eq!(s1.addr, s2.addr);
    assert_eq!(s1.addr % 2, 0);
    assert_eq!((s1.size, s2.size), (4, 6)); // padded to whole pairs
                                            // 4 instructions = 6 packed words
    assert_eq!((s1.lma, s2.lma), (Some(0x48_0000), Some(0x48_0000 + 6)));
    let sym = |n: &str| e.symbols.iter().find(|s| s.name == n).map(|s| s.value);
    assert_eq!(sym("__load_start_ov2"), Some(0x48_0006));
    assert_eq!(sym("__load_stop_ov2"), Some(0x48_0006 + 9));
    assert_eq!(sym("f1"), sym("f2"));
    // normal-word alias of the run area
    let nw = sym("__run_nw_start_ov1").unwrap();
    assert_eq!(nw, 0xE0000 + (s1.addr - 0xE0000) * 3 / 2);
    assert!(out.map.contains("overlay: load image"));
    let back = Object::parse(&e.to_bytes()).unwrap();
    assert_eq!(
        back.sections[back.section_index(".ov2").unwrap()].lma,
        Some(0x48_0006)
    );
}

// TRLC-LINKS: REQ-TC-062
/// A lazy member defining `name` in its own `.text` and referencing `refs`.
fn member(name: &str, refs: &[&str]) -> Input {
    let mut o = Object::default();
    let mut t = code(".text");
    t.push(0x0A3E_0000_0000); // rts
    o.sections.push(t);
    o.symbols = vec![global(name, 0, 0)];
    o.symbols.extend(refs.iter().map(|r| undef(r)));
    Input {
        name: format!("{name}.o"),
        obj: o,
    }
}

// TRLC-LINKS: REQ-TC-062
#[test]
fn lazy_members_only_when_referenced() {
    let lib = vec![
        member("unused", &[]),
        member("g", &["h"]),
        member("h", &[]),
        member("f", &[]), // b.o already defines f: never pulled in
    ];
    // Nothing referenced: the image equals the plain link.
    let plain = link(&inputs(), &mem(), &Options::default()).unwrap();
    let lazy = link_lazy((&inputs(), &lib), &mem(), &Options::default()).unwrap();
    assert_eq!(plain.exe, lazy.exe);
    assert_eq!(plain.map, lazy.map);
    // a.o referencing g pulls g and, through it, h; not `unused`, not the second f.
    let mut ins = inputs();
    ins[0].obj.symbols.push(undef("g"));
    let out = link_lazy((&ins, &lib), &mem(), &Options::default()).unwrap();
    assert!(out.map.contains("g.o(.text)") && out.map.contains("h.o(.text)"));
    assert!(!out.map.contains("unused.o") && !out.map.contains("f.o("));
}

// TRLC-LINKS: REQ-TC-020, REQ-TC-132
/// SHARC+: every code output section ends with twelve 48-bit NOPs after its last instruction
/// (PRM 4-13, branch predictor), in its region; the 2146x layout is unchanged.
#[test]
fn sharc_plus_code_ends_with_branch_pad() {
    let mut o = Object::default();
    let mut t = code(".text");
    t.push(0x0000_0000_0000); // nop
    t.push(0x0A3E_0000_0000); // rts
    o.sections.push(t);
    o.symbols.push(global("_start", 0, 0));
    let mut v = Section::new(
        ".vtext",
        Width::W16,
        SecFlags {
            alloc: true,
            exec: true,
            pm: true,
            ..Default::default()
        },
    );
    v.push(0x0ABE); // rts (16-bit)
    o.sections.push(v);
    let old = link(
        &[Input {
            name: "a.o".into(),
            obj: o.clone(),
        }],
        &mem(),
        &Options::default(),
    )
    .unwrap();
    let sec = |e: &Object, n: &str| e.sections[e.section_index(n).unwrap()].clone();
    assert_eq!(sec(&old.exe, ".text").size, 2);
    o.flags = EF_SHARC_PLUS;
    let plus = MemoryMap::parse(include_str!("../mem/adsp21569.mem")).unwrap();
    let new = link(
        &[Input {
            name: "a.o".into(),
            obj: o,
        }],
        &plus,
        &Options::default(),
    )
    .unwrap();
    let text = sec(&new.exe, ".text");
    assert_eq!(text.size, 2 + BRANCH_PAD);
    assert!(text.data[2..].iter().all(|&w| w == 0));
    let vtext = sec(&new.exe, ".vtext");
    assert_eq!(vtext.size, 1 + 3 * BRANCH_PAD);
    // .vtext follows the padded .text in the 16-bit view of the same block (base 0x90000:
    // ISA a is short 2 * 0x90000 + 3 * (a - 0x90000))
    assert!(vtext.addr >= 2 * 0x90000 + 3 * (text.addr + text.size - 0x90000));
}

// TRLC-LINKS: REQ-TC-020, REQ-TC-132
/// SHARC+: a code section that fills its region (the 128-word IVT) is not padded when code
/// follows it in the same memory; without that code the link fails.
#[test]
fn sharc_plus_full_region_needs_following_code() {
    let plus = MemoryMap::parse(include_str!("../mem/adsp21569.mem")).unwrap();
    let obj = |with_text: bool| {
        let mut o = Object {
            flags: EF_SHARC_PLUS,
            ..Object::default()
        };
        let mut ivt = code(".ivt");
        for _ in 0..128 {
            ivt.push(0x0A3E_0000_0000); // rts
        }
        o.sections.push(ivt);
        o.symbols.push(global("_start", 0, 0));
        if with_text {
            let mut t = code(".text");
            t.push(0x0A3E_0000_0000);
            o.sections.push(t);
        }
        vec![Input {
            name: "a.o".into(),
            obj: o,
        }]
    };
    let out = link(&obj(true), &plus, &Options::default()).unwrap();
    let e = &out.exe;
    assert_eq!(e.sections[e.section_index(".ivt").unwrap()].size, 128);
    assert_eq!(
        e.sections[e.section_index(".text").unwrap()].size,
        1 + BRANCH_PAD
    );
    let e = link(&obj(false), &plus, &Options::default()).err().unwrap();
    assert!(e.0.contains("fills region IVT"), "{}", e.0);
}

mod map;

// TRLC-LINKS: REQ-TC-1466
/// Objects recording different formats of `double` (or of `long double`) do not link; an
/// object recording none links with any, and the executable records the common format.
#[test]
fn float_abi_mismatch_is_refused() {
    let with = |d: u32, ld: u32| {
        let mut i = inputs();
        i[0].obj.flags |= float_abi_flags(d, 0);
        i[1].obj.flags |= float_abi_flags(ld, ld);
        i
    };
    let e = link(&with(40, 32), &mem(), &Options::default())
        .err()
        .unwrap();
    assert!(
        e.0.contains("b.o uses 32-bit double and a.o 40-bit double"),
        "{e}"
    );
    assert!(e.0.contains("different -fdouble"), "{e}");
    let out = link(&with(40, 0), &mem(), &Options::default()).unwrap();
    assert_eq!(float_abi_of(out.exe.flags), (40, 0));
    let mut i = with(0, 40);
    i[0].obj.flags |= float_abi_flags(0, 32);
    let e = link(&i, &mem(), &Options::default()).err().unwrap();
    assert!(e.0.contains("-flong-double"), "{e}");
    let out = link(&with(0, 0), &mem(), &Options::default()).unwrap();
    assert_eq!(float_abi_of(out.exe.flags), (0, 0));
}
