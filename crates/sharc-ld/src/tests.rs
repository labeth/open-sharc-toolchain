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

// TRLC-LINKS: REQ-TC-020, REQ-TC-091
#[test]
fn overflow_accounts_for_absolute_alignment_and_exact_fits() {
    let mem = MemoryMap::parse(memory::ADSP21371).unwrap();
    for (used, words, expected) in [(8177, 9, 0xE0000), (8176, 16, 0xB9FF0)] {
        let mut ro = filled(data(".rodata", Width::W32), words);
        ro.align = 8;
        let obj = Object {
            sections: vec![
                filled(code(".text"), 1),
                filled(data(".data", Width::W32), used),
                ro,
            ],
            symbols: vec![global("_start", 0, 0), global("table", 2, 0)],
            ..Default::default()
        };
        let out = link(
            &[Input {
                name: "aligned.o".into(),
                obj,
            }],
            &mem,
            &Options::default(),
        )
        .unwrap();
        let table = out.exe.symbols.iter().find(|s| s.name == "table").unwrap();
        assert_eq!(table.value, expected);
    }
}

// TRLC-LINKS: REQ-TC-058
/// A zero-filled section of `size` normal words.
fn bss(name: &str, size: u32) -> Section {
    let mut bss = data(name, Width::W32);
    bss.flags.nobits = true;
    bss.size = size;
    bss
}

// TRLC-LINKS: REQ-TC-058, REQ-TC-060
/// Two objects with zero-filled sections, one of a name that both have; the first asks for the
/// table of ranges.
fn bss_inputs() -> [Input; 2] {
    let first = Object {
        sections: vec![
            filled(code(".text"), 1),
            bss(".bss", 4),
            bss(".bss._a", 3000),
            bss(".bss._empty", 0),
        ],
        symbols: vec![global("_start", 0, 0), undef("__sharc_bss_ranges")],
        ..Default::default()
    };
    let second = Object {
        sections: vec![bss(".bss._a", 3000)],
        ..Default::default()
    };
    [
        Input {
            name: "a.o".into(),
            obj: first,
        },
        Input {
            name: "b.o".into(),
            obj: second,
        },
    ]
}

// TRLC-LINKS: REQ-TC-058, REQ-TC-060
#[test]
fn bss_range_table_tracks_each_input_and_keeps_legacy_bounds() {
    let out = link(
        &bss_inputs(),
        &MemoryMap::parse(memory::ADSP21371).unwrap(),
        &Options::default(),
    )
    .unwrap();
    let sec = |name| &out.exe.sections[out.exe.section_index(name).unwrap()];
    let sym = |name| {
        out.exe
            .symbols
            .iter()
            .find(|s| s.name == name)
            .unwrap()
            .value
    };
    let table = sec(".rodata.__sharc_bss_ranges");
    let a = sec(".bss._a");
    let empty = sec(".bss._empty");
    assert_eq!(
        table.data,
        [
            u64::from(a.addr),
            3000,
            u64::from(empty.addr),
            0,
            u64::from(a.addr + 3000),
            3000
        ]
    );
    let legacy = sec(".bss").addr;
    for (name, value) in [
        ("__sharc_bss_ranges", table.addr),
        ("__sharc_bss_ranges_end", table.addr + 6),
        ("__start_bss", legacy),
        ("__stop_bss", legacy + 4),
    ] {
        assert_eq!(sym(name), value, "{name}");
    }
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
            "region STACK    BLOCK3 nw32 0xE4000 .. 0xE7FFF",
            "region STACK    BLOCK3 nw32 0xE5000 .. 0xE7FFF"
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

// TRLC-LINKS: REQ-TC-022, REQ-TC-132
/// SHARC+: every overlay with code ends with the pad, in its run image and in its load image,
/// as the words after it in the run area are of an overlay that was there before.
#[test]
fn sharc_plus_overlays_end_with_branch_pad() {
    let map = |last: &str| {
        let text = include_str!("../mem/adsp21569.mem").to_string()
            + &format!(
                "memory OV internal base 0x300000 normal 0x300000 .. 0x300FFF\n\
                 region RUN OV nw32 0x300000 .. {last}\n\
                 region LOAD OV nw32 0x300800 .. 0x300FFF\noverlay RUN LOAD .ov1 .ov2 .ovd\n"
            );
        MemoryMap::parse(&text).unwrap()
    };
    let mut o = Object {
        flags: EF_SHARC_PLUS,
        ..Object::default()
    };
    for (n, k) in [(".ov1", 3), (".ov2", 5)] {
        let mut t = code(n);
        for w in 0..k {
            t.push(0x1000 + w);
        }
        o.sections.push(t);
    }
    let mut d = Section::new(
        ".ovd",
        Width::W32,
        SecFlags {
            alloc: true,
            ..Default::default()
        },
    );
    d.push(7);
    o.sections.push(d);
    let input = [Input {
        name: "o".into(),
        obj: o,
    }];
    let out = link(&input, &map("0x3007FF"), &Options::default()).unwrap();
    let sec = |n: &str| out.exe.sections[out.exe.section_index(n).unwrap()].clone();
    let (s1, s2, d) = (sec(".ov1"), sec(".ov2"), sec(".ovd"));
    assert_eq!(
        (s1.size, s2.size, d.size),
        (4 + BRANCH_PAD, 6 + BRANCH_PAD, 1)
    );
    assert!(s1.data[3..].iter().all(|&w| w == 0));
    // 16 instructions are 24 packed words, and 18 are 27
    let lma = |s: &Section| s.lma.unwrap() - 0x30_0800;
    assert_eq!((lma(&s1), lma(&s2), lma(&d)), (0, 24, 24 + 27));
    // room for the code of the overlay (6 instructions, 9 words), but not for the pad
    let e = link(&input, &map("0x30000B"), &Options::default())
        .err()
        .unwrap();
    assert!(e.0.contains("fills region RUN"), "{}", e.0);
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

// TRLC-LINKS: REQ-TC-1528
/// Both default memory files have four descriptions; the one of a link without 40-bit data
/// has no 40-bit region, the others give `.data40` block 3 and `.pmdata40` block 2.
#[test]
fn default_maps_give_40_bit_data_a_block() {
    // (40-bit data for data memory, for program memory), a section, its block
    let placed = [
        ((true, true), ".data40", Some("BLOCK3")),
        ((true, true), ".pmdata40", Some("BLOCK2")),
        ((true, true), ".pmdata", Some("BLOCK1")),
        ((false, true), ".pmdata", Some("BLOCK3")),
        ((true, false), ".pmdata", Some("BLOCK2")),
        ((false, false), ".data40", None),
    ];
    for text in [memory::ADSP21469, include_str!("../mem/adsp21569.mem")] {
        let m = MemoryMap::parse(text).unwrap();
        let plain = m.alts.len() == 3 && m.regions.iter().all(|r| r.view != Width::W40);
        assert!(plain && std::ptr::eq(m.for_data(false, false).unwrap(), &raw const m));
        for ((dm, pm), sec, want) in placed {
            let alt = m.for_data(dm, pm).unwrap();
            assert_eq!(block_of(alt, sec).as_deref(), want, "{sec} with {dm} {pm}");
        }
        let bits: Vec<_> = m.memories.iter().map(|x| x.imdw_bit()).collect();
        let blocks = [Some(0x200), Some(0x400), Some(0x800), Some(0x1000)];
        assert!(bits[..4] == blocks && bits[4..].iter().all(|b| b.is_none()));
    }
    assert!(MemoryMap::parse("[dm41] entry x\n").is_err());
}

// TRLC-LINKS: REQ-TC-1528
/// The memory a description places section `sec` in.
fn block_of(m: &MemoryMap, sec: &str) -> Option<String> {
    let p = m
        .places
        .iter()
        .find(|p| p.patterns.iter().any(|g| glob(g, sec)));
    p.map(|p| m.memories[m.regions[p.region].memory].name.clone())
}

// TRLC-LINKS: REQ-TC-1528
/// An object with 40-bit data sections `secs` (name, words, for program memory) and, with
/// `init`, the start-up routine's symbol on a code section.
fn wide_obj(secs: &[(&str, u64, bool)], init: bool) -> Object {
    let mut o = Object::default();
    o.sections.push(filled(code(".text"), 2));
    for &(n, w, pm) in secs {
        let mut s = filled(data(n, Width::W40), w);
        s.flags.pm = pm;
        o.sections.push(s);
    }
    if init {
        o.symbols.push(global(link::IMDW_INIT, 0, 0));
    }
    o
}

// TRLC-LINKS: REQ-TC-1528, REQ-TC-1529
/// 40-bit data gets block 3 (and block 2 for program memory), the stack moves to block 1,
/// and `__sharc_imdw` has the bits of those blocks; a link without such data has neither the
/// symbol nor another layout.
#[test]
fn wide_data_gets_a_block_and_the_imdw_bits() {
    let run = |secs: &[(&str, u64, bool)]| {
        let inputs = [Input {
            name: "w.o".into(),
            obj: wide_obj(secs, true),
        }];
        link(&inputs, &mem(), &Options::default()).unwrap().exe
    };
    let val = |e: &Object, n: &str| e.symbols.iter().find(|s| s.name == n).map(|s| s.value);
    let addr = |e: &Object, n: &str| e.sections[e.section_index(n).unwrap()].addr;
    let plain = run(&[]);
    assert_eq!(val(&plain, "__sharc_imdw"), None);
    assert_eq!(val(&plain, "__stack_start"), Some(0xE4000));
    let dm = run(&[(".data40", 3, false), (".bss40", 2, false)]);
    assert_eq!(val(&dm, "__sharc_imdw"), Some(0x1000));
    assert_eq!(
        (addr(&dm, ".data40"), addr(&dm, ".bss40")),
        (0xE0000, 0xE0003)
    );
    assert_eq!(val(&dm, "__stack_start"), Some(0xBA000));
    assert_eq!(val(&dm, "__stack_end"), Some(0xBE000));
    let both = run(&[(".data40", 3, false), (".pmdata40", 4, true)]);
    assert_eq!(val(&both, "__sharc_imdw"), Some(0x1800));
    assert_eq!(addr(&both, ".pmdata40"), 0xC0000);
    let pm = run(&[(".pmdata40", 4, true)]);
    assert_eq!(val(&pm, "__sharc_imdw"), Some(0x800));
    assert_eq!(val(&pm, "__stack_start"), Some(0xE4000));
}

// TRLC-LINKS: REQ-TC-1528
/// A memory file that puts 40-bit data in a block with other data, or with the stack, is
/// refused with the sections and the block named.
#[test]
fn wide_data_shares_no_block_with_other_data() {
    let mut o = wide_obj(&[(".data40", 3, false)], true);
    o.sections.push(filled(data(".data", Width::W32), 2));
    let inputs = [Input {
        name: "w.o".into(),
        obj: o,
    }];
    let shared = "memory BLOCK0 internal base 0x80000 normal 0x92000 .. 0x9DFFF\n\
                  memory BLOCK1 internal base 0xA0000 normal 0xB2000 .. 0xBDFFF\n\
                  memory BLOCK3 internal base 0xE0000 normal 0xE0000 .. 0xE7FFF\n\
                  region CODE BLOCK0 pm48 0x8C100 .. 0x93FFF\n\
                  region DATA BLOCK1 nw32 0xB2000 .. 0xB7FFF\n\
                  region WIDE BLOCK1 ep40 0xB0000 .. 0xB3FFF\n\
                  region STACK BLOCK3 nw32 0xE4000 .. 0xE7FFF\n\
                  place .text CODE\nplace .data DATA\nplace .data40 WIDE\n\
                  symbol __stack_end = end STACK\n";
    let e = link(
        &inputs,
        &MemoryMap::parse(shared).unwrap(),
        &Options::default(),
    )
    .err()
    .unwrap();
    for part in ["BLOCK1", ".data40", ".data)", "40-bit data"] {
        assert!(e.0.contains(part), "{e}");
    }
    let with_stack = shared
        .replace(
            "region DATA BLOCK1 nw32 0xB2000 .. 0xB7FFF",
            "region DATA BLOCK3 nw32 0xE0000 .. 0xE3FFF",
        )
        .replace(
            "region STACK BLOCK3 nw32 0xE4000 .. 0xE7FFF",
            "region STACK BLOCK1 nw32 0xB2000 .. 0xB7FFF",
        );
    let e = link(
        &inputs,
        &MemoryMap::parse(&with_stack).unwrap(),
        &Options::default(),
    )
    .err()
    .unwrap();
    assert!(e.0.contains("the stack") && e.0.contains("BLOCK1"), "{e}");
}

// TRLC-LINKS: REQ-TC-1529
/// A link with 40-bit data needs `__sharc_imdw_init`: an error without a definition; a lazy
/// member that defines it is pulled in by such a link only.
#[test]
fn wide_data_needs_the_start_up_routine() {
    let prog = |wide: bool| {
        let secs: &[(&str, u64, bool)] = if wide { &[(".bss40", 2, false)] } else { &[] };
        [Input {
            name: "p.o".into(),
            obj: wide_obj(secs, false),
        }]
    };
    let e = link(&prog(true), &mem(), &Options::default())
        .err()
        .unwrap();
    assert!(e.0.contains("__sharc_imdw_init"), "{e}");
    let mut member = Object::default();
    member.sections.push(filled(code(".text"), 5));
    member.symbols.push(global(link::IMDW_INIT, 0, 0));
    let lazy = [Input {
        name: "imdw.o".into(),
        obj: member,
    }];
    let text = |wide: bool| {
        let out = link_lazy((&prog(wide), &lazy), &mem(), &Options::default()).unwrap();
        out.exe.sections[out.exe.section_index(".text").unwrap()].size
    };
    assert_eq!((text(false), text(true)), (2, 7));
}

// TRLC-LINKS: REQ-TC-1528
/// A memory file cannot put 40-bit data in external memory (only a block of internal memory
/// is 40 bits wide); internal memory that is none of the four blocks is refused at the link.
#[test]
fn wide_data_in_external_memory_is_refused() {
    let text = "memory BLOCK0 internal base 0x80000 normal 0x92000 .. 0x9DFFF\n\
                memory DDR2 external normal 0x200000 .. 0x2FFFFF\n\
                region CODE BLOCK0 pm48 0x8C100 .. 0x93FFF\n\
                region WIDE DDR2 ep40 0x200000 .. 0x200FFF\n\
                place .text CODE\nplace .data40 WIDE\n";
    let e = MemoryMap::parse(text).err().unwrap();
    assert!(e.msg.contains("ep40 not available in DDR2"), "{}", e.msg);
    let odd = "memory BLOCK0 internal base 0x80000 normal 0x92000 .. 0x9DFFF\n\
               memory ODD internal base 0x180000 normal 0x180000 .. 0x187FFF\n\
               region CODE BLOCK0 pm48 0x8C100 .. 0x93FFF\n\
               region WIDE ODD ep40 0x180000 .. 0x180FFF\n\
               place .text CODE\nplace .data40 WIDE\n";
    let inputs = [Input {
        name: "w.o".into(),
        obj: wide_obj(&[(".data40", 3, false)], true),
    }];
    let e = link(
        &inputs,
        &MemoryMap::parse(odd).unwrap(),
        &Options::default(),
    )
    .err()
    .unwrap();
    for part in [".data40", "ODD", "internal memory block"] {
        assert!(e.0.contains(part), "{e}");
    }
}

// TRLC-LINKS: REQ-TC-1528
/// When the stack and the 32-bit data do not fit beside the blocks that 40-bit data has to
/// itself, the error names the section and region that overflow, the 40-bit sections and
/// their block; the same data without a 40-bit object links.
#[test]
fn no_room_beside_wide_data_is_explained() {
    // The default description has 0xC000 words of DATA, 0x8000 of them with 40-bit data
    // for data memory, as the stack takes the rest of block 1.
    let prog = |wide: bool| {
        let secs: &[(&str, u64, bool)] = if wide { &[(".bss40", 2, false)] } else { &[] };
        let mut o = wide_obj(secs, true);
        o.sections.push(filled(data(".data", Width::W32), 0xA000));
        [Input {
            name: "p.o".into(),
            obj: o,
        }]
    };
    link(&prog(false), &mem(), &Options::default()).unwrap();
    let e = link(&prog(true), &mem(), &Options::default())
        .err()
        .unwrap();
    for part in [
        "region DATA overflow",
        ".data ",
        "native 40-bit objects",
        "BLOCK3",
    ] {
        assert!(e.0.contains(part), "{e}");
    }
    // 40-bit data larger than its block: the plain overflow of its region.
    let big = [Input {
        name: "p.o".into(),
        obj: wide_obj(&[(".bss40", 0x6000, false)], true),
    }];
    let e = link(&big, &mem(), &Options::default()).err().unwrap();
    assert!(
        e.0.contains("region DATA40 overflow") && e.0.contains(".bss40"),
        "{e}"
    );
}
