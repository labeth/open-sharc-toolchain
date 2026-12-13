// ENGMODEL-OWNER-UNIT: FU-TC-LD
//! mem/adsp21569.mem (-mcpu=adsp-2156x) against the ADSP-2156x data sheet rev D, Table 2 p. 8
//! (L1 views), Table 3 p. 9 (L2) and Table 6 p. 9 (DMC0 DDR3), and the boot ROM's reserved L2
//! (HWR Table 40-1 p. 40-1).

use sharc_ld::memory::MemoryMap;
use sharc_obj::{Bind, Object, SecFlags, Section, Symbol, Width, EF_SHARC_PLUS};

const MAP: &str = include_str!("../mem/adsp21569.mem");

/// (block, normal-word address, view, address in that view) from DS-2156x Table 2.
const VIEWS: [(&str, u32, Width, u32); 8] = [
    ("BLOCK0", 0x9_0000, Width::W64, 0x4_8000),
    ("BLOCK0", 0x9_0000, Width::W16, 0x12_0000),
    ("BLOCK0", 0x9_BFFE, Width::W64, 0x4_DFFF),
    ("BLOCK1", 0xB_0000, Width::W48, 0xB_0000),
    ("BLOCK1", 0xB_0000, Width::W16, 0x16_0000),
    ("BLOCK2", 0xC_0000, Width::W64, 0x6_0000),
    ("BLOCK3", 0xE_0000, Width::W16, 0x1C_0000),
    ("BLOCK3", 0xE_0000, Width::W64, 0x7_0000),
];

// TRLC-LINKS: REQ-TC-092
#[test]
fn l1_views_match_data_sheet_table2() {
    let m = MemoryMap::parse(MAP).unwrap();
    for (name, nw, view, want) in VIEWS {
        let b = m.memories.iter().find(|x| x.name == name).unwrap();
        let u = b.to_unit(Width::W32, nw).unwrap();
        assert_eq!(b.from_unit(view, u), Some(want), "{name} {nw:#x} {view:?}");
    }
    // block 0: the last 48-bit word 0x97FFF ends with the last normal word 0x9BFFF
    let b0 = &m.memories[0];
    let end48 = b0.to_unit(Width::W48, 0x9_7FFF).unwrap() + 3;
    assert_eq!(end48, b0.to_unit(Width::W32, 0x9_BFFF).unwrap() + 2);
}

// TRLC-LINKS: REQ-TC-092
#[test]
fn caches_and_boot_rom_areas_are_free() {
    let m = MemoryMap::parse(MAP).unwrap();
    let end = |n: &str| m.memories.iter().find(|x| x.name == n).unwrap().end;
    // the top 128 Kbit (0x1000 words) of blocks 1-3 are the L1 caches (PRM 8-1, 1-3)
    let tops = [
        ("BLOCK1", 0xB_BFFF),
        ("BLOCK2", 0xC_7FFF),
        ("BLOCK3", 0xE_7FFF),
    ];
    for (n, top) in tops {
        assert_eq!(end(n), top - 0x1000, "{n}");
    }
    // L2 ends below the boot ROM's 8 KB (bytes 0x200FE000 = normal word 0x0803F800)
    assert_eq!(end("L2"), 0x0803_F800 - 1);
}

// TRLC-LINKS: REQ-TC-560
#[test]
fn ddr3_regions_match_data_sheet_table6() {
    let m = MemoryMap::parse(MAP).unwrap();
    let reg = |n: &str| m.regions.iter().find(|r| r.name == n).unwrap();
    let ext = reg("EXT");
    assert_eq!(
        (ext.view, ext.vstart, ext.vend),
        (Width::W32, 0x0800_0000, 0x0803_F7FF)
    );
    let code = reg("EXTCODE");
    assert_eq!(
        (code.view, code.vstart, code.vend),
        (Width::W48, 0x40_0000, 0x4F_FFFF)
    );
    let ext2 = reg("EXT2");
    assert_eq!(
        (ext2.view, ext2.vstart, ext2.vend),
        (Width::W32, 0x1018_0000, 0x17FF_FFFF)
    );
    // DMC0 ISA view (6 bytes per word) covers bytes 0x80000000..0x805FFFFF = 0x180000 normal words;
    // EXT2 starts right above it at normal word 0x10180000 so DDR3 data cannot overwrite DDR3 code.
    let isa_bytes = (code.vend - code.vstart + 1) as u64 * 6;
    assert_eq!(0x1000_0000 + isa_bytes / 4, ext2.vstart as u64);
}

// TRLC-LINKS: REQ-TC-560
/// Builds a minimal SHARC+ relocatable object containing `.text`, `.ext`, `.extbss`, `.ext2`
/// (larger than 1 MB L2) and `.exttext`.
fn sharc_plus_ext_obj() -> Object {
    let code = SecFlags {
        alloc: true,
        exec: true,
        pm: true,
        ..Default::default()
    };
    let data = SecFlags {
        alloc: true,
        write: true,
        ..Default::default()
    };
    let bss = SecFlags {
        nobits: true,
        ..data
    };
    let mut obj = Object {
        flags: EF_SHARC_PLUS,
        ..Default::default()
    };
    let mut text = Section::new(".text", Width::W48, code);
    text.push(0);
    let mut ext = Section::new(".ext", Width::W32, data);
    ext.push(0x1111_2222);
    let mut extbss = Section::new(".extbss", Width::W32, bss);
    extbss.size = 64;
    let mut ext2 = Section::new(".ext2", Width::W32, bss);
    ext2.size = 300_000; // > L2 SRAM (260,096 words)
    let mut exttext = Section::new(".exttext", Width::W48, code);
    exttext.push(0);
    obj.sections = vec![text, ext, extbss, ext2, exttext];
    obj.symbols.push(Symbol {
        bind: Bind::Global,
        ..Symbol::new("_start", sharc_obj::SymSection::Sec(0), 0)
    });
    obj
}

// TRLC-LINKS: REQ-TC-560
#[test]
fn links_ext_ext2_and_exttext_on_sharc_plus() {
    let m = MemoryMap::parse(MAP).unwrap();
    let input = sharc_ld::Input {
        name: "ext.o".into(),
        obj: sharc_plus_ext_obj(),
    };
    let out = sharc_ld::link(&[input], &m, &Default::default()).unwrap();
    let sec = |n: &str| out.exe.sections.iter().find(|s| s.name == n).unwrap();
    assert_eq!(sec(".ext").addr, 0x0800_0000);
    assert_eq!(sec(".extbss").addr, 0x0800_0001);
    assert_eq!(sec(".ext2").addr, 0x1018_0000);
    assert_eq!(sec(".ext2").size, 300_000);
    let et = sec(".exttext");
    assert_eq!(et.addr, 0x40_0000);
    // 1 word + 12 SHARC+ branch-predictor NOPs = 13, rounded to even external pair = 14.
    assert_eq!(et.size, 14);
}
