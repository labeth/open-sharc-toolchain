// ENGMODEL-OWNER-UNIT: FU-TC-LD
//! The map file (`-Map`): every part on a small hand-checked link, overlay load images,
//! determinism (format: the crate README and docs/architecture.md).

use super::*;

/// Block 0: 32 normal words (64 units): IVT 4 instructions (12 units), CODE 16 (48 units),
/// 4 units outside every region. Block 1: 16 normal words, DATA the first 8. DDR2: a load
/// region for overlays.
const MEM: &str = "\
memory BLOCK0 internal base 0x80000 normal 0x92000 .. 0x9201F
memory BLOCK1 internal base 0xA0000 normal 0xB2000 .. 0xB200F
region IVT  BLOCK0 pm48 0x8C000 .. 0x8C003
region CODE BLOCK0 pm48 0x8C004 .. 0x8C013
region DATA BLOCK1 nw32 0xB2000 .. 0xB2007
place .ivt IVT
place .text CODE
place .data DATA
entry _start
";

/// a.o: `.ivt` 2 instructions, `.text` 3 (`_start`, `f` declared 1 word at offset 2),
/// `.data` 3 words (`buf`, declared 3 words).
fn obj_a() -> Input {
    let o = Object {
        sections: vec![
            filled(code(".ivt"), 2),
            filled(code(".text"), 3),
            filled(data(".data", Width::W32), 3),
        ],
        symbols: obj_a_symbols(),
        ..Default::default()
    };
    Input {
        name: "a.o".into(),
        obj: o,
    }
}

/// a.o's symbols.
fn obj_a_symbols() -> Vec<Symbol> {
    vec![
        global("_start", 1, 0),
        Symbol {
            size: 1,
            ..global("f", 1, 2)
        },
        Symbol {
            size: 3,
            ..global("buf", 2, 0)
        },
    ]
}

/// b.o: `.text` 4 instructions aligned to 4 (local `g`, no size).
fn obj_b() -> Input {
    let mut t = filled(code(".text"), 4);
    t.align = 4;
    let o = Object {
        sections: vec![t],
        symbols: vec![Symbol::new("g", SymSection::Sec(0), 0)],
        ..Default::default()
    };
    Input {
        name: "b.o".into(),
        obj: o,
    }
}

const WANT: &str = "\
# sharc-ld map

entry 0x8c004

## Memory

BLOCK0   internal normal 0x0092000 .. 0x009201f
BLOCK1   internal normal 0x00b2000 .. 0x00b200f

## Regions (used / size in 16-bit units, free)

IVT      BLOCK0   pm48 0x008c000 .. 0x008c003  used        6 /       12  free        6
CODE     BLOCK0   pm48 0x008c004 .. 0x008c013  used       24 /       48  free       24
DATA     BLOCK1   nw32 0x00b2000 .. 0x00b2007  used        6 /       16  free       10

## Blocks (16-bit units: 3 per 48-bit, 2 per 32-bit word; free = no section or load image)

BLOCK0   size        64 used        30 free        34  = 11 pm48 / 17 nw32 words
    free pm48 0x008c002 .. 0x008c003         6 units  IVT
    free pm48 0x008c00c .. 0x008c013        24 units  CODE
    free nw32 0x009201e .. 0x009201f         4 units  (outside regions)
BLOCK1   size        32 used         6 free        26  = 8 pm48 / 13 nw32 words
    free nw32 0x00b2003 .. 0x00b2007        10 units  DATA
    free nw32 0x00b2008 .. 0x00b200f        16 units  (outside regions)

## Sections

.ivt             pm48 0x008c000 .. 0x008c001       2 words progbits exec region IVT
    0x008c000       2 a.o(.ivt)
.text            pm48 0x008c004 .. 0x008c00b       8 words progbits exec region CODE
    0x008c004       3 a.o(.text)
    0x008c008       4 b.o(.text)
.data            nw32 0x00b2000 .. 0x00b2002       3 words progbits region DATA
    0x00b2000       3 a.o(.data)

## Symbols

0x008c000 g .ivt         __start_ivt
0x008c002 g .ivt         __stop_ivt
0x008c004 g .text        __start_text
0x008c004 g .text        _start
0x008c006 g .text        f
0x008c008 l .text        g
0x008c00c g .text        __stop_text
0x00b2000 g .data        __start_data
0x00b2000 g .data        buf
0x00b2003 g .data        __stop_data

## Section symbols (address, words: = declared size, ~ up to the next symbol)

.ivt pm48 0x008c000
    0x008c000       2 ~ g __start_ivt
    0x008c002       0 ~ g __stop_ivt
.text pm48 0x008c004
    0x008c004       2 ~ g _start
    0x008c004       2 ~ g __start_text
    0x008c006       1 = g f
    0x008c008       4 ~ l g
    0x008c00c       0 ~ g __stop_text
.data nw32 0x00b2000
    0x00b2000       3 = g buf
    0x00b2000       3 ~ g __start_data
    0x00b2003       0 ~ g __stop_data
";

// TRLC-LINKS: REQ-TC-370, REQ-TC-371
/// Every part of the map of a small link, checked by hand: CODE holds a.o's 3 instructions
/// at 0x8C004, then (aligned to 4) b.o's 4 at 0x8C008: `.text` is 8 instructions with the
/// alignment gap, 24 units used and 24 free. Block 0's free whole words: IVT 2 pm48 / 3 nw32,
/// CODE 8 / 12, and the 4 units after CODE (no region) 1 / 2. `_start` and `g` declare no
/// size: they extend to the next symbol (2 words) and to the section end (4 words).
#[test]
fn map_lists_blocks_sections_and_symbols() {
    let m = MemoryMap::parse(MEM).unwrap();
    let out = link(&[obj_a(), obj_b()], &m, &Options::default()).unwrap();
    assert_eq!(out.map, WANT, "got:\n{}", out.map);
}

// TRLC-LINKS: REQ-TC-372
/// The same link writes the same map; another input order another one.
#[test]
fn map_is_deterministic() {
    let m = MemoryMap::parse(MEM).unwrap();
    let maps: Vec<String> = (0..4)
        .map(|_| {
            link(&[obj_a(), obj_b()], &m, &Options::default())
                .unwrap()
                .map
        })
        .collect();
    assert!(maps.iter().all(|x| x == &maps[0]));
    let swapped = link(&[obj_b(), obj_a()], &m, &Options::default()).unwrap();
    assert_ne!(swapped.map, maps[0]);
}

// TRLC-LINKS: REQ-TC-371, REQ-TC-022
/// Overlay load images count as used in their load region and memory.
#[test]
fn map_counts_overlay_load_images() {
    let text = format!(
        "{MEM}memory DDR2 external normal 0x200000 .. 0x2000FF\n\
         region LOAD DDR2 nw32 0x200000 .. 0x2000FF\n\
         overlay DATA LOAD .ov1 .ov2\n"
    );
    let m = MemoryMap::parse(&text).unwrap();
    let o = Object {
        sections: vec![
            filled(data(".ov1", Width::W32), 5),
            filled(data(".ov2", Width::W32), 2),
        ],
        ..Default::default()
    };
    let inp = Input {
        name: "o".into(),
        obj: o,
    };
    let out = link(&[inp], &m, &Options::default()).unwrap();
    let line = |p: &str| {
        out.map
            .lines()
            .find(|l| l.starts_with(p))
            .unwrap()
            .to_string()
    };
    // run area: the larger overlay (5 words = 10 units); load images 5 + 2 words = 14 units
    assert!(
        line("DATA ").ends_with("used       10 /       16  free        6"),
        "{}",
        out.map
    );
    assert!(
        line("LOAD ").contains("used       14 /      512  free      498"),
        "{}",
        out.map
    );
    assert!(
        line("DDR2     size").contains("used        14 free       498"),
        "{}",
        out.map
    );
}
