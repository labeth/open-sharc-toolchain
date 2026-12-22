// ENGMODEL-OWNER-UNIT: FU-TC-LDR
use super::*;

const MEM: &str = include_str!("../../../sharc-ld/mem/adsp21569.mem");

const PROG: &str = "\
.section .ivt
    NOP; JUMP _start; NOP; NOP;
.section .text
.global _start
_start:
    R0 = 0x12345678;
    SYNC;
    DM(buf) = R0;
    IDLE;
.section .data
buf: .word 0xCAFEF00D, 2, 3
.section .bss
z: .space 5
";

// TRLC-LINKS: REQ-TC-093
fn exe() -> Object {
    linked(PROG)
}

// TRLC-LINKS: REQ-TC-093
fn linked(prog: &str) -> Object {
    let opts = sharc_as::Options {
        cpu: sharc_isa::target::Cpu::Adsp2156x,
        ..Default::default()
    };
    let (o, d) = sharc_as::assemble_str("p.s", prog, &opts);
    let o = o.unwrap_or_else(|| panic!("{:?}", d.errors));
    let mem = sharc_ld::memory::MemoryMap::parse(MEM).unwrap();
    let input = sharc_ld::Input {
        name: "p.o".into(),
        obj: o,
    };
    sharc_ld::link(&[input], &mem, &Default::default())
        .unwrap()
        .exe
}

// TRLC-LINKS: REQ-TC-093
/// The example headers of the HWR: Table 40-38 p. 40-47 (direct code execution) and the
/// single-block stream of Table 40-37 p. 40-46.
#[test]
fn hwr_example_headers() {
    let flags = BFLAG_FINAL | BFLAG_FIRST | BFLAG_IGNORE | 6;
    let h = Header::new(flags, (0x2000_0020, 0x10), 0x10);
    assert_eq!(h.code, 0xAD7B_D006);
    assert!(h.checksum_ok());
    let single = Header::new(BFLAG_FINAL | BFLAG_FIRST, (0x0024_0000, 0x100), 0);
    assert_eq!(single.code & 0xFF00_FFFF, 0xAD00_C000);
    assert!(single.checksum_ok());
    let mut bad = single;
    bad.count ^= 4;
    assert!(!bad.checksum_ok());
}

// TRLC-LINKS: REQ-TC-093
/// Byte addresses of the word views (DS-2156x Table 2 p. 8, PRM Table 6-6 p. 6-23).
#[test]
fn byte_addresses_of_the_views() {
    let cases = [
        (Width::W32, 0x9_0000, 0x24_0000),
        (Width::W16, 0x12_0000, 0x24_0000),
        (Width::W64, 0x4_8000, 0x24_0000),
        (Width::W48, 0x9_0000, 0x24_0000),
        (Width::W48, 0x9_7FFF, 0x26_FFFA),
        (Width::W48, 0xC_5554, 0x31_FFF8),
        (Width::W32, 0x0800_0000, 0x2000_0000),
    ];
    for (w, a, b) in cases {
        assert_eq!(byte_address(w, a), Some(b), "{w:?} {a:#x}");
    }
}

// TRLC-LINKS: REQ-TC-093
/// build -> bytes -> walk gives the same blocks, and the memory the blocks load holds every
/// section's words at their byte addresses (48-bit words little-endian, six bytes each).
#[test]
fn stream_round_trip() {
    round_trip(&exe());
}

// TRLC-LINKS: REQ-TC-093, REQ-TC-1529
/// The same with native 40-bit data: words of six bytes, so a section can end, and the
/// zero-filled one after it start, between multiples of 4, while every target and count of the
/// stream is a multiple of 4 (HWR 40-39).
#[test]
fn stream_round_trip_of_40_bit_data() {
    let wide = "\
.section .data40, \"aw\", ep40
x40: .word 0x3FC000001200, 0x40200000AB00, 0x40400000CD00
.section .bss40, \"awb\", ep40
z40: .space 5
.section .pmbss40, \"awb\", pm40
k40: .space 1
.section .text
.global __sharc_imdw_init
__sharc_imdw_init: NOP;
";
    let exe = linked(&format!("{PROG}{wide}"));
    let start = |n: &str| {
        let s = &exe.sections[exe.section_index(n).unwrap()];
        byte_address(s.width, s.addr).unwrap()
    };
    assert_eq!(start(".bss40") % 4, 2);
    round_trip(&exe);
}

// TRLC-LINKS: REQ-TC-093
fn round_trip(exe: &Object) {
    let blocks = build(exe, &RomOptions::default()).unwrap();
    for b in &blocks[1..] {
        assert_eq!((b.header.target % 4, b.header.count % 4), (0, 0));
    }
    let bytes = to_bytes(&blocks);
    assert_eq!(walk(&bytes).unwrap(), blocks);
    let first = blocks[0].header;
    assert!(first.has(BFLAG_FIRST) && first.has(BFLAG_IGNORE));
    assert_eq!((first.target, first.arg as usize), (exe.entry, bytes.len()));
    let mem = loaded(&blocks);
    for s in exe.sections.iter().filter(|s| s.flags.alloc && s.size > 0) {
        let base = byte_address(s.width, s.addr).unwrap();
        let n = u32::try_from(s.width.bytes()).unwrap();
        for k in 0..s.size {
            let v = s.data.get(k as usize).copied().unwrap_or(0);
            let got = (0..n).fold(0u64, |a, i| {
                a | (mem[&(base + n * k + i)] as u64) << (8 * i)
            });
            assert_eq!(got, v, "{} word {k}", s.name);
        }
    }
}

// TRLC-LINKS: REQ-TC-093
#[test]
fn walk_rejects_damage() {
    let bytes = to_bytes(&build(&exe(), &RomOptions::default()).unwrap());
    let mut bad = bytes.clone();
    bad[16 + 8] ^= 4; // the byte count of the second header
    assert!(walk(&bad).is_err());
    let mut unsigned = bytes.clone();
    unsigned[3] = 0xAC;
    assert!(walk(&unsigned).is_err());
    assert!(walk(&bytes[..bytes.len() - 4]).is_err());
}
