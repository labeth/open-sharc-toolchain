// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `-mcpu=`: the default and `adsp-2146x` give the same code; `adsp-2156x` compiles (the 2146x
//! instruction selection, scheduled with the SHARC+ timing model), marks its objects as SHARC+
//! and links with the SHARC+ run-time library on the ADSP-21569 memory map.

use sharc_cc::driver::{assemble, link, parse_args, to_asm};
use sharc_obj::Object;

const SRC: &str = "float a[64], b[64];\nfloat dot(void) { float s = 0; for (int i = 0; i < 64; i++) s += a[i] * b[i]; return s; }\n";

// TRLC-LINKS: REQ-TC-090
#[test]
fn mcpu_targets() {
    let def = parse_args(&[]).unwrap();
    let old = parse_args(&["-mcpu=adsp-21469".into()]).unwrap();
    let plus = parse_args(&["-mcpu=adsp-2156x".into()]).unwrap();
    assert!(parse_args(&["-mcpu=adsp-21160".into()]).is_err());
    let a = to_asm(SRC, "t.c", &def).unwrap();
    assert_eq!(a, to_asm(SRC, "t.c", &old).unwrap());
    let p = to_asm(SRC, "t.c", &plus).unwrap();
    let o = assemble(&p, "t.s", &plus).unwrap();
    assert_eq!(o.flags & 0xFF, sharc_obj::EF_SHARC_PLUS);
    assert_eq!(
        assemble(&a, "t.s", &def).unwrap().flags & 0xFF,
        sharc_obj::EF_SHARC_2146X
    );
    // a 2146x object does not link with the SHARC+ run-time library (ELF e_flags family)
    let old_obj = assemble(&a, "t.s", &def).unwrap();
    assert!(link(vec![("t.o".into(), old_obj)], &plus).is_err());
}

const PROG: &str =
    "double d = 1.5;\nint main(void) { return (int)(d * 2.0) + (int)__builtin_sqrtf(4.0f); }\n";

fn sym(exe: &Object, name: &str) -> u32 {
    exe.symbols.iter().find(|s| s.name == name).unwrap().value
}

// TRLC-LINKS: REQ-TC-092
/// A C program links for SHARC+ without -nostdlib -T: IVT at the start of L1 block 0, code
/// after it, data in block 1, the stack in block 3 below the I-cache (mem/adsp21569.mem).
#[test]
fn sharc_plus_program_links() {
    let plus = parse_args(&["-mcpu=adsp-2156x".into(), "-fdouble64".into()]).unwrap();
    let asm = to_asm(PROG, "p.c", &plus).unwrap();
    let obj = assemble(&asm, "p.s", &plus).unwrap();
    let exe = link(vec![("p.o".into(), obj)], &plus).unwrap().exe;
    assert_eq!(exe.flags & 0xFF, sharc_obj::EF_SHARC_PLUS);
    let ivt = exe.sections.iter().find(|s| s.name == ".ivt").unwrap();
    assert_eq!((ivt.addr, ivt.size), (0x9_0000, 0x80));
    let start = sym(&exe, "_start");
    assert!((0x9_0080..0x9_8000).contains(&start), "{start:#x}");
    assert_eq!(exe.entry, start);
    // the native double helpers come from dp.s, the others from softdouble.c
    for s in ["__sharc_dmul", "__sharc_d2i", "_sharc_sec_dispatch"] {
        assert!((0x9_0080..0x9_8000).contains(&sym(&exe, s)), "{s}");
    }
    // one past the stack region, just below the I-cache area
    assert_eq!(sym(&exe, "__stack_end"), 0xE_7000);
}

// TRLC-LINKS: REQ-TC-092
/// The SHARC+ run-time sources assemble for -mcpu=adsp-2156x, and dp.s computes with the
/// 64-bit operations (PRM Table 3-13) rather than calls.
#[test]
fn sharc_plus_runtime_sources() {
    let plus = parse_args(&["-mcpu=adsp-2156x".into()]).unwrap();
    let crt0 = assemble(libsharc_rt::CRT0_PLUS_S, "crt0.s", &plus).unwrap();
    let ivt = crt0.sections.iter().find(|s| s.name == ".ivt").unwrap();
    assert_eq!(
        ivt.size,
        32 * 4,
        "32 vectors of 4 instructions (PRM Table 4-46)"
    );
    let dp = assemble(libsharc_rt::DP_PLUS_S, "dp.s", &plus).unwrap();
    let text = dp.sections.iter().find(|s| s.name == ".text").unwrap();
    let cpu = sharc_isa::target::Cpu::Adsp2156x;
    let lines: Vec<String> = text
        .data
        .iter()
        .map(|&w| {
            sharc_isa::target::decode(w, sharc_isa::Space::Isa, cpu)
                .unwrap()
                .to_string()
        })
        .collect();
    for want in [
        "F1:0 = F5:4 + F1:0",
        "F1:0 = F5:4 - F1:0",
        "F1:0 = F5:4 * F1:0",
        "F1:0 = CVT F4",
        "F0 = CVT F5:4",
        "F1:0 = FLOAT R4",
        "R0 = TRUNC F5:4",
    ] {
        assert!(lines.iter().any(|l| l == want), "{want} not in {lines:?}");
    }
}
