// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! The interface the simulator's SHARC core (open-sharc-sim crates/sharc, `exec.rs`) uses: it
//! decodes every fetched frame with `decode(word, Space::Isa | Space::Visa)`, advances the PC by
//! `Insn::size()` in short-word space, matches on `Insn` fields, and prints with `Display`
//! (trace, sharc-dis). Encodings from the loader manual (VisualDSP++ 4.5, listing 5-3) and the
//! PGR rev 2.4 ch. 10 drawings.
use sharc_isa::{decode, Space};

// TRLC-LINKS: REQ-TC-003
#[test]
fn simulator_decode_size_and_display() {
    // (MSB-aligned frame, space, parcels, text)
    let cases: &[(u64, Space, u8, &str)] = &[
        // FINAL_INIT patch, RTI and PM(0,I8)=PX of the boot kernel (loader manual 5-30..5-32)
        (
            0x3973_2D80_2000,
            Space::Isa,
            3,
            "R0 = R0 - R0, DM(I4, M5) = R9, PM(I12, M13) = R11",
        ),
        (0x0B3E_0000_0000, Space::Isa, 3, "RTI"),
        (0xB16B_0000_0000, Space::Isa, 3, "PM(0, I8) = PX"),
        // the same 48-bit forms in short-word space keep 3 parcels
        (0x0B3E_0000_0000, Space::Visa, 3, "RTI"),
        // VISA 16-bit forms (PGR 10-6 type 2c, 10-26 type 21c, 10-29 type 25c)
        (0xC023_0000_0000, Space::Visa, 1, "R2 = R2 + R3"),
        (0x0001_0000_0000, Space::Visa, 1, "NOP"),
        (0x1901_0000_0000, Space::Visa, 1, "RFRAME"),
    ];
    for &(w, sp, size, text) in cases {
        let i = decode(w, sp).unwrap_or_else(|e| panic!("{w:012X} {sp:?}: {e:?}"));
        assert_eq!(i.size(), size, "{w:012X} {sp:?}");
        let norm = |s: &str| {
            s.split_whitespace()
                .collect::<String>()
                .to_ascii_uppercase()
        };
        assert_eq!(norm(&i.to_string()), norm(text), "{w:012X} {sp:?}");
        // the tables are bidirectional: what the simulator executes is what the assembler emits
        assert_eq!(
            i.encode().unwrap() >> (48 - 16 * size as u32),
            w >> (48 - 16 * size as u32)
        );
    }
}
