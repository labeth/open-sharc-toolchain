// ENGMODEL-OWNER-UNIT: FU-TC-AS
use super::*;
use crate::lex::tokenize;
use sharc_isa::decode;
use sharc_isa::insn::{size_mask, Cores, Form};

// TRLC-LINKS: REQ-TC-010
/// The forms of the ADSP-2146x (the SHARC+ ones: tests/sharc_plus.rs).
fn forms_2146x() -> Vec<&'static Form> {
    FORMS
        .iter()
        .filter(|f| f.cores.has(Cores::C214XX))
        .collect()
}

struct NoSyms;
impl Env for NoSyms {
    // TRLC-LINKS: REQ-TC-010
    fn lookup(&self, _: &str) -> Option<Val> {
        None
    }
}

// TRLC-LINKS: REQ-TC-010
fn asm(s: &str) -> R<u64> {
    let cx = Ctx::isa(&NoSyms, (0, 0), false);
    assemble(&tokenize(s)?, &cx).map(|a| a.word)
}

// TRLC-LINKS: REQ-TC-010
/// Encodings printed in the manuals (loader manual listing 5-3, PGR ch. 10 examples).
#[test]
fn manual_encodings() {
    let cases: &[(&str, u64)] = &[
        (
            "R0 = R0 - R0, DM(I4, M5) = R9, PM(I12, M13) = R11",
            0x39732D802000,
        ),
        ("r0=r0-r0, dm(i4,m5)=r9, pm(i12,m13)=r11", 0x39732D802000),
        ("RTI", 0x0B3E00000000),
        ("PM(0, I8) = PX", 0xB16B00000000),
        ("JUMP 0x8C034", 0x063E0008C034),
        ("CALL 0x8C091 (DB)", 0x06BE0408C091),
        ("JUMP (PC, -1)", 0x073E00FFFFFF),
        ("IMASK = 0", 0x0F7B00000000),
        ("R11 = DM(0x30024)", 0x100B00030024),
        ("BIT SET MODE1 0x1000", 0x140200001000),
        ("LCNTR = 16, DO (PC, 1) UNTIL LCE", 0x0C0010000001),
        ("DO (PC, -127) UNTIL EQ", 0x0E0000FFFF81),
        ("R2 = LSHIFT R2 BY -1", 0x023E7800FF22),
        ("FLUSH CACHE", 0x170200000000),
        ("CJUMP 0x12345 (DB)", 0x180400012345),
        ("RFRAME", 0x190000000000),
    ];
    for &(s, w) in cases {
        assert_eq!(asm(s), Ok(w), "{s}");
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
#[test]
fn errors() {
    for s in [
        "R0 = R1 +",
        "FOO",
        "R0 = DM(I8, M0)", // DM with DAG2 registers
        "JUMP (PC, 0x1000000)",
        "LCNTR = 70000, DO (PC, 1) UNTIL LCE",
        "R0 = R4 * R1 (SSFR), R8 = R8 + R12", // multifunction ranges
    ] {
        assert!(asm(s).is_err(), "{s}");
    }
}

struct Rng(u64);
impl Rng {
    // TRLC-LINKS: REQ-TC-002, REQ-TC-010
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
}

// TRLC-LINKS: REQ-TC-002, REQ-TC-010
/// The text of a decoded instruction, unless it is a placeholder the assembler does not take.
fn round_trip_text(i: &Insn) -> Option<String> {
    let t = i.to_string();
    let placeholder = t.contains(".COMPUTE") || t.contains(".SHIFTIMM");
    (!placeholder && !t.contains("UREG_")).then_some(t)
}

/// Round-trip results: instructions tested per form and the failures.
#[derive(Default)]
struct Tally {
    per_form: std::collections::HashMap<sharc_isa::FormId, u32>,
    failures: Vec<String>,
}

impl Tally {
    // TRLC-LINKS: REQ-TC-002, REQ-TC-010
    fn pass(&mut self, i: &Insn) {
        *self.per_form.entry(i.form).or_insert(0u32) += 1;
    }

    // TRLC-LINKS: REQ-TC-002, REQ-TC-010
    /// No failures (`show` of them shown), and every form but `skip` tested more than `min`.
    fn check(mut self, show: usize, (skip, min): (Spaces, u32)) {
        self.failures.sort();
        self.failures.dedup();
        assert!(
            self.failures.is_empty(),
            "{} failures, e.g.\n{}",
            self.failures.len(),
            self.failures[..self.failures.len().min(show)].join("\n")
        );
        for f in forms_2146x().iter().filter(|f| f.spaces != skip) {
            assert!(
                self.per_form.get(&f.id).copied().unwrap_or(0) > min,
                "{:?} rarely tested",
                f.id
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-002, REQ-TC-010
/// One ISA word: its disassembly assembles back to the same text.
fn isa_round_trip(w: u64, tally: &mut Tally) {
    let Ok(i) = decode(w, Space::Isa) else {
        return;
    };
    let Some(t) = round_trip_text(&i) else {
        return;
    };
    match asm(&t) {
        Ok(a) => {
            let back = decode(a, Space::Isa).unwrap().to_string();
            if back != t {
                tally
                    .failures
                    .push(format!("{w:012X} '{t}' -> {a:012X} '{back}'"));
            }
            tally.pass(&i);
        }
        Err(e) => tally.failures.push(format!("{w:012X} '{t}': {e}")),
    }
}

// TRLC-LINKS: REQ-TC-002, REQ-TC-010
/// Every decodable ISA word: its disassembly assembles to an instruction that disassembles to
/// the same text, per form (random words steered to every form).
#[test]
fn disassembly_round_trip() {
    let forms = forms_2146x();
    let mut r = Rng(0x1234_5678_9ABC_DEF1);
    let mut tally = Tally::default();
    for n in 0..300_000u64 {
        let w = r.next() & size_mask(3);
        let f = forms[n as usize % forms.len()];
        if f.spaces != Spaces::VisaOnly {
            isa_round_trip((w & !f.mask) | f.value, &mut tally);
        }
    }
    tally.check(40, (Spaces::VisaOnly, 20));
}

// TRLC-LINKS: REQ-TC-010
#[test]
fn simd_condition_notation() {
    assert_eq!(asm("IF PEx EQ R0 = R1 + R2"), asm("IF EQ R0 = R1 + R2"));
    assert_eq!(
        asm("IF (PEx AND PEy NOT AC) JUMP (PC, 4) (DB)"),
        asm("IF NOT AC JUMP (PC, 4) (DB)")
    );
    assert!(asm("IF PEy EQ R0 = R1 + R2")
        .unwrap_err()
        .contains("implied"));
    assert!(asm("IF (PEx AND PEy EQ JUMP (PC, 4)").is_err());
}

// TRLC-LINKS: REQ-TC-002, REQ-TC-010
fn asm_visa(s: &str, long_only: bool) -> R<(u64, u8)> {
    let cx = Ctx {
        space: Space::Visa,
        long_only,
        ..Ctx::isa(&NoSyms, (0, 0), false)
    };
    assemble(&tokenize(s)?, &cx).map(|a| (a.word, a.size))
}

// TRLC-LINKS: REQ-TC-002, REQ-TC-010
/// One VISA word: its disassembly assembles to the same text in no more parcels.
fn visa_round_trip(w: u64, tally: &mut Tally) {
    let Ok(i) = decode(w, Space::Visa) else {
        return;
    };
    let Some(t) = round_trip_text(&i) else {
        return;
    };
    match asm_visa(&t, false) {
        Ok((a, sz)) => {
            let back = decode(a, Space::Visa).unwrap();
            let same = back.to_string() == t && back.size() == sz;
            if !same || sz > i.size() {
                tally.failures.push(format!(
                    "{w:012X} '{t}' ({}) -> {a:012X} '{back}' ({sz})",
                    i.size()
                ));
            }
            tally.pass(&i);
        }
        Err(e) => tally.failures.push(format!("{w:012X} '{t}': {e}")),
    }
}

// TRLC-LINKS: REQ-TC-002, REQ-TC-010
/// VISA: every decodable short-word-space word (steered to every form) disassembles to text
/// that assembles to an instruction with the same text and no more parcels.
#[test]
fn visa_disassembly_round_trip_and_shortest_form() {
    let forms = forms_2146x();
    let mut r = Rng(0x0BAD_5EED_1234_0001);
    let mut tally = Tally::default();
    for n in 0..200_000u64 {
        let f = forms[n as usize % forms.len()];
        if f.spaces == Spaces::IsaOnly {
            continue;
        }
        let w = ((r.next() & size_mask(f.size)) & !(f.mask | f.visa_zero)) | f.value;
        visa_round_trip(w, &mut tally);
    }
    tally.check(30, (Spaces::IsaOnly, 10));
}

// TRLC-LINKS: REQ-TC-010
#[test]
fn visa_sizes_and_long_option() {
    assert_eq!(
        asm_visa("R2 = R2 + R3", false).unwrap(),
        (0xC02300000000, 1)
    );
    let sizes = [
        ("NOP", false, 1),
        ("RTS", false, 1),
        ("R0 = 5", false, 2), // type 17b <data16>
        ("R0 = 0x12345", false, 3),
        ("R2 = R2 + R3", true, 3),
        ("NOP", true, 3),
    ];
    for (s, long, size) in sizes {
        assert_eq!(asm_visa(s, long).unwrap().1, size, "{s} {long}");
    }
}

// TRLC-LINKS: REQ-TC-010
#[test]
fn float_immediates() {
    assert_eq!(asm("F11 = 0.5"), asm("R11 = 0x3F000000"));
    assert_eq!(asm("F0 = -2.5"), asm("R0 = 0xC0200000"));
    assert_eq!(
        asm("F1 = 1e-3"),
        asm(&format!("R1 = {:#x}", 1e-3f32.to_bits()))
    );
    assert!(asm("R2 = FDEP R1 BY 3:8").is_ok()); // bit:len is not a float
}
