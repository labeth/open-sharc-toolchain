// ENGMODEL-OWNER-UNIT: FU-TC-ISA
use super::*;
use crate::insn::size_mask;
use crate::insn::{Form, FormId};
use crate::Cond;

/// Small deterministic PRNG (xorshift64*).
struct Rng(u64);
impl Rng {
    // TRLC-LINKS: REQ-TC-091
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
}

// TRLC-LINKS: REQ-TC-091
/// A word from (msb, lsb, value) fields (values are masked to their field).
const fn word(fields: &[(u8, u8, u64)]) -> u64 {
    let mut w = 0;
    let mut k = 0;
    while k < fields.len() {
        let (hi, lo, v) = fields[k];
        w |= (v & ((1 << (hi - lo + 1)) - 1)) << lo;
        k += 1;
    }
    w
}

// TRLC-LINKS: REQ-TC-091
fn dis(w: u64, sp: Space) -> String {
    decode(w, sp, Cpu::Adsp2156x)
        .unwrap_or_else(|e| panic!("{w:012X}: {e:?}"))
        .to_string()
}

/// The IF condition code of "always" (PGR table 10-1).
const T: u64 = 31;

/// Encodings built from the PRM opcode drawings, with the PRM example syntax.
const PRM_CASES: &[(u64, Space, &str)] = &[
    // SYNC (PRM 17-20 figure 17-13)
    (0x0040_0000_0000, Space::Isa, "SYNC"),
    // EMUIDLE (PRM 17-13 figure 17-7); IDLE unchanged
    (0x00C0_0000_0000, Space::Isa, "EMUIDLE"),
    (0x0080_0000_0000, Space::Isa, "IDLE"),
    // R3 = DM(I0, M4) (SWSE, EX): type 3d (PRM 14-23 example without its compute,
    // figure 14-9)
    (
        word(&[
            (47, 45, 2),
            (44, 44, 1),
            (40, 38, 4),
            (37, 33, T),
            (30, 30, 1),
            (29, 23, 3),
            (22, 19, 6),
            (18, 18, 1),
            (16, 16, 1),
        ]),
        Space::Isa,
        "R3 = DM(I0, M4) (SWSE, EX)",
    ),
    // DM(M1, I2) = USTAT1 (LW, EX): 3d WACCESS (PRM 14-25)
    (
        word(&[
            (47, 45, 2),
            (43, 41, 2),
            (40, 38, 1),
            (37, 33, T),
            (31, 31, 1),
            (30, 30, 1),
            (29, 23, 0x70),
            (22, 19, 6),
            (18, 18, 1),
            (17, 17, 1),
        ]),
        Space::Isa,
        "DM(M1, I2) = USTAT1 (LW, EX)",
    ),
    // R2 = DM(0x12456) (BW): type 14d (PRM 16-5 example, figure 16-2)
    (
        word(&[(47, 41, 0x0D), (35, 32, 2), (31, 0, 0x12456)]),
        Space::Isa,
        "R2 = DM(0x12456) (BW)",
    ),
    // DM(0x100) = R12 (EX): 14d (PRM 16-5 example with DM: the type is DM only)
    (
        word(&[
            (47, 41, 0x0D),
            (40, 40, 1),
            (39, 39, 1),
            (37, 37, 1),
            (35, 32, 12),
            (31, 0, 0x100),
        ]),
        Space::Isa,
        "DM(0x100) = R12 (EX)",
    ),
    // R3 = DM(I0, 2) (SWSE): type 4d (PRM 14-33 example without its compute)
    (
        word(&[
            (47, 44, 6),
            (38, 38, 1),
            (37, 33, T),
            (32, 27, 2),
            (26, 23, 3),
            (22, 19, 6),
            (18, 18, 1),
            (16, 16, 1),
        ]),
        Space::Isa,
        "R3 = DM(I0, 2) (SWSE)",
    ),
    // I0 = B2W(I2), IF AV B4 = W2B(B1), R1 = R2 - R3, I0 = B2W(I0): type 7d (PRM 14-51)
    (
        word(&[
            (47, 39, 9),
            (37, 33, T),
            (32, 30, 2),
            (26, 24, 2),
            (23, 23, 1),
        ]),
        Space::Isa,
        "I0 = B2W(I2)",
    ),
    (
        word(&[
            (47, 39, 9),
            (37, 33, 4),
            (32, 30, 1),
            (28, 28, 1),
            (27, 27, 1),
            (26, 24, 5),
            (23, 23, 1),
        ]),
        Space::Isa,
        "IF AV B4 = W2B(B1)",
    ),
    (
        word(&[(47, 39, 9), (37, 33, T), (23, 23, 1), (22, 0, 0x02123)]),
        Space::Isa,
        "R1 = R2 - R3, I0 = B2W(I0)",
    ),
    // I3 = MODIFY(I2, 0x123) (SW), MODIFY(I9, 1) (NW): type 19a (PRM 17-5)
    (
        word(&[(47, 40, 0x15), (37, 35, 1), (34, 32, 2), (31, 0, 0x123)]),
        Space::Isa,
        "I3 = MODIFY(I2, 291) (SW)",
    ),
    (
        word(&[
            (47, 40, 0x15),
            (39, 39, 1),
            (38, 38, 1),
            (34, 32, 1),
            (31, 0, 1),
        ]),
        Space::Isa,
        "MODIFY(I9, 1) (NW)",
    ),
    // F5:4 = F1:0 + F3:2 in type 2a (PRM 3-25 example; opcode table 18-6)
    (
        word(&[(47, 40, 1), (37, 33, T), (22, 0, 0x11402)]),
        Space::Isa,
        "F5:4 = F1:0 + F3:2",
    ),
    // F7:6 = F3:2 * F5:4 with a move (type 3a; table 18-8)
    (
        word(&[
            (47, 45, 2),
            (44, 44, 1),
            (37, 33, T),
            (29, 23, 8),
            (22, 0, 0x131624),
        ]),
        Space::Isa,
        "F7:6 = F3:2 * F5:4, R8 = DM(I0, M0)",
    ),
    // MODE1STK replaces LIRPTL (PRM 27-14): MODE1STK = 0x0 (type 17)
    (0x0F7D_0000_0000, Space::Isa, "MODE1STK = 0x0"),
];

// TRLC-LINKS: REQ-TC-091
/// Encodings built from the PRM opcode drawings, against the PRM example syntax.
#[test]
fn prm_drawings() {
    assert_eq!(T, Cond::TRUE.0 as u64);
    for &(w, sp, want) in PRM_CASES {
        let i = decode(w, sp, Cpu::Adsp2156x).unwrap_or_else(|e| panic!("{want}: {e:?}"));
        assert_eq!(i.to_string(), want, "{w:012X}");
        assert_eq!(i.encode(), Ok(w & size_mask(i.size())), "{want}");
    }
}

// TRLC-LINKS: REQ-TC-091
/// VISA sub-word forms 3b and 4b (PRM 14-18..14-20, 14-31..14-32).
#[test]
fn visa_sub_word_forms() {
    let t = Cond::TRUE.0 as u64;
    // R1 = DM(I2, M3) (BWSE): 3b, (l, x, w) = (0, 1, 0)
    let w3 = word(&[
        (47, 45, 2),
        (44, 44, 1),
        (43, 41, 2),
        (40, 38, 3),
        (37, 33, t),
        (29, 23, 1),
        (22, 18, 0xF),
        (16, 16, 1),
    ]);
    assert_eq!(dis(w3, Space::Visa), "R1 = DM(I2, M3) (BWSE)");
    assert_eq!(decode(w3, Space::Visa, Cpu::Adsp2156x).unwrap().size(), 2);
    // the plain 3b and the (LW) 3b are unchanged
    let plain = word(&[
        (47, 45, 2),
        (44, 44, 1),
        (37, 33, t),
        (29, 23, 1),
        (22, 16, 0x3F),
    ]);
    assert_eq!(dis(plain, Space::Visa), "R1 = DM(I0, M0)");
    // a 3b store cannot sign-extend; (x, w) = (0, 1) is not drawn
    let st = w3 | 1 << 31;
    assert!(decode(st, Space::Visa, Cpu::Adsp2156x).is_err());
    assert!(decode(w3 ^ 3 << 16, Space::Visa, Cpu::Adsp2156x).is_err());
    // DM(I1, -1) = R5 (SW): 4b, (l, x, w) = (1, 0, 0)
    let w4 = word(&[
        (47, 44, 6),
        (43, 41, 1),
        (39, 39, 1),
        (38, 38, 1),
        (37, 33, t),
        (32, 27, 0x3F),
        (26, 23, 5),
        (22, 19, 7),
        (18, 18, 1),
    ]);
    assert_eq!(dis(w4, Space::Visa), "DM(I1, -1) = R5 (SW)");
    // on the 2146x the same VISA words are 48-bit forms with an undefined compute
    let old = crate::insn::decode(w3, Space::Visa).unwrap();
    assert_eq!(old.size(), 3);
    assert!(matches!(old.op, Op::Compute(Compute::Invalid(_))));
}

// TRLC-LINKS: REQ-TC-091
/// Every word the 2146x decodes decodes the same on SHARC+, except where SHARC+ uses space the
/// 2146x leaves undefined or reserved: an undefined compute field (new forms, 64-bit
/// operations), reserved bits of types 7a (7d) and 22a (EMUIDLE), the 2146x EMUIDLE
/// encoding (SYNC), and DO loop ends beyond 23 bits (bit 23 is the loop mode, PRM 15-23).
#[test]
fn superset_of_2146x() {
    let mut r = Rng(0x2156_0000_0001);
    let words = (0..400_000u64).map(|n| steered(r.next(), n));
    for (w, sp) in words.flat_map(|w| [(w, Space::Isa), (w, Space::Visa)]) {
        let Ok(old) = crate::insn::decode(w, sp) else {
            continue;
        };
        let new = decode(w, sp, Cpu::Adsp2156x);
        let same = new.is_ok_and(|t| t.insn == old && t.ext == Ext::default());
        assert!(
            same || reused(&old),
            "{w:012X} {sp:?}: {old} became {new:?}"
        );
    }
}

// TRLC-LINKS: REQ-TC-091
/// Every other word steered to the fixed bits of a form.
fn steered(x: u64, n: u64) -> u64 {
    let f = &FORMS[(n / 2) as usize % FORMS.len()];
    let w = x & 0xFFFF_FFFF_FFFF;
    if n.is_multiple_of(2) {
        (w & !(f.mask | f.visa_zero)) | f.value
    } else {
        w
    }
}

// TRLC-LINKS: REQ-TC-091
/// A 2146x instruction in space SHARC+ reuses: an undefined compute field, the 2146x EMUIDLE
/// (SYNC), reserved bits of type 22a (EMUIDLE) or 7a (7d), or bit 23 of a DO (the mode).
fn reused(old: &Insn) -> bool {
    let reserved = |bits: u64| old.reserved & bits != 0;
    let undefined_compute = matches!(old.op, Op::Compute(Compute::Invalid(_)));
    let emuidle = old.form == FormId::T22aEmu;
    let idle_bit = old.form == FormId::T22aIdle && reserved(1 << 38);
    let t7a_bits = old.form == FormId::T7a && reserved(1 << 39 | 1 << 23);
    // bit 23 set: a negative 24-bit offset, or one of 2^22 or more
    let do_mode = matches!(old.kind, Kind::Do { rel, .. } if !(0..(1 << 22)).contains(&rel));
    [undefined_compute, emuidle, idle_bit, t7a_bits, do_mode].contains(&true)
}

// TRLC-LINKS: REQ-TC-091
/// SHARC+ decode and encode are inverse, and at most one form decodes a word.
#[test]
fn round_trip_sharc_plus() {
    let plus: Vec<_> = FORMS
        .iter()
        .filter(|f| !f.cores.has(Cores::C214XX))
        .collect();
    let mut r = Rng(77);
    let mut per_form = std::collections::HashMap::new();
    // half the words steered to a SHARC+ form, a quarter to any form
    let words = (0..1_000_000u64).map(|n| match n % 4 {
        0 => steer(r.next(), plus[(n / 4) as usize % plus.len()]),
        2 => steer(r.next(), &FORMS[(n / 4) as usize % FORMS.len()]),
        _ => r.next() & 0xFFFF_FFFF_FFFF,
    });
    for (w, sp) in words.flat_map(|w| [(w, Space::Isa), (w, Space::Visa)]) {
        let Ok(t) = decode(w, sp, Cpu::Adsp2156x) else {
            continue;
        };
        let back = t.encode();
        assert_eq!(back, Ok(w & size_mask(t.size())), "{w:012x} {sp:?} {t:?}");
        *per_form.entry(t.insn.form).or_insert(0) += 1;
    }
    for f in plus {
        let n = per_form.get(&f.id).copied().unwrap_or(0);
        assert!(n > 20, "{:?} rarely decoded", f.id);
    }
}

// TRLC-LINKS: REQ-TC-091
fn steer(x: u64, f: &Form) -> u64 {
    ((x & !(f.mask | f.visa_zero)) | f.value) & 0xFFFF_FFFF_FFFF
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn forms_of_each_core() {
    // SHARC+ forms do not exist on the 2146x, and the 2146x EMUIDLE word is SYNC on SHARC+
    let sync = TInsn {
        cpu: Cpu::Adsp2146x,
        ..decode(0x0040_0000_0000, Space::Isa, Cpu::Adsp2156x).unwrap()
    };
    assert!(sync.encode().is_err());
    let old = decode(0x0040_0000_0000, Space::Isa, Cpu::Adsp2146x).unwrap();
    assert_eq!(old.to_string(), "EMUIDLE");
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn cpu_names() {
    let names = [
        ("ADSP-21569", Some(Cpu::Adsp2156x)),
        ("adsp-21469", Some(Cpu::Adsp2146x)),
        ("adsp-21160", None),
    ];
    for (n, want) in names {
        assert_eq!(Cpu::parse(n), want, "{n}");
    }
    assert_eq!(Cpu::default(), Cpu::Adsp2146x);
    assert_eq!(Cpu::from_elf_flags(0x0000_0002), Some(Cpu::Adsp2156x));
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-131
/// SHARC+ DO UNTIL: bit 23 is the loop mode `(F)` and the offset has 23 bits (PRM 15-23..15-25);
/// on the 2146x the same bit is the sign of a 24-bit offset.
#[test]
fn do_loop_mode_bit() {
    let e2 = 0x0C00_1400_0005u64; // LCNTR = 20, DO (PC, 5) UNTIL LCE
    let f1 = e2 | 1 << 23;
    let t = decode(f1, Space::Isa, Cpu::Adsp2156x).unwrap();
    assert_eq!(t.ext.op, PlusOp::F1Loop);
    assert_eq!(t.insn.loop_end(0x100), Some(0x105));
    assert_eq!(t.to_string(), "LCNTR = 20, DO (PC, 5) UNTIL LCE (F)");
    assert_eq!(t.encode(), Ok(f1));
    let t = decode(e2, Space::Isa, Cpu::Adsp2156x).unwrap();
    assert_eq!((t.ext.op, t.encode()), (PlusOp::None, Ok(e2)));
    // the same word on the 2146x: a negative 24-bit offset
    let old = decode(f1, Space::Isa, Cpu::Adsp2146x).unwrap();
    assert_eq!(old.ext.op, PlusOp::None);
    assert!(matches!(old.insn.kind, Kind::Do { rel, .. } if rel < 0));
    // a backward SHARC+ loop end: two's complement in 23 bits, mode bit clear
    let mut back = decode(e2, Space::Isa, Cpu::Adsp2156x).unwrap();
    back.insn.kind = Kind::Do {
        count: Some(crate::insn::LoopCount::Imm(20)),
        term: Cond::LCE,
        rel: -3,
    };
    let w = back.encode().unwrap();
    assert_eq!((w >> 23) & 1, 0, "{w:012x}");
    assert_eq!(decode(w, Space::Isa, Cpu::Adsp2156x), Ok(back));
    // the 23-bit range, and (F) on other instructions or the 2146x
    back.insn.kind = Kind::Do {
        count: None,
        term: Cond::LCE,
        rel: 1 << 22,
    };
    assert!(back.encode().is_err());
    let mut nop = decode(0, Space::Isa, Cpu::Adsp2156x).unwrap();
    nop.ext.op = PlusOp::F1Loop;
    assert!(nop.encode().is_err());
    let mut t = decode(f1, Space::Isa, Cpu::Adsp2156x).unwrap();
    t.cpu = Cpu::Adsp2146x;
    assert!(t.encode().is_err());
}
