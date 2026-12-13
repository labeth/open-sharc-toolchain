// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! SHARC+ assembly (`-mcpu=adsp-2156x`): the disassembly of every SHARC+ instruction assembles
//! back to the same instruction, the PRM example syntax assembles, and the SHARC+ syntax is
//! rejected for the ADSP-2146x.

use sharc_as::{assemble_str, Options};
use sharc_isa::dp::DP_OPS;
use sharc_isa::insn::{Cores, Form, F, FORMS};
use sharc_isa::target::{decode, Cpu, TInsn};
use sharc_isa::Space;

fn plus() -> Options {
    Options {
        cpu: Cpu::Adsp2156x,
        ..Default::default()
    }
}

/// Assemble one instruction; the word (MSB-aligned 48-bit frame) or the errors.
fn one(text: &str, visa: bool, o: &Options) -> Result<u64, Vec<String>> {
    let sec = if visa {
        ".section .vtext, \"ax\", visa"
    } else {
        ".section .text"
    };
    let (obj, d) = assemble_str("t.s", &format!("{sec}\n{text};\n"), o);
    let obj = obj.ok_or(d.errors)?;
    let s = &obj.sections[obj
        .section_index(if visa { ".vtext" } else { ".text" })
        .unwrap()];
    Ok(if visa {
        s.data
            .iter()
            .enumerate()
            .fold(0, |w, (k, p)| w | p << (32 - 16 * k as u32))
    } else {
        s.data[0]
    })
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
}

fn is_plus(t: &TInsn) -> bool {
    !t.insn.form().cores.has(Cores::C214XX) || t.dp().is_some()
}

/// A random word in a SHARC+ form (`n` even) or with a 64-bit operation in the compute field
/// of a form that has one (`n` odd).
fn sample(x: u64, n: u64) -> u64 {
    let comp = |f: &&Form| f.fields.iter().any(|e| e.0 == F::Comp);
    let plus: Vec<&Form> = FORMS
        .iter()
        .filter(|f| !f.cores.has(Cores::C214XX))
        .collect();
    let with_comp: Vec<&Form> = FORMS.iter().filter(comp).collect();
    let k = (n / 2) as usize;
    let (f, dp) = match n % 2 {
        0 => (plus[k % plus.len()], false),
        _ => (with_comp[k % with_comp.len()], true),
    };
    let w = (x & !(f.mask | f.visa_zero) | f.value) & 0xFFFF_FFFF_FFFF;
    if dp {
        with_dp(w, f, x)
    } else {
        w
    }
}

/// `w` (of form `f`) with a 64-bit operation in its compute: `DP_OPS[x >> 50]`, even register
/// fields from `x`.
fn with_dp(w: u64, f: &Form, x: u64) -> u64 {
    let (cu, code, ..) = DP_OPS[(x >> 50) as usize % DP_OPS.len()];
    let c = (cu as u64) << 20 | (code as u64) << 12 | (x >> 20 & 0xEEE);
    let e = f.fields.iter().find(|e| e.0 == F::Comp).unwrap();
    let m = ((1u64 << (e.1 - e.2 + 1)) - 1) << e.2;
    (w & !m) | (c << e.2 & m)
}

/// The SHARC+ instruction of `w` in `sp` that has assembly syntax, and its text.
fn plus_text(w: u64, sp: Space) -> Option<(TInsn, String)> {
    let t = decode(w, sp, Cpu::Adsp2156x).ok()?;
    let text = t.to_string();
    // undefined compute fields and register codes have no syntax; loops need their end
    let no_syntax = [".COMPUTE", ".SHIFTIMM", "UREG_", " DO "];
    let skip = !is_plus(&t) || no_syntax.iter().any(|s| text.contains(s));
    (!skip).then_some((t, text))
}

/// Assemble the text of `t` and compare: the same text (fields an operation does not use are
/// not in it) and, at the same size, the same form and SHARC+ parts. False: refused by an
/// assembler restriction (rules R1-R9, same-DAG loads), which is not an encoding question.
fn reassembles(t: &TInsn, text: &str, sp: Space) -> bool {
    let got = match one(text, sp == Space::Visa, &plus()) {
        Ok(g) => g,
        Err(e) if e.iter().any(|m| m.contains("DAG") || m.contains("(R")) => return false,
        Err(e) => panic!("'{text}': {e:?}"),
    };
    let back = decode(got, sp, Cpu::Adsp2156x).unwrap();
    assert_eq!(back.to_string(), text);
    let same_size = back.size() == t.size();
    let same = (back.insn.form, back.ext) == (t.insn.form, t.ext);
    assert!(!same_size || same, "'{text}': {back:?}");
    true
}

// TRLC-LINKS: REQ-TC-091
/// Decode -> text -> assemble -> decode for random SHARC+ words: the new forms and the 64-bit
/// computes in every form with a compute field.
#[test]
fn disassembly_reassembles() {
    let mut r = Rng(0x0002_1569);
    let words = (0..6000u64).map(|n| sample(r.next(), n));
    let insns = words
        .flat_map(|w| [(w, Space::Isa), (w, Space::Visa)])
        .filter_map(|(w, sp)| plus_text(w, sp).map(|(t, s)| (t, s, sp)));
    let checked = insns.filter(|(t, s, sp)| reassembles(t, s, *sp)).count();
    assert!(checked > 3000, "{checked}");
}

// TRLC-LINKS: REQ-TC-091
/// PRM example syntax (chapters 14-17, 20, 23).
#[test]
fn prm_examples() {
    let cases: &[(&str, u64)] = &[
        ("SYNC", 0x0040_0000_0000),
        ("EMUIDLE", 0x00C0_0000_0000),
        ("R2 = DM(0x12456) (BW)", 0x1A02_0001_2456),
        ("I0 = B2W(I2)", 0x04BE_8280_0000),
        ("F5:4 = F1:0 + F3:2", 0x013E_0001_1402),
        ("MODE1STK = 0", 0x0F7D_0000_0000),
    ];
    for &(text, want) in cases {
        let w = one(text, false, &plus()).unwrap_or_else(|e| panic!("{text}: {e:?}"));
        assert_eq!(w, want, "{text}: {w:012X}");
    }
    for text in [
        "R3 = DM(I0, M4) (SWSE, EX)",
        "DM(I1, M2) = R4 (BW, EX)",
        "R3 = DM(I0, 2) (SWSE)",
        "PM(I9, -3) = R1 (SW)",
        "DM(0x2000) = R12 (EX)",
        "R5 = DM(0x2000) (LW, EX)",
        "IF AV B4 = W2B(B1)",
        "R1 = R2 - R3, I0 = B2W(I0)",
        "I3 = MODIFY(I2, 0x123) (SW)",
        "MODIFY(I9, 1) (NW)",
        "R0 = FIX F3:2 BY R1",
        "F7:6 = F2 * F3",
        "COMP(F1:0, F15:14)",
        "F1:0 = CVT F2",
        "F2 = CVT F1:0",
        "F7:6 = F3:2 * F5:4, R8 = DM(I0, M0)",
    ] {
        one(text, false, &plus()).unwrap_or_else(|e| panic!("{text}: {e:?}"));
    }
    // VISA: the 32-bit sub-word forms
    let w = one("R1 = DM(I2, M3) (BWSE)", true, &plus()).unwrap();
    assert_eq!(decode(w, Space::Visa, Cpu::Adsp2156x).unwrap().size(), 2);
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn rejected_where_not_available() {
    let base = Options::default();
    for text in [
        "SYNC",
        "R2 = DM(0x12456) (BW)",
        "I0 = B2W(I2)",
        "F5:4 = F1:0 + F3:2",
    ] {
        assert!(one(text, false, &base).is_err(), "2146x accepted '{text}'");
    }
    // SHARC+ has no LIRPTL (PRM 4-73); an odd:even pair is not a pair; (BWSE) is a load
    for text in [
        "LIRPTL = 0",
        "F4:5 = F1:0 + F3:2",
        "DM(I1, M2) = R4 (BWSE, EX)",
        "R0 = DM(I0, M0) (LW, BW, EX)",
    ] {
        assert!(one(text, false, &plus()).is_err(), "accepted '{text}'");
    }
    // the same 2146x program assembles to the same words for both targets
    let text = "R0 = R0 - R0, DM(I4, M5) = R9, PM(I12, M13) = R11";
    assert_eq!(one(text, false, &base), one(text, false, &plus()));
    // a SHARC+ object is marked as such (ELF e_flags) and does not link with a 2146x one
    let (o, _) = assemble_str("t.s", ".section .text\nSYNC;\n", &plus());
    assert_eq!(o.unwrap().flags, sharc_obj::EF_SHARC_PLUS);
}

/// The words of `.text` assembled from `src` with `o`, or the errors.
fn text_words(src: &str, o: &Options) -> Result<Vec<u64>, Vec<String>> {
    let (obj, d) = assemble_str("t.s", &format!(".section .text\n{src}"), o);
    let obj = obj.ok_or(d.errors)?;
    Ok(obj.sections[obj.section_index(".text").unwrap()]
        .data
        .clone())
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-091, REQ-TC-131
/// F1-active loops (PRM 4-37): on SHARC+ the assembler sets the mode bit of counter loops
/// without a change of flow in their last eleven instructions, not with `--no-f1-loops` or
/// for the 2146x; an explicit `(F)` is checked, and is SHARC+ syntax.
#[test]
fn f1_loops_marked() {
    let src = "LCNTR = 20, DO e1 UNTIL LCE;\nR0 = R0 + 1;\ne1: R1 = R1 + 1;\n\
               LCNTR = 20, DO e2 UNTIL LCE;\nIF EQ JUMP e2;\nNOP;\nNOP;\nR0 = R0 + 1;\n\
               e2: R1 = R1 + 1;\nDO e3 UNTIL EQ;\nR0 = R0 - 1;\nNOP;\ne3: NOP;\nRTS;\n";
    let mode = |w: &[u64]| [0usize, 3, 9].map(|k| w[k] >> 23 & 1);
    assert_eq!(mode(&text_words(src, &plus()).unwrap()), [1, 0, 0]);
    let off = Options {
        no_f1_loops: true,
        ..plus()
    };
    assert_eq!(mode(&text_words(src, &off).unwrap()), [0, 0, 0]);
    assert_eq!(
        mode(&text_words(src, &Options::default()).unwrap()),
        [0, 0, 0]
    );
    // explicit (F): accepted where legal, rejected where not, not 2146x syntax
    let ok = "LCNTR = 20, DO e UNTIL LCE (F);\nR0 = R0 + 1;\ne: R1 = R1 + 1;\n";
    assert_eq!(text_words(ok, &plus()).unwrap()[0] >> 23 & 1, 1);
    let bad = "LCNTR = 20, DO e UNTIL LCE (F);\nIF EQ JUMP e;\nNOP;\nNOP;\ne: R1 = R1 + 1;\n";
    let e = text_words(bad, &plus()).unwrap_err();
    assert!(e.iter().any(|x| x.contains("cannot be F1-active")), "{e:?}");
    assert!(text_words(ok, &Options::default()).is_err());
    // a loop end in another section cannot carry the mode bit
    let ext = "LCNTR = 20, DO elsewhere UNTIL LCE;\nNOP;\n";
    let e = text_words(ext, &plus()).unwrap_err();
    assert!(e.iter().any(|x| x.contains("same section")), "{e:?}");
    assert!(text_words(ext, &Options::default()).is_ok());
}

// TRLC-LINKS: REQ-TC-130
/// VISA on SHARC+: the assembler keeps the last eleven instructions of a loop 48-bit
/// (PRM 4-42), the 2146x the last four (PGR 4-54).
#[test]
fn visa_loop_tails() {
    let mut src = String::from(".section .vtext, \"ax\", visa\nLCNTR = 20, DO e UNTIL LCE;\n");
    for _ in 0..13 {
        src += "R0 = R0 + 1;\n";
    }
    src += "e: R1 = R1 + 1;\nRTS;\n";
    let size = |o: &Options| {
        let (obj, d) = assemble_str("t.s", &src, o);
        let obj = obj.unwrap_or_else(|| panic!("{:?}", d.errors));
        obj.sections[obj.section_index(".vtext").unwrap()].size
    };
    // DO (3), three 16-bit ALU ops, eleven 48-bit ones, RTS (16 bits)
    assert_eq!(size(&plus()), 3 + 3 + 11 * 3 + 1);
    assert!(size(&Options::default()) < 3 + 3 + 11 * 3 + 1);
}

// TRLC-LINKS: REQ-TC-130, REQ-TC-163
/// A CALL among the last five instructions of a loop (PRM 4-41): a warning in hand-written
/// SHARC+ code, an error in compiler output (`.strict_loop_tails`), nothing for the 2146x;
/// `.strict_loop_tails` takes no operands.
#[test]
fn strict_loop_tails() {
    let src = "LCNTR = 20, DO e UNTIL LCE;\nR0 = R0 + 1;\nIF EQ CALL f;\n\
               R0 = R0 + 1;\nR0 = R0 + 1;\nR0 = R0 + 1;\ne: R1 = R1 + 1;\nRTS;\nf: RTS;\n";
    let run = |text: &str, o: &Options| assemble_str("t.s", &format!(".section .text\n{text}"), o);
    let (obj, d) = run(src, &plus());
    assert!(obj.is_some(), "{:?}", d.errors);
    assert!(
        d.warnings
            .iter()
            .any(|w| w.contains("CALL among the last five")),
        "{:?}",
        d.warnings
    );
    let strict = format!(".strict_loop_tails;\n{src}");
    let (obj, d) = run(&strict, &plus());
    assert!(obj.is_none());
    assert!(
        d.errors
            .iter()
            .any(|e| e.contains("CALL among the last five") && e.contains("compiler output")),
        "{:?}",
        d.errors
    );
    let (obj, d) = run(&strict, &Options::default());
    assert!(obj.is_some() && d.warnings.is_empty(), "{d:?}");
    let (obj, _) = run(".strict_loop_tails 1;\nNOP;\n", &plus());
    assert!(obj.is_none());
}
