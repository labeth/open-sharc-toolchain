// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! Inputs found by the `asm` fuzz target (fuzz/fuzz_targets/asm.rs): the assembler must report
//! diagnostics, never panic. Every file in tests/data/fuzz is run.

use std::path::Path;

struct NoFiles;
impl sharc_as::pp::Fs for NoFiles {
    fn read(&self, _: &Path) -> Option<String> {
        None
    }
}

fn run(data: &[u8]) {
    if let Ok(text) = std::str::from_utf8(data) {
        let _ = sharc_as::assemble_with_fs(
            (Path::new("fuzz.s"), text),
            &sharc_as::Options::default(),
            &NoFiles,
        );
    }
}

// TRLC-LINKS: REQ-TC-011
#[test]
fn fuzz_artifacts_do_not_panic() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/fuzz");
    let mut n = 0;
    for e in std::fs::read_dir(&dir).unwrap() {
        let p = e.unwrap().path();
        let data = std::fs::read(&p).unwrap();
        let r = std::panic::catch_unwind(|| run(&data));
        assert!(r.is_ok(), "{} panics", p.display());
        n += 1;
    }
    assert!(n >= 1);
}

/// Statement shapes with empty comma parts and missing operands.
const MALFORMED: &[&str] = &[
    ",",
    ", nop",
    "nop ,",
    "IF EQ ,",
    "IF ,",
    "IF",
    "IF NOT",
    "IF (PEx AND PEy",
    "JUMP",
    "JUMP ,",
    "CALL (",
    "RTS ,",
    "RTS , ,",
    "LCNTR = , DO",
    "LCNTR =",
    "DO",
    "DO UNTIL",
    "DO , UNTIL LCE",
    "BIT",
    "BIT SET",
    "BIT SET MODE1",
    "PUSH",
    "POP ,",
    "CJUMP",
    "CJUMP (DB)",
    "MODIFY",
    "MODIFY (",
    "MODIFY ()",
    "I0 = MODIFY",
    "R0 =",
    "= R0",
    "R0 = DM",
    "R0 = DM(",
    "R0 = DM()",
    "DM() = R0",
    "DM(I0,M0) =",
    "DM(I0, M0) = R0 (",
    "R0 <->",
    "<-> S0",
    "R0 = R1 +",
    "R0 = FDEP R1 BY",
    "R0 = FDEP R1 BY :",
    "R0 = FDEP R1 BY 3:",
    "R0 = LSHIFT R1 BY",
    "F0 = -",
    "(",
    ")",
    "((",
    ".section",
    ".section ,",
    ".word ,",
    ".word",
    ".equ",
    ".equ ,",
    ".equ x,",
    ".file",
    ".loc",
    ".loc 1",
    ".type ,",
    ".size ,",
    ".macro",
    ".rept",
    ".align",
    ".space",
    ".fill ,",
    ".string ,",
    ".global ,",
    "x:",
    ":",
    "::",
];

// TRLC-LINKS: REQ-TC-011
/// Statement shapes with empty comma parts and missing operands, at every position the parser
/// indexes into a token list.
#[test]
fn malformed_statements_give_errors() {
    std::panic::set_hook(Box::new(|_| {}));
    let wraps = MALFORMED.iter().flat_map(|s| {
        [
            format!(".section .text\n{s};\n"),
            format!(".section .text\n{s}\n"),
            format!("{s};\n"),
        ]
    });
    let bad: Vec<String> = wraps
        .filter(|w| std::panic::catch_unwind(|| run(w.as_bytes())).is_err())
        .collect();
    assert!(bad.is_empty(), "panics on {bad:?}");
}
