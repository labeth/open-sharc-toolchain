// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! 64-bit multiplication is inline: the multiplier's 32 x 32 -> 64 integer product
//! (`MRF = Rx * Ry (UUI)`, PGR 3-15) plus cross terms, no `__sharc_mul64` call; a
//! zero-extended operand has no cross term. Values are checked by c_basic and the random
//! tests (I64 multiplication against the interpreter and the simulator).

use sharc_cc::driver::{to_asm, Opts};

// TRLC-LINKS: REQ-TC-052
#[test]
fn mul64_is_inline() {
    let src = r#"
unsigned long long wide(unsigned a, unsigned b) { return (unsigned long long)a * b; }
long long full(long long a, long long b) { return a * b; }
"#;
    let asm = to_asm(src, "m.c", &Opts::default()).unwrap();
    assert!(!asm.contains("__sharc_mul64"), "{}", asm);
    let body = |f: &str| {
        let a = asm.find(&format!("{}:", f)).unwrap();
        let b = asm[a..].find(".size").unwrap();
        asm[a..a + b].to_string()
    };
    let w = body("_wide");
    assert!(w.contains("(UUI)"), "{}", w);
    assert_eq!(w.matches(" * ").count(), 1, "{}", w);
    let f = body("_full");
    assert_eq!(f.matches(" * ").count(), 3, "{}", f);
}
