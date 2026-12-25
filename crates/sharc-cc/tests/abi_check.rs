// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `loopcheck::check_abi`: the ABI facts sharc-cc-tv's proofs assume are checked on every
//! compiled function; violations are compile errors.

use sharc_cc::loopcheck::check_abi;
use sharc_cc::mir::{Addr, Imm, MFunc, Reg, MI};

// TRLC-LINKS: REQ-TC-052
fn f(insts: Vec<MI>) -> MFunc {
    MFunc {
        name: "t".into(),
        insts,
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-222
#[test]
fn violations_are_rejected() {
    let bad = [
        MI::Li(Reg::M(6), Imm::Num(2)),
        MI::Modify(Reg::I(6), Reg::I(6), -4),
        MI::Li(Reg::I(7), Imm::Num(0x1000)),
        MI::St(Reg::R(0), false, Addr::Off(Reg::I(6), -1)),
        MI::Modify(Reg::I(4), Reg::I(6), 0),
        MI::Mov(None, Reg::I(4), Reg::I(6)),
    ];
    for m in bad {
        assert!(check_abi(&f(vec![m.clone()])).is_err(), "{:?} accepted", m);
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-222
#[test]
fn frame_code_is_accepted() {
    let ok = vec![
        MI::Modify(Reg::I(7), Reg::I(7), -3),
        MI::St(Reg::R(3), false, Addr::Off(Reg::I(6), -2)),
        MI::Modify(Reg::I(4), Reg::I(6), -5),
        MI::Mov(None, Reg::R(2), Reg::I(6)),
        MI::Mov(None, Reg::I(6), Reg::I(7)),
        MI::St(Reg::R(2), false, Addr::Post(Reg::I(7), Reg::M(7))),
        MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)),
        MI::Rframe,
    ];
    check_abi(&f(ok)).unwrap();
    // The whole compiler output passes (also an interrupt handler and an indirect call).
    let src = r#"
int g(int);
int (*fp)(int) = g;
int g(int x) { return x + 1; }
int h(int x) { int a[4]; for (int i = 0; i < 4; i++) a[i] = fp(x + i); return a[1] + a[3]; }
volatile int n;
__attribute__((interrupt)) void isr(void) { n++; }
"#;
    sharc_cc::driver::to_asm(src, "a.c", &Default::default()).unwrap();
}

/// The DAG rule (dagsplit; PGR 9-13, 9-56, 6-15): no DAG register is stored through its own
/// DAG, and by default none is loaded through it either; a store through the other DAG is
/// accepted.
// TRLC-LINKS: REQ-TC-052, REQ-TC-455
#[test]
fn same_dag_moves_are_rejected() {
    for (bad, msg) in [
        (MI::St(Reg::I(0), false, Addr::Off(Reg::I(6), -2)), "store"),
        (MI::Ld(Reg::I(2), false, Addr::Off(Reg::I(6), -3)), "load"),
        (
            MI::St(Reg::M(12), true, Addr::Off(Reg::I(12), 0)),
            "PM store",
        ),
    ] {
        assert!(check_abi(&f(vec![bad])).is_err(), "{msg} accepted");
    }
    check_abi(&f(vec![MI::St(
        Reg::I(12),
        false,
        Addr::Off(Reg::I(6), -2),
    )]))
    .unwrap();
}

/// Pointers loaded from memory, DAG1 saves, spills and an interrupt handler.
const DAG_SRC: &str = r#"
struct s { float *a, *b; int n; };
float sum(struct s *p, struct s *q) {
    float t = 0;
    for (int i = 0; i < p->n; i++) t += p->a[i] * q->b[i];
    return t;
}
float *pick(float **v, int k) { return v[k]; }
__attribute__((cold)) float many(float *a, float *b, float *c, float *d, float *e, int n) {
    float t = 0;
    for (int i = 0; i < n; i++) t += a[i] * b[i] + c[i] * d[i] + e[i] + sum(0, 0);
    return t;
}
struct s *volatile now;
__attribute__((interrupt)) void isr(void) { now->a = now->b + now->n; }
"#;

/// Compiles [`DAG_SRC`] with or without `-fdag-same-loads` and assembles it under sharc-as's
/// strict R1 (strict loads too without the flag): it assembles, no same-DAG store is
/// reported, and without the flag no R1 warning at all.
// TRLC-LINKS: REQ-TC-052, REQ-TC-455
fn assemble_dag_src(loads: bool) {
    let o = sharc_cc::driver::Opts {
        dag_same_loads: loads,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(DAG_SRC, "a.c", &o).unwrap();
    let strict = sharc_as::Options {
        strict_dag: !loads,
        ..Default::default()
    };
    let (obj, d) = sharc_as::assemble_str("a.s", &asm, &strict);
    assert!(obj.is_some(), "{:?}", d.errors);
    let r1_store = |x: &String| x.contains("R1;") && x.contains("stores");
    assert!(!d.errors.iter().chain(&d.warnings).any(r1_store), "{d:?}");
    let r1 = d.warnings.iter().any(|x| x.contains("R1;"));
    assert!(loads || !r1, "{:?}", d.warnings);
}

/// The compiled output assembles under sharc-as's strict R1; `-fdag-same-loads` permits
/// pre-modify loads.
// TRLC-LINKS: REQ-TC-052, REQ-TC-455
#[test]
fn same_dag_transfers_are_never_emitted() {
    for loads in [false, true] {
        assemble_dag_src(loads);
    }
}
