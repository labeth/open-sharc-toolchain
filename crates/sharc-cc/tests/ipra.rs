// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Per-callee clobber sets (`-fipa-ra`, crate::ipra): what a finished function writes, when
//! it has no set, that mirsim catches a set that is too small, and that callers use the
//! sets (fewer saved registers, same results).

mod common;

use sharc_cc::driver::Opts;
use sharc_cc::ipra::{abi_set, clobbers_of, Clobbers};
use sharc_cc::mir::{AsmBlock, MFunc, Reg, MI};
use sir::interp::Val;
use std::collections::BTreeSet;

const SRC: &str = r#"
float tab[16];
__attribute__((noinline)) static float leaf_scale(float x, float g) { return x * g + 1.0f; }
__attribute__((noinline)) static int leaf_cnt(int a) { return (a & 7) + 3; }
__attribute__((noinline)) static float mid(float x, int k) { return leaf_scale(x, 0.5f) + (float)leaf_cnt(k); }
float run(float a, float b, int n) {
    float s = 0.0f;
    int c = 0;
    for (int k = 0; k < n; k++) {
        s += leaf_scale(a, b) + (float)k;
        c += leaf_cnt(k);
        tab[k & 15] = s + mid(a, k);
    }
    return s + (float)c;
}
"#;

fn module() -> sir::Module {
    sharc_cc::c_to_sir(SRC, "t.c", &Opts::default()).unwrap()
}

fn func<'a>(fs: &'a [MFunc], n: &str) -> &'a MFunc {
    fs.iter().find(|f| f.name == n).unwrap()
}

fn saves(mf: &MFunc) -> usize {
    // Stores of callee-saved data registers relative to the frame pointer in the prologue.
    mf.insts
        .iter()
        .filter(|m| {
            matches!(m, MI::St(Reg::R(r), _, sharc_cc::mir::Addr::Off(Reg::I(6), o))
                if *o < -1 && !matches!(r, 0 | 1 | 2 | 4 | 8 | 12))
        })
        .count()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-432
#[test]
fn leaf_sets_are_what_the_leaf_writes() {
    let m = module();
    let (_, fs) = sharc_cc::compile_mir_env(&m, true).unwrap();
    let leaf = func(&fs, "_leaf_cnt");
    let s = clobbers_of(leaf, &leaf.call_clobbers).expect("a leaf has a set");
    // The caller's CJUMP writes R2; the return sequence loads I12; the result is in R0.
    for r in [Reg::R(2), Reg::I(12), Reg::R(0)] {
        assert!(s.contains(&r), "{:?} missing from {:?}", r, s);
    }
    assert!(s.len() < abi_set().len(), "{:?}", s);
    assert!(s.is_subset(&abi_set()));
    // The caller of the leaves got their sets.
    let run = func(&fs, "_run");
    assert!(run.call_clobbers.contains_key("_leaf_cnt"));
    assert!(
        run.call_clobbers.contains_key("_mid"),
        "mid's set is transitive"
    );
    let mid = func(&fs, "_mid");
    let ms = clobbers_of(mid, &mid.call_clobbers).unwrap();
    assert!(s.is_subset(&ms), "a caller's set includes its callees'");
}

// TRLC-LINKS: REQ-TC-432
#[test]
fn no_set_where_unknown() {
    let leaf = MFunc {
        name: "f".into(),
        insts: vec![MI::Mov(None, Reg::R(0), Reg::R(4)), MI::Ret],
        ..Default::default()
    };
    let none = Clobbers::new();
    let s = clobbers_of(&leaf, &none).unwrap();
    assert_eq!(s, BTreeSet::from([Reg::R(0), Reg::R(2), Reg::I(12)]));
    let with = |mi: MI| MFunc {
        insts: vec![mi, MI::Ret],
        ..leaf.clone()
    };
    // Verbatim and inline assembly, indirect calls, calls without a set.
    for mi in [
        MI::Raw("R1 = 0".into()),
        MI::Asm(Box::new(AsmBlock {
            template: "NOP".into(),
            ops: vec![],
            clobbers: vec![],
        })),
        MI::CallInd(Reg::I(13)),
        // An indirect call after the frame pass (firmware graph.c apply_param: its caller
        // kept a loop index in R1 across it).
        MI::JumpInd(Reg::M(13), Reg::I(13), true),
        MI::Call("_elsewhere".into()),
    ] {
        assert!(clobbers_of(&with(mi.clone()), &none).is_none(), "{:?}", mi);
    }
    // A call with a set adds it.
    let known = Clobbers::from([("_g".to_string(), BTreeSet::from([Reg::R(1), Reg::R(2)]))]);
    let s = clobbers_of(&with(MI::Call("_g".into())), &known).unwrap();
    assert!(s.contains(&Reg::R(1)));
    // Interrupt handlers have none.
    let isr = MFunc {
        interrupt: true,
        ..leaf.clone()
    };
    assert!(clobbers_of(&isr, &none).is_none());
}

// TRLC-LINKS: REQ-TC-432
/// Same results as the interpreter with the sets, and mirsim's check holds on every call.
#[test]
fn same_results_with_sets() {
    let m = module();
    for n in [0, 1, 5, 17] {
        let args = [
            Val::W(1.5f32.to_bits()),
            Val::W((-0.25f32).to_bits()),
            Val::W(n),
        ];
        let a = common::Diff(&m).check("_run", &args, &[("_tab", 16)]);
        let b = common::with_ipra(|| common::Diff(&m).check("_run", &args, &[("_tab", 16)]));
        assert_eq!(a, b);
    }
}

// TRLC-LINKS: REQ-TC-432
/// A callee that calls through a pointer (expanded by the frame pass) has no set, so its
/// caller keeps nothing in caller-saved registers across it; mirsim's check would see it.
#[test]
fn indirect_call_in_callee() {
    let src = r#"
typedef int (*op_t)(int, int);
__attribute__((noinline)) static int add(int a, int b) { return a + b + 1; }
__attribute__((noinline)) static int sub(int a, int b) { return a - b - 1; }
op_t ops[2] = { add, sub };
int out[8];
__attribute__((noinline)) static void apply(int k, int x) { out[k & 7] = ops[k & 1](x, k); }
int run(int n) {
    int s = 0;
    for (int k = 0; k < n; k++) { apply(k, s); s += out[k & 7]; }
    return s;
}
"#;
    let m = sharc_cc::c_to_sir(src, "p.c", &Opts::default()).unwrap();
    let (_, fs) = sharc_cc::compile_mir_env(&m, true).unwrap();
    let apply = func(&fs, "_apply");
    assert!(clobbers_of(apply, &apply.call_clobbers).is_none());
    assert!(!func(&fs, "_run").call_clobbers.contains_key("_apply"));
    for n in [0, 1, 6, 9] {
        let a = common::Diff(&m).check("_run", &[Val::W(n)], &[("_out", 8)]);
        let b = common::with_ipra(|| common::Diff(&m).check("_run", &[Val::W(n)], &[("_out", 8)]));
        assert_eq!(a, b);
    }
}

// TRLC-LINKS: REQ-TC-432
/// The caller keeps values in caller-saved registers its callees do not write: fewer
/// callee-saved registers to save, smaller code.
#[test]
fn callers_save_less() {
    let m = module();
    let (_, plain) = sharc_cc::compile_mir_env(&m, false).unwrap();
    let (_, ipra) = sharc_cc::compile_mir_env(&m, true).unwrap();
    let (a, b) = (saves(func(&plain, "_mid")), saves(func(&ipra, "_mid")));
    assert!(
        b < a,
        "mid's saved registers: {} with sets, {} without",
        b,
        a
    );
    let len = |fs: &[MFunc]| fs.iter().map(|f| f.insts.len()).sum::<usize>();
    assert!(
        len(&ipra) < len(&plain),
        "{} vs {}",
        len(&ipra),
        len(&plain)
    );
}

// TRLC-LINKS: REQ-TC-432
/// mirsim's check is independent of the scan: a set that leaves out a register the callee
/// writes is caught when the call returns.
#[test]
fn mirsim_catches_a_set_too_small() {
    let m = module();
    let (lm, mut fs) = sharc_cc::compile_mir_env(&m, true).unwrap();
    let k = fs.iter().position(|f| f.name == "_run").unwrap();
    for s in fs[k].call_clobbers.values_mut() {
        s.clear();
    }
    let mut sim = sharc_cc::mirsim::Sim::new(&lm, &fs);
    let args = [Val::W(1.5f32.to_bits()), Val::W(0), Val::W(3)];
    let e = sim
        .call(
            "_run",
            &args,
            &[sir::Type::F32, sir::Type::F32, sir::Type::I32],
        )
        .unwrap_err();
    assert!(format!("{:?}", e).contains("clobber set"), "{:?}", e);
}
