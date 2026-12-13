// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Shared differential-test helpers: run a function in the `sir` interpreter and as
//! compiled MIR in `mirsim`, compare results and selected globals.

#![allow(dead_code)]

use sharc_cc::mirsim::Sim;
use sir::interp::Val;
use sir::{Module, Type};

pub fn words_of(v: Option<Val>) -> (u32, u32) {
    match v {
        None => (0, 0),
        Some(Val::W(w)) => (w, 0),
        Some(Val::D(d)) => (d as u32, (d >> 32) as u32),
        Some(Val::V(a, b)) => (a, b),
        Some(x) => panic!("unsupported result {:?}", x),
    }
}

thread_local! {
    static IPRA: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `f` with [`check`] compiling with per-callee clobber sets (`-fipa-ra`): mirsim then
/// also checks that every call leaves the registers outside its callee's set unchanged.
pub fn with_ipra<T>(f: impl FnOnce() -> T) -> T {
    IPRA.with(|c| c.set(true));
    let r = f();
    IPRA.with(|c| c.set(false));
    r
}

/// The module compiled as [`check`] runs it ([`with_ipra`], else `sharc_cc::compile_mir`).
fn compile(m: &Module) -> (Module, Vec<sharc_cc::mir::MFunc>) {
    let compiled = match IPRA.with(|c| c.get()) {
        true => sharc_cc::compile_mir_env(m, true),
        false => sharc_cc::compile_mir(m),
    };
    compiled.unwrap_or_else(|e| panic!("compile: {}\n{}", e, m))
}

/// A module run both ways: in the `sir` interpreter and as compiled MIR in `mirsim`.
pub struct Diff<'a>(pub &'a Module);

impl Diff<'_> {
    /// Runs `func(args)` both ways; panics with a listing on mismatch (result, stack
    /// balance, `globals`). Returns the result.
    // TRLC-LINKS: REQ-TC-052
    pub fn check(&self, func: &str, args: &[Val], globals: &[(&str, u32)]) -> (u32, u32) {
        let m = self.0;
        sir::verify_module(m).unwrap_or_else(|e| panic!("{}\n{}", e, m));
        let mut it = sir::Interp::new(m);
        sharc_cc::legalize::host_helpers(&mut it);
        let want = it
            .call(func, args)
            .unwrap_or_else(|e| panic!("interp: {:?}\n{}", e, m));
        let f = m.func(func).unwrap();
        let ret = f.sig.ret;
        let types: Vec<Type> = f.sig.params.clone();
        let (lm, funcs) = compile(m);
        let mut sim = Sim::new(&lm, &funcs);
        let sp0 = sim.sp_fp();
        let got = sim
            .call(func, args, &types)
            .unwrap_or_else(|e| panic!("mirsim: {:?}\n{}\n{}", e, m, sharc_cc::emit(&lm, &funcs)));
        let w = words_of(want);
        let got = match ret.map(sharc_cc::isel::reg_words) {
            None => (0, 0),
            Some(1) => (got.0, 0),
            _ => got,
        };
        let asm = || sharc_cc::emit(&lm, &funcs);
        if let Ok(dir) = std::env::var("SHARC_CC_ASM_DIR") {
            use std::sync::atomic::{AtomicUsize, Ordering};
            static N: AtomicUsize = AtomicUsize::new(0);
            let k = N.fetch_add(1, Ordering::Relaxed);
            let _ = std::fs::write(format!("{}/{}_{}.s", dir, func, k), asm());
        }
        if std::env::var("SHARC_CC_DUMP").is_ok() {
            eprintln!("{}\n{}  steps={}", m, asm(), sim.steps);
        }
        assert_eq!(
            got,
            w,
            "result of {}({:?}) differs\n{}\n{}",
            func,
            args,
            m,
            asm()
        );
        assert_eq!(sim.sp_fp(), sp0, "stack not balanced\n{}", asm());
        for (g, n) in globals {
            let a = it.read_global(g, *n).unwrap();
            let b = sim.read_global(g, *n).unwrap();
            assert_eq!(a, b, "global {} differs\n{}\n{}", g, m, asm());
        }
        w
    }
}
