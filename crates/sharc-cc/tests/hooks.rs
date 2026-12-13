// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The pass-hook API (`sharc_cc::hooks`): registered passes and observers run only when their
//! flag is enabled, see every `sir::opt` pass and machine-IR stage, and leave the default
//! pipeline unchanged; the test-only bug switches re-introduce the two fixed bugs.

use sharc_cc::driver::Opts;
use sharc_cc::hooks::{self, Event, IrPass, MirPass, PassObserver, Point};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

const SRC: &str = r#"
unsigned tab[16];
float acc(const float *x, int n) { float s = 0; for (int k = 0; k < n; k++) s += x[k] * 0.5f; return s; }
void crc(void)
{
    for (unsigned n = 0; n < 16u; n++) {
        unsigned c = n;
        for (unsigned k = 0; k < 8u; k++)
            c = (c & 1u) ? (c >> 1) ^ 0xEDB88320u : (c >> 1);
        tab[n] = c;
    }
}
"#;

struct Log(Mutex<Vec<String>>);
impl PassObserver for Log {
    fn observe(&self, e: &Event) -> Result<(), String> {
        let s = match e {
            Event::SirFunction { pass, after, .. } => format!("sir {} {}", pass, after.name),
            Event::SirModule { pass, .. } => format!("module {}", pass),
            Event::Mir { stage, after, .. } => format!("mir {} {}", stage, after.name),
        };
        self.0.lock().unwrap().push(s);
        Ok(())
    }
}

/// Fails after `strength_reduce` in `_acc`.
struct Reject;
impl PassObserver for Reject {
    fn observe(&self, e: &Event) -> Result<(), String> {
        match e {
            Event::SirFunction { pass, after, .. }
                if *pass == "strength_reduce" && after.name == "_acc" =>
            {
                Err("counterexample x = 1".into())
            }
            _ => Ok(()),
        }
    }
}

struct CountIr(AtomicUsize);
impl IrPass for CountIr {
    fn name(&self) -> &str {
        "count-ir"
    }
    fn run(&self, _m: &mut sir::Module, _o: &Opts) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

struct CountMir(AtomicUsize);
impl MirPass for CountMir {
    fn name(&self) -> &str {
        "count-mir"
    }
    fn run(&self, _f: &mut sharc_cc::mir::MFunc) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

/// The driver options for command-line `flags` (plus `-S h.c`), as the driver parses them.
// TRLC-LINKS: REQ-TC-203
fn opts_of(flags: &[&str]) -> Opts {
    let args: Vec<String> = flags
        .iter()
        .chain(&["-S", "h.c"])
        .map(|s| s.to_string())
        .collect();
    sharc_cc::driver::parse_args(&args).unwrap()
}

/// The observer saw the passes of every stage (sir function and module passes, MIR stages).
// TRLC-LINKS: REQ-TC-203
fn assert_stage_events(log: &Log) {
    let l = log.0.lock().unwrap().clone();
    for want in [
        "sir mem2reg _acc",
        "sir promote_loop_memory _crc",
        "module inline_calls",
        "module legalize",
        "mir isel _crc",
        "mir simd_pipeline_regalloc _acc",
        "mir finish_loops _crc",
    ] {
        assert!(
            l.iter().any(|x| x == want),
            "no event `{}` in {:?}",
            want,
            l
        );
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-203
#[test]
fn hooks_run_only_when_enabled_and_keep_the_output() {
    // One order per function: a close least-recently-freed order call (REQ-TC-220) compiles
    // a function twice, and the MIR pass then runs on both compilations.
    std::env::set_var("SHARC_CC_LRU_DATA", "0");
    // One finished allocation per function: `_acc`'s multiplier/ALU pair estimates tie (40
    // against 40), and a close choice finishes its runner-up too (REQ-TC-220). Forced to the
    // estimate's own choice (not taken), the code is the same and the MIR pass runs once.
    std::env::set_var("SHARC_CC_VARIANT_FORCE", "mf=0");
    let log = Arc::new(Log(Mutex::new(Vec::new())));
    let ir = Arc::new(CountIr(AtomicUsize::new(0)));
    let mir = Arc::new(CountMir(AtomicUsize::new(0)));
    hooks::register_observer("test-observe", log.clone());
    hooks::register_ir_pass("test-passes", Point::AfterSirOpt, ir.clone());
    hooks::register_mir_pass("test-passes", Point::AfterPeep, mir.clone());
    let plain = sharc_cc::driver::to_asm(SRC, "h.c", &Opts::default()).unwrap();
    assert!(log.0.lock().unwrap().is_empty());
    assert_eq!(ir.0.load(Ordering::SeqCst), 0);
    // Flags from the command line, as the driver parses them.
    let o = opts_of(&["-ftest-observe", "-ftest-passes"]);
    let observed = sharc_cc::driver::to_asm(SRC, "h.c", &o).unwrap();
    assert_eq!(
        plain, observed,
        "hooks that change nothing must not change the output"
    );
    assert_stage_events(&log);
    assert_eq!(ir.0.load(Ordering::SeqCst), 1);
    assert_eq!(mir.0.load(Ordering::SeqCst), 2);
    // -fno-<flag> wins.
    let o = opts_of(&["-ftest-passes", "-fno-test-passes"]);
    sharc_cc::driver::to_asm(SRC, "h.c", &o).unwrap();
    assert_eq!(ir.0.load(Ordering::SeqCst), 1);
    // An observer's failure is a compile error naming the pass.
    hooks::register_observer("test-reject", Arc::new(Reject));
    let o = opts_of(&["-ftest-reject"]);
    let e = sharc_cc::driver::to_asm(SRC, "h.c", &o).unwrap_err();
    assert_eq!(
        e,
        "h.c: validation failed after pass strength_reduce (_acc): counterexample x = 1"
    );
}

/// The CRC loop with an arm that cannot be if-converted (a volatile store) and a run-time bit
/// count (not unrolled), so the inner DO loop's body still ends in an if/else whose join is
/// the latch: the shape of the fixed bug.
const SRC_BRANCHY: &str = r#"
unsigned tab[16];
volatile unsigned probe;
void crc(unsigned bits)
{
    for (unsigned n = 0; n < 16u; n++) {
        unsigned c = n;
        for (unsigned k = 0; k < bits; k++) {
            if (c & 1u) {
                probe = c;
                c = (c >> 1) ^ 0xEDB88320u;
            } else {
                c = c >> 1;
            }
        }
        tab[n] = c;
    }
}
"#;

#[test]
fn bug_switches_reintroduce_the_fixed_bugs() {
    hooks::inject::set("finish_loops_trailing_label", true);
    let r = sharc_cc::driver::to_asm(SRC_BRANCHY, "h.c", &Opts::default());
    hooks::inject::set("finish_loops_trailing_label", false);
    let e = r.expect_err("the loop verifier must reject the old CRC loop end");
    assert!(e.contains("leaves it"), "{}", e);
    assert!(sharc_cc::driver::to_asm(SRC_BRANCHY, "h.c", &Opts::default()).is_ok());
}
