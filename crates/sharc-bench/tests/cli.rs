// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! The `sharc-bench FILE` options sharc-faust difftest relies on: `--host-words` reports
//! the x86 build's words next to the simulator's, `SHARC_BENCH_MAX_STEPS` bounds a run,
//! `--cpu` selects the processor (for `--all` too) and a wild jump is reported as a crash.

use std::process::Command;

const KERNEL: &str = "float out[4];
void bench_init(void) {}
void bench_run(void)
{
    for (int i = 0; i < 4; i++)
        out[i] = (float)i * 0.5f + 0.25f;
}
";

// TRLC-LINKS: REQ-TC-071
/// Runs sharc-bench on [`KERNEL`] with `args` and `SHARC_BENCH_MAX_STEPS=steps`.
fn run(args: &[&str], steps: &str) -> std::process::Output {
    run_src(KERNEL, args, steps)
}

// TRLC-LINKS: REQ-TC-071
/// Runs sharc-bench on the kernel `src` with `args` and `SHARC_BENCH_MAX_STEPS=steps` (in a
/// directory of its own per test: the arguments name it).
fn run_src(src: &str, args: &[&str], steps: &str) -> std::process::Output {
    let tag: String = args
        .concat()
        .chars()
        .filter(char::is_ascii_alphanumeric)
        .collect();
    let dir = std::env::temp_dir().join(format!(
        "sharc-bench-cli-{}-{}-{}",
        std::process::id(),
        steps,
        tag
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("k.c"), src).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_sharc-bench"))
        .arg("k.c")
        .args(args)
        .current_dir(&dir)
        .env("SHARC_BENCH_MAX_STEPS", steps)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    o
}

// TRLC-LINKS: REQ-TC-071
/// `--json --host-words` adds the x86 build's `out[..N]` as `"host"`, equal here to `"out"`.
#[test]
fn host_words_reports_the_x86_words() {
    let o = run(&["--json", "--host-words", "--out", "4"], "1000000");
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let s = String::from_utf8(o.stdout).unwrap();
    let words = r#"["3e800000","3f400000","3fa00000","3fe00000"]"#;
    assert!(s.contains(&format!("\"out\":{}", words)), "{}", s);
    assert!(s.contains(&format!("\"host\":{}", words)), "{}", s);
}

// TRLC-LINKS: REQ-TC-071
/// A run past `SHARC_BENCH_MAX_STEPS` instructions stops as hung.
#[test]
fn max_steps_bounds_a_run() {
    let o = run(&["--json", "--out", "4"], "10");
    assert!(!o.status.success());
    assert!(String::from_utf8_lossy(&o.stderr).contains("timeout at pc"));
}

// TRLC-LINKS: REQ-TC-525
/// `--cpu adsp-2156x` compiles for SHARC+ and runs on the simulator's SHARC+ core: the same
/// words as the 2146x run, and the processor in the JSON.
#[test]
fn cpu_option_runs_on_the_sharc_plus_core() {
    let o = run(&["--json", "--out", "4", "--cpu", "adsp-2156x"], "1000000");
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let s = String::from_utf8(o.stdout).unwrap();
    assert!(s.contains("\"cpu\":\"adsp-2156x\""), "{}", s);
    let words = r#"["3e800000","3f400000","3fa00000","3fe00000"]"#;
    assert!(s.contains(&format!("\"out\":{}", words)), "{}", s);
}

/// A kernel that calls through a pointer to an address outside its code.
const WILD: &str = "float out[1];
void bench_init(void) {}
void bench_run(void)
{
    void (*f)(void) = (void (*)(void))0x1234;
    f();
    out[0] = 1.0f;
}
";

// TRLC-LINKS: REQ-TC-527
/// A call outside the program's code stops at once as a crash with the address it came from,
/// on both processors (not a timeout at the instruction limit).
#[test]
fn a_wild_jump_is_a_crash() {
    for cpu in ["adsp-2146x", "adsp-2156x"] {
        let o = run_src(WILD, &["--json", "--out", "1", "--cpu", cpu], "100000000");
        assert!(!o.status.success());
        let e = String::from_utf8_lossy(&o.stderr);
        assert!(
            e.contains("crash: pc 0x1234 outside the program from"),
            "{}: {}",
            cpu,
            e
        );
        assert!(e.contains("`JUMP (M13, I13) (DB)`"), "{}: {}", cpu, e);
        assert!(e.contains("_bench_run+"), "{}: {}", cpu, e);
    }
}

// TRLC-LINKS: REQ-TC-1090
/// By default a program without a clocked loop is measured as it was built, nothing written
/// beside it; `--no-clock-profile` gives the same; it excludes `--clock-profile-out`.
#[test]
fn a_program_without_a_clocked_loop_writes_no_profile() {
    let dir = std::env::temp_dir().join(format!("sharc-bench-cli-prof-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("k.c"), KERNEL).unwrap();
    let bench = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_sharc-bench"))
            .arg("k.c")
            .args(args)
            .current_dir(&dir)
            .output()
            .unwrap()
    };
    let by_default = bench(&["--json", "--out", "4"]);
    assert!(
        by_default.status.success(),
        "{}",
        String::from_utf8_lossy(&by_default.stderr)
    );
    assert!(!dir.join("k.c.clockprof").exists(), "nothing written");
    let none = bench(&["--json", "--out", "4", "--no-clock-profile"]);
    assert!(none.status.success());
    assert_eq!(none.stdout, by_default.stdout, "the same measurement");
    let both = bench(&["--no-clock-profile", "--clock-profile-out", "p.txt"]);
    assert!(!both.status.success());
    assert!(String::from_utf8_lossy(&both.stderr).contains("exclude each other"));
    let _ = std::fs::remove_dir_all(&dir);
}

// TRLC-LINKS: REQ-TC-1330
/// `--all --cpu adsp-2156x` measures the kernels on SHARC+: other cycles than the default
/// processor's run, oracles passed, and no budget verdict (the budgets are the 2146x's).
#[test]
fn all_kernels_honour_the_cpu_option() {
    let all = |cpu: &str| {
        let o = Command::new(env!("CARGO_BIN_EXE_sharc-bench"))
            .args(["--all", "--json", "--set", "O2", "--cpu", cpu])
            .env("SHARC_BENCH_ONLY", "biquad_cascade.c")
            .output()
            .unwrap();
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        String::from_utf8(o.stdout).unwrap()
    };
    let classic = all("adsp-2146x");
    let plus = all("adsp-2156x");
    let cycles = |s: &str| {
        let at = s.find("\"cycles\":").expect(s) + "\"cycles\":".len();
        s[at..].split(',').next().unwrap().to_string()
    };
    assert_eq!(classic.lines().count(), 1, "{}", classic);
    assert_ne!(cycles(&classic), cycles(&plus), "{} / {}", classic, plus);
    assert!(plus.contains("no budget on adsp-2156x"), "{}", plus);
    assert!(!classic.contains("no budget"), "{}", classic);
}
