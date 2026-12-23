// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! The limit of evaluated instructions: a check that reaches it says so and proves nothing.

use std::path::Path;
use std::process::Command;

use sir_bounds::config::Config;
use sir_bounds::Analysis;

fn analyze(c: &str, cfg: &str) -> Analysis {
    let o = sharc_cc::driver::Opts::default();
    let m = sharc_cc::c_to_sir(c, "t.c", &o).expect("compiles");
    let m = sir_bounds::link::merge(vec![("t.c".into(), m)]).unwrap();
    let cfg = Config::parse(cfg, Path::new(".")).unwrap();
    sir_bounds::analyze_module(&m, &cfg).unwrap()
}

/// The number before " steps" in the summary line.
fn steps(a: &Analysis) -> u64 {
    let before = a.header.split(" steps").next().unwrap();
    before.rsplit(' ').next().unwrap().parse().unwrap()
}

/// A delay of `n` samples written out one by one: a value moves a few places in each pass, and each
/// pass goes over all of them.
fn chain(n: u32) -> String {
    let cells: Vec<String> = (0..=n).map(|k| format!("c{k}")).collect();
    let moves: String = (1..=n)
        .rev()
        .map(|k| format!("g.c{k} = g.c{};\n", k - 1))
        .collect();
    format!(
        "static struct {{ unsigned {}; }} g;\nstatic unsigned a[4];\n\
         void run(void) {{ {moves} g.c0 = 1u; a[g.c{n} & 3u] = 1u; }}",
        cells.join(", ")
    )
}

// TRLC-LINKS: REQ-TC-1600
#[test]
fn a_program_that_needs_more_steps_than_the_limit_gets_no_verdict() {
    let a = analyze(&chain(800), "entry run\nsteps 200000\n");
    assert!(!a.converged && a.header.contains("NOT CONVERGED"));
    assert!(a.results.is_empty());
    // it ends at the instruction that passes the limit, which goes over at most 800 facts
    assert!((200_000..200_100).contains(&steps(&a)), "{}", a.header);
}

// TRLC-LINKS: REQ-TC-1600
#[test]
fn the_limit_is_a_count_that_every_run_reaches_at_the_same_place() {
    let c = chain(40);
    let whole = analyze(&c, "entry run\n");
    assert!(whole.converged && !whole.results.is_empty());
    let needed = steps(&whole);
    assert_eq!(steps(&analyze(&c, "entry run\n")), needed);
    let with = |n| analyze(&c, &format!("entry run\nsteps {n}\n"));
    assert!(with(needed).converged);
    assert!(!with(needed - 1).converged);
}

// TRLC-LINKS: REQ-TC-1600
#[test]
fn what_is_remembered_of_the_memory_counts_too() {
    // as many stores, to words of their own and to one word: each one goes over what is remembered
    let stores = |place: &dyn Fn(u32) -> u32| {
        let all: String = (0..512)
            .map(|k| format!("g[{}] = p{};", place(k), k % 4))
            .collect();
        let c = format!(
            "volatile int g_in; static int g[512]; void run(void) {{ \
             int p0 = g_in, p1 = g_in, p2 = g_in, p3 = g_in; {all} }}"
        );
        steps(&analyze(&c, "entry run\n"))
    };
    let (apart, together) = (stores(&|k| k), stores(&|k| k % 2));
    assert!(apart > 4 * together, "{apart} and {together}");
}

// TRLC-LINKS: REQ-TC-1600
#[test]
fn functions_without_a_caller_count_too() {
    let c = format!(
        "static int t[8]; void small(void) {{ t[7] = 1; }}\n{}",
        chain(40)
    );
    let alone = steps(&analyze(
        "static int t[8]; void small(void) { t[7] = 1; }",
        "entry small\n",
    ));
    let a = analyze(&c, &format!("entry small\nsteps {}\n", 2 * alone));
    assert!(!a.converged && a.results.is_empty());
}

// TRLC-LINKS: REQ-TC-1600, REQ-TC-122
#[test]
fn no_list_is_written_or_accepted_from_a_check_that_gave_up() {
    let d = std::env::temp_dir().join(format!("sir-bounds-limit-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    let put = |f: &str, text: &str| std::fs::write(d.join(f), text).unwrap();
    put("t.c", &chain(40));
    put("t.bounds", "source t.c\nentry run\nsteps 100\n");
    put("list", "frozen 2026-01-01\n");
    let run = |args: &[&str]| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_sir-bounds"));
        c.current_dir(&d)
            .arg("t.bounds")
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        &["--update-baseline", "list"][..],
        &["--write-baseline", "list", "2026-01-02"],
    ] {
        let o = run(args);
        assert!(
            String::from_utf8_lossy(&o.stderr).contains("no list is written"),
            "{o:?}"
        );
        assert!(!o.status.success());
    }
    assert_eq!(
        std::fs::read_to_string(d.join("list")).unwrap(),
        "frozen 2026-01-01\n"
    );
    assert!(!run(&["--baseline", "list"]).status.success());
    std::fs::remove_dir_all(&d).unwrap();
}
