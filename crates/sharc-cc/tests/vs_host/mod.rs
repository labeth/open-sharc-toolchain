// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Random C programs run by the host C compiler and by sharc-cc with the simulator: the words
//! they write must be equal. `VS_HOST_FIRST` and `VS_HOST_COUNT` choose the seeds.

use sharc_cc::driver::Opts;

/// A generated kernel, and what each word of its `out` holds.
pub struct Kernel {
    pub src: String,
    pub words: Vec<String>,
}

/// The number in environment variable `name`, or `default`.
fn number(name: &str, default: u64) -> u64 {
    let given = std::env::var(name).ok();
    given.map_or(default, |v| v.parse().expect(name))
}

/// What the simulator ran, `out`, or why it did not.
fn simulated(k: &Kernel, o: &Opts) -> Result<Vec<u32>, String> {
    let src = (k.src.as_str(), "k.c");
    let run = sharc_bench::sim::run(src, (k.words.len() as u32, 0), o);
    run.map(|r| r.out)
}

/// The words of `k` in which the two builds differ.
fn differences(k: &Kernel, o: &Opts) -> Vec<String> {
    let host = sharc_bench::host::run(&k.src, "k.c", k.words.len() as u32);
    let host = host.unwrap_or_else(|e| panic!("the host compiler: {e}\n{}", k.src));
    let sim = match simulated(k, o) {
        Ok(sim) => sim,
        Err(e) => return vec![e],
    };
    let pairs = k.words.iter().zip(host.iter().zip(&sim));
    pairs
        .filter(|(_, (h, s))| h != s)
        .map(|(w, (h, s))| format!("{w}: host {h:#x}, simulator {s:#x}"))
        .collect()
}

/// Runs the kernels of `count` seeds (unless the environment says otherwise), at -O2 and -Os in
/// turn, and reports every seed whose words differ with its program.
pub fn check(count: u64, kernel: fn(u64) -> Kernel) {
    let first = number("VS_HOST_FIRST", 1);
    let count = number("VS_HOST_COUNT", count);
    let mut failed = Vec::new();
    for seed in first..first + count {
        let k = kernel(seed);
        let o = Opts {
            opt_size: seed % 2 == 0,
            ..Default::default()
        };
        let d = differences(&k, &o);
        if !d.is_empty() {
            println!("seed {seed}:\n{}\n{}", d.join("\n"), k.src);
            failed.push(seed);
        }
    }
    assert!(count > 0);
    assert!(failed.is_empty(), "seeds that differ: {failed:?}");
    println!("{count} programs from seed {first}: every word equal");
}
