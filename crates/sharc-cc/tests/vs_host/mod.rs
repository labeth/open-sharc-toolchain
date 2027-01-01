// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Random C programs run by the host C compiler and by sharc-cc with the simulator: the words
//! they write must be equal. `VS_HOST_FIRST` and `VS_HOST_COUNT` choose the seeds.

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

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

/// The words of `k` in which the simulator differs from `host`.
fn differences(k: &Kernel, host: &[u32], o: &Opts) -> Vec<String> {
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

/// The words of `k` in which a build of it differs from the host's: each processor at one
/// optimisation level, which the seed chooses.
fn all_differences(k: &Kernel, seed: u64) -> Vec<String> {
    let host = sharc_bench::host::run(&k.src, "k.c", k.words.len() as u32);
    let host = host.unwrap_or_else(|e| panic!("the host compiler: {e}\n{}", k.src));
    let level = ["-O2", "-Os", "-O0"][(seed % 3) as usize];
    let on = |cpu: Cpu| {
        let args = [format!("-mcpu={}", cpu.name()), level.to_string()];
        let o = sharc_cc::driver::parse_args(&args).unwrap();
        let named = |d| format!("{} {level}: {d}", cpu.name());
        let d = differences(k, &host, &o);
        d.into_iter().map(named).collect::<Vec<_>>()
    };
    Cpu::ALL.into_iter().flat_map(on).collect()
}

/// Runs the kernels of `count` seeds (unless the environment says otherwise) on every processor,
/// at -O2, -Os and -O0 in turn, and reports every seed whose words differ with its program.
pub fn check(count: u64, kernel: fn(u64) -> Kernel) {
    let first = number("VS_HOST_FIRST", 1);
    let count = number("VS_HOST_COUNT", count);
    let mut failed = Vec::new();
    for seed in first..first + count {
        let k = kernel(seed);
        let d = all_differences(&k, seed);
        if !d.is_empty() {
            println!("seed {seed}:\n{}\n{}", d.join("\n"), k.src);
            failed.push(seed);
        }
    }
    assert!(count > 0);
    assert!(failed.is_empty(), "seeds that differ: {failed:?}");
    println!("{count} programs from seed {first}: every word equal");
}
