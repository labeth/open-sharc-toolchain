// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! `sharc-hunt`: the two SHARC-side oracles of the random-program bug hunt (`hunt/README.md`).
//!
//! ```text
//! sharc-hunt sim PROG.elf [--steps N]            run from _start until IDLE in the simulator
//! sharc-hunt interp FILE.c [--opt] [CC OPTIONS]  run main() in the sir interpreter
//! ```
//!
//! Both print one line `crc=XXXXXXXX done=XXXXXXXX steps=N` read from the program's globals
//! `bh_crc` and `bh_done` (the hunt's csmith.h sets them at the end of main). A failure prints
//! `error: <class>: <detail>` and exits 1, the class one of `timeout` (step or fuel limit),
//! `stopped` (the simulator trapped), `trap` (the interpreter trapped), `load`, `compile`.

use sharc_bench::simrun;
use std::process::ExitCode;

const USAGE: &str = "usage: sharc-hunt sim PROG.elf [--steps N]\n       \
                     sharc-hunt interp FILE.c [--opt] [CC OPTIONS]";

/// Default limit of simulated instructions (and of interpreter fuel).
const STEPS: u64 = 200_000_000;

/// A failed run: its class (first word of the error line) and a description.
struct Fail(&'static str, String);

// TRLC-LINKS: REQ-TC-052
/// The result line of a run.
fn line(crc: u32, done: u32, steps: u64) -> String {
    format!("crc={:08x} done={:08x} steps={}", crc, done, steps)
}

// TRLC-LINKS: REQ-TC-052
/// The value of the 32-bit global `name` of `exe` in the simulator `s`.
fn sim_word(s: &sharc::Sharc, exe: &sharc_obj::Object, name: &str) -> Result<u32, Fail> {
    let c = format!("_{}", name);
    let a = exe
        .symbols
        .iter()
        .find(|x| x.name == c || x.name == name)
        .map(|x| x.value)
        .ok_or_else(|| Fail("load", format!("no symbol {}", name)))?;
    s.read_dm32(a)
        .ok_or_else(|| Fail("load", format!("cannot read {} at {:#x}", name, a)))
}

// TRLC-LINKS: REQ-TC-052
/// `sim PROG.elf`: the executable from `_start` until the core idles.
fn sim(path: &str, limit: u64) -> Result<String, Fail> {
    let bytes = std::fs::read(path).map_err(|e| Fail("load", format!("{}: {}", path, e)))?;
    let exe = sharc_obj::elf::read(&bytes).map_err(|e| Fail("load", format!("{:?}", e)))?;
    let mut s = simrun::load(&exe).map_err(|e| Fail("load", e))?;
    s.core.pc = exe
        .symbols
        .iter()
        .find(|x| x.name == "_start")
        .map(|x| x.value)
        .ok_or_else(|| Fail("load", "no _start".into()))?;
    let mut bus = sharc::NullBus;
    let mut steps = 0u64;
    while !s.core.idle {
        steps += 1;
        if steps > limit {
            return Err(Fail("timeout", format!("pc {:#x}", s.core.pc)));
        }
        if let Err(e) = s.step(&mut bus) {
            return Err(Fail("stopped", format!("{:?} at {:#x}", e, s.core.pc)));
        }
    }
    let crc = sim_word(&s, &exe, "bh_crc")?;
    let done = sim_word(&s, &exe, "bh_done")?;
    Ok(line(crc, done, steps))
}

// TRLC-LINKS: REQ-TC-052
/// `interp FILE.c`: `main()` of the unoptimised (or with `--opt` the optimised) IR.
fn interp(path: &str, opt: bool, cc: &[String]) -> Result<String, Fail> {
    let src =
        std::fs::read_to_string(path).map_err(|e| Fail("load", format!("{}: {}", path, e)))?;
    let o = sharc_cc::driver::parse_args(cc).map_err(|e| Fail("compile", e))?;
    let m = if opt {
        sharc_cc::c_to_sir(&src, path, &o)
    } else {
        sharc_cc::c_lower(&src, path, &o)
    }
    .map_err(|e| Fail("compile", e))?;
    // Globals above the stack, as sharc_bench::interp does (deep recursion has room).
    let layout = sir::interp::Layout {
        dm_base: 0x0010_0000,
        ..Default::default()
    };
    let mut it = sir::Interp::with_layout(&m, layout);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = STEPS;
    if let Err(e) = it.call("_main", &[]) {
        let t = format!("{:?}", e);
        let class = if t.to_lowercase().contains("fuel") {
            "timeout"
        } else {
            "trap"
        };
        return Err(Fail(class, t));
    }
    let word = |it: &mut sir::Interp, n: &str| {
        it.read_global(n, 1)
            .map(|v| v[0])
            .ok_or_else(|| Fail("load", format!("no global {}", n)))
    };
    let crc = word(&mut it, "_bh_crc")?;
    let done = word(&mut it, "_bh_done")?;
    Ok(line(crc, done, STEPS - it.fuel))
}

// TRLC-LINKS: REQ-TC-052
/// Runs the command line; `None` for a usage error.
fn run(args: &[String]) -> Option<Result<String, Fail>> {
    let (cmd, path) = (args.first()?, args.get(1)?);
    let rest = &args[2..];
    match cmd.as_str() {
        "sim" => {
            let limit = match rest {
                [] => STEPS,
                [f, n] if f == "--steps" => n.parse().ok()?,
                _ => return None,
            };
            Some(sim(path, limit))
        }
        "interp" => {
            let opt = rest.iter().any(|a| a == "--opt");
            let cc: Vec<String> = rest.iter().filter(|a| *a != "--opt").cloned().collect();
            Some(interp(path, opt, &cc))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-052
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        None => {
            eprintln!("{}", USAGE);
            ExitCode::from(2)
        }
        Some(Ok(l)) => {
            println!("{}", l);
            ExitCode::SUCCESS
        }
        Some(Err(Fail(class, d))) => {
            println!("error: {}: {}", class, d);
            ExitCode::FAILURE
        }
    }
}
