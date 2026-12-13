//! Soundness harness: run an image in the `sharc` simulator, measure the cycles of every call
//! of one function (first instruction to the return), and compare with the static bound.

#![allow(dead_code)]

use sharc::{NullBus, Sharc};
use sharc_obj::{Object, Width};
use sharc_wcet::{analyze, annot::Annotations, image::Image, Config, Report};

pub fn load(exe: &Object) -> Sharc {
    let mut s = Sharc::new(450_000_000);
    for sec in &exe.sections {
        if sec.flags.nobits || sec.data.is_empty() || !sec.flags.alloc {
            continue;
        }
        match sec.width {
            Width::W48 => s.load_pm48(sec.addr, &sec.data).unwrap(),
            Width::W32 => {
                let w: Vec<u32> = sec.data.iter().map(|x| *x as u32).collect();
                s.write_dm32(sec.addr, &w).unwrap()
            }
            w => panic!("section {} width {:?}", sec.name, w),
        }
    }
    s
}

pub fn sym(exe: &Object, n: &str) -> u32 {
    exe.symbols
        .iter()
        .find(|s| s.name == n)
        .unwrap_or_else(|| panic!("no symbol {n}"))
        .value
}

/// The calls of a function being measured: (return address, I7 at entry, cycles at entry)
/// of the active ones, and the cycles of the finished ones.
#[derive(Default)]
struct Calls {
    open: Vec<(u32, u32, u64)>,
    done: Vec<u64>,
}

impl Calls {
    /// The calls that return at `pc` (with the stack above their entry) end.
    fn returns(&mut self, (pc, i7): (u32, u32), cycles: u64) {
        while let Some(&(ret, i7e, c0)) = self.open.last() {
            if pc != ret || i7 <= i7e {
                break;
            }
            self.done.push(cycles - c0);
            self.open.pop();
        }
    }
}

/// Runs from `start` until the core idles; returns the cycles of each call of `func` (from its
/// entry to the instruction its return lands on).
pub fn measure_calls(s: &mut Sharc, (start, func): (u32, u32), max_steps: u64) -> Vec<u64> {
    s.core.pc = start;
    let mut bus = NullBus;
    let mut calls = Calls::default();
    let mut cycles = 0u64;
    let mut steps = 0;
    while !s.core.idle {
        let pc = s.core.pc;
        calls.returns((pc, s.core.dag.i[7]), cycles);
        if pc == func {
            // ABI frame: return address - 1 at I6 - 1 (docs/abi.md)
            let i6 = s.core.dag.i[6];
            let ret = s.read_dm32(i6 - 1).unwrap().wrapping_add(1);
            calls.open.push((ret, s.core.dag.i[7], cycles));
        }
        cycles += s
            .step(&mut bus)
            .unwrap_or_else(|e| panic!("stopped {e:?} at {pc:#x}")) as u64;
        steps += 1;
        assert!(steps < max_steps, "timeout at {:#x}", s.core.pc);
    }
    calls.done
}

/// The bound of `func` with annotation text `ann`.
pub fn bound(exe: &Object, (func, ann): (&str, &str), cfg: &Config) -> Report {
    if let Some(d) = std::env::var_os("SHARC_WCET_DUMP") {
        let p = std::path::Path::new(&d).join(format!("{func}-{}.elf", exe.sections.len()));
        let _ = std::fs::write(p, exe.to_bytes());
    }
    let im = Image::from_object(exe).unwrap();
    let a = Annotations::parse(ann, &im).unwrap();
    analyze((&im, &a), func, cfg).unwrap()
}

/// Asserts bound >= measured for every call; returns (bound, worst measured).
pub fn check(name: &str, r: &Report, measured: &[u64]) -> (u64, u64) {
    assert!(!measured.is_empty(), "{name}: never called");
    let m = *measured.iter().max().unwrap();
    let b = r
        .wcet
        .unwrap_or_else(|| panic!("{name}: UNBOUNDED: {:?}", r.unbounded));
    eprintln!(
        "{name}: bound {b}, measured {m}, ratio {:.3}",
        b as f64 / m as f64
    );
    assert!(b >= m, "{name}: measured {m} > bound {b}");
    (b, m)
}

/// Assembles and links `(name, text)` sources for the ADSP-21469 memory map.
pub fn link_asm(files: &[(&str, &str)]) -> Object {
    let mut inputs = vec![];
    for &(name, text) in files {
        let (obj, d) = sharc_as::assemble_str(name, text, &sharc_as::Options::default());
        let obj = obj.unwrap_or_else(|| panic!("{name}: {}", d.errors.join("\n")));
        inputs.push(sharc_ld::Input {
            name: name.into(),
            obj,
        });
    }
    let mem =
        sharc_ld::memory::MemoryMap::parse(include_str!("../../../sharc-ld/mem/adsp21469.mem"))
            .unwrap();
    sharc_ld::link(&inputs, &mem, &sharc_ld::Options::default())
        .unwrap()
        .exe
}
