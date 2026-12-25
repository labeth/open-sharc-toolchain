// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Compiler performance regression harness (README.md).
//!
//! Every kernel is a C file that defines `bench_init` (deterministic inputs), `bench_run` (the
//! measured work) and a float array `out` holding the results. sharc-cc compiles it, sharc-ld
//! links it with crt0 and libsharc-rt, and the `sharc` simulator runs it; the cycles are those
//! of `bench_init(); bench_run();` minus `bench_init();` alone (stalls included). Each run is
//! checked by three oracles:
//!
//! 1. the `sir` interpreter, unoptimised and optimised IR, bit for bit ([`interp`]);
//! 2. the same C built by the host C compiler for x86 with FTZ/DAZ and no contraction, bit for
//!    bit ([`host`]), for default builds;
//! 3. with `-ffast-math`, the in-order interpreter result within [`FAST_TOL`].
//!
//! [`budget`] holds the accepted cycles per kernel and flag set (`budgets.toml`) and the
//! generated table in docs/perf.md.

pub mod budget;
pub mod crash;
pub mod host;
pub mod libm;
pub mod sim;
pub mod simrun;

/// A benchmark kernel.
#[derive(Debug)]
pub struct Kernel {
    /// File name (unique; the key in `budgets.toml`).
    pub file: &'static str,
    pub src: &'static str,
    /// One line for the tables.
    pub what: &'static str,
    /// Words of `out` to compare.
    pub out: u32,
    /// Inner-loop units of one `bench_run`, and their name.
    pub units: u64,
    pub unit: &'static str,
    /// Whether the x86 build is an oracle for default builds: false for kernels whose results
    /// depend on SHARC-only arithmetic (`_Fract`, `__f40`, RECIPS/RSQRTS seeds).
    pub host: bool,
}

macro_rules! cc_bench {
    ($f:literal) => {
        include_str!(concat!("../../sharc-cc/tests/bench/", $f))
    };
}

/// The kernels. The first twelve are the project's DSP hot loops in
/// `crates/sharc-cc/tests/bench/` (also read by sharc-cc's code-size, determinism and
/// translation-validation tests and by sharc-wcet); the others are in `kernels/`.
pub const KERNELS: &[Kernel] = &[
    Kernel {
        file: "biquad_cascade.c",
        src: cc_bench!("biquad_cascade.c"),
        what: "biquad cascade (struct), 32 samples x 8 sections",
        out: 32 + 16,
        units: 32 * 8,
        unit: "section",
        host: true,
    },
    Kernel {
        file: "bq_block.c",
        src: cc_bench!("bq_block.c"),
        what: "bq_block (locals), 8 filters x 32 samples",
        out: 32 + 16,
        units: 8 * 32,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "svf_voices.c",
        src: cc_bench!("svf_voices.c"),
        what: "SVF tick, 16 voices x 32 samples",
        out: 32 + 32 + 1,
        units: 16 * 32,
        unit: "voice-sample",
        host: true,
    },
    Kernel {
        file: "fir_cab.c",
        src: cc_bench!("fir_cab.c"),
        what: "FIR float, 32 samples x 512 taps",
        out: 32,
        units: 32 * 512,
        unit: "tap",
        host: true,
    },
    Kernel {
        file: "fir_cab_pm.c",
        src: cc_bench!("fir_cab_pm.c"),
        what: "FIR float, 32 samples x 512 taps, coefficients in PM",
        out: 32,
        units: 32 * 512,
        unit: "tap",
        host: true,
    },
    Kernel {
        file: "node_mix.c",
        src: cc_bench!("node_mix.c"),
        what: "graph node: gain ramp + crossfade + accumulate, 24 nodes x 32",
        out: 32,
        units: 24 * 32,
        unit: "node-sample",
        host: true,
    },
    Kernel {
        file: "lstm_cell.c",
        src: cc_bench!("lstm_cell.c"),
        what: "LSTM H=16, 32 samples",
        out: 32 + 32,
        units: 32 * 64 * 17,
        unit: "gate MAC",
        host: true,
    },
    Kernel {
        file: "wavenet_layers.c",
        src: cc_bench!("wavenet_layers.c"),
        what: "WaveNet C=16 K=3, 4 layers x 32 frames",
        out: 32 + 16,
        units: 32 * 4 * (768 + 16 + 256),
        unit: "MAC",
        host: true,
    },
    Kernel {
        file: "conv_cmac.c",
        src: cc_bench!("conv_cmac.c"),
        what: "partitioned conv complex MAC, 64 partitions x 34 bins",
        out: 2 * 34,
        units: 64 * 34,
        unit: "bin-partition",
        host: true,
    },
    Kernel {
        file: "wn1x1.c",
        src: cc_bench!("wn1x1.c"),
        what: "WaveNet residual 1x1 alone, C=16, 32 frames",
        out: 32 * 16,
        units: 32 * 16 * 16,
        unit: "MAC",
        host: true,
    },
    Kernel {
        file: "wn1x1_pair.c",
        src: cc_bench!("wn1x1_pair.c"),
        what: "WaveNet 1x1, two channels per pass in C, paired weights in PM",
        out: 32 * 16,
        units: 32 * 16 * 16,
        unit: "MAC",
        host: true,
    },
    Kernel {
        file: "wn1x1_io.c",
        src: cc_bench!("wn1x1_io.c"),
        what: "WaveNet 1x1, input-major weights in PM",
        out: 32 * 16,
        units: 32 * 16 * 16,
        unit: "MAC",
        host: true,
    },
    Kernel {
        file: "fir128.c",
        src: include_str!("../kernels/fir128.c"),
        what: "FIR float, 128 taps, doubled history, 8 x 32 samples",
        out: 256,
        units: 256 * 128,
        unit: "tap",
        host: true,
    },
    Kernel {
        file: "chorus.c",
        src: include_str!("../kernels/chorus.c"),
        what: "chorus: modulated delay, linear interpolation, 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "shaper_os2.c",
        src: include_str!("../kernels/shaper_os2.c"),
        what: "waveshaper, 2x oversampled (polyphase FIRs), 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "shaper_os4.c",
        src: include_str!("../kernels/shaper_os4.c"),
        what: "waveshaper, 4x oversampled (polyphase FIRs), 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "nam_layer.c",
        src: include_str!("../kernels/nam_layer.c"),
        what: "NAM WaveNet layer, C=4 K=3 dilation 8, rational tanh, 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "fdn8.c",
        src: include_str!("../kernels/fdn8.c"),
        what: "FDN reverb, 8 lines, Hadamard mix, 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "piano_string.c",
        src: include_str!("../kernels/piano_string.c"),
        what:
            "piano waveguide strings: 4 notes x 3 strings, 12 dispersion allpasses, 8 x 32 samples",
        out: 256,
        units: 256 * 4 * 3,
        unit: "string-sample",
        host: true,
    },
    Kernel {
        file: "piano_longit.c",
        src: include_str!("../kernels/piano_longit.c"),
        what: "piano longitudinal modes: 2 notes x (16 + 12) resonators, 8 x 32 samples",
        out: 256,
        units: 256 * 2,
        unit: "voice-sample",
        host: true,
    },
    Kernel {
        file: "shaper_tanh.c",
        src: include_str!("../kernels/shaper_tanh.c"),
        what: "waveshaper 2x oversampled, tanhf (libm), 8 x 32 samples",
        out: 256,
        units: 256 * 2,
        unit: "tanh",
        host: true,
    },
    Kernel {
        file: "shaper_tanh_fast.c",
        src: include_str!("../kernels/shaper_tanh_fast.c"),
        what: "waveshaper 2x oversampled, tanhf_fast, 8 x 32 samples",
        out: 256,
        units: 256 * 2,
        unit: "tanh",
        host: true,
    },
    Kernel {
        file: "comp_db.c",
        src: include_str!("../kernels/comp_db.c"),
        what: "compressor, dB gain computer by log10f / expf (libm), 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "comp_db_fast.c",
        src: include_str!("../kernels/comp_db_fast.c"),
        what: "compressor, dB gain computer by gain_to_dbf / db_to_gainf, 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "osc_vibrato.c",
        src: include_str!("../kernels/osc_vibrato.c"),
        what: "2 sine voices, per-sample vibrato by exp2f / sinf (libm), 8 x 32 samples",
        out: 256,
        units: 256 * 2,
        unit: "voice-sample",
        host: true,
    },
    Kernel {
        file: "osc_vibrato_fast.c",
        src: include_str!("../kernels/osc_vibrato_fast.c"),
        what: "2 sine voices, per-sample vibrato by exp2f_fast / sin2pif_fast, 8 x 32 samples",
        out: 256,
        units: 256 * 2,
        unit: "voice-sample",
        host: true,
    },
    Kernel {
        file: "eq_setup.c",
        src: include_str!("../kernels/eq_setup.c"),
        what: "EQ, 8 peaking sections recomputed per block by powf / sinf / cosf, 8 x 32 samples",
        out: 256 + 40,
        units: 8 * 8,
        unit: "section set-up",
        host: true,
    },
    Kernel {
        file: "faust_schroeder.c",
        src: include_str!("../kernels/faust_schroeder.c"),
        what: "Faust: Schroeder reverb (4 combs, 2 allpasses), 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "faust_eqchain.c",
        src: include_str!("../kernels/faust_eqchain.c"),
        what: "Faust: high-pass, 2 peaking EQs, 4th-order low-pass, Moog ladder, 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "faust_comp.c",
        src: include_str!("../kernels/faust_comp.c"),
        what: "Faust: compressor, dB gain computer (log10f, powf), 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
    Kernel {
        file: "faust_string.c",
        src: include_str!("../kernels/faust_string.c"),
        what: "Faust: plucked-string waveguide (fractional delay, loss filter), 8 x 32 samples",
        out: 256,
        units: 256,
        unit: "sample",
        host: true,
    },
];

/// A kernel by file name.
// TRLC-LINKS: REQ-TC-071
pub fn kernel(file: &str) -> Option<&'static Kernel> {
    KERNELS.iter().find(|k| k.file == file)
}

/// A flag set the kernels are measured with.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Set {
    /// Default build (`-O2`).
    O2,
    /// `-ffast-math`.
    Fast,
    /// `-Os`.
    Os,
}

impl Set {
    pub const ALL: [Set; 3] = [Set::O2, Set::Fast, Set::Os];

    // TRLC-LINKS: REQ-TC-071
    /// The name in `budgets.toml` and on the command line.
    pub fn name(self) -> &'static str {
        match self {
            Set::O2 => "O2",
            Set::Fast => "fast",
            Set::Os => "Os",
        }
    }

    // TRLC-LINKS: REQ-TC-071
    pub fn parse(s: &str) -> Option<Set> {
        Set::ALL.into_iter().find(|x| x.name() == s)
    }

    // TRLC-LINKS: REQ-TC-071
    /// Compiler options of this set (`SHARC_BENCH_CIRCBUF=1`: with `-fcircbuf`, to measure
    /// the DAG circular buffers against the default, ADR-TC-CIRCBUF;
    /// `SHARC_BENCH_NO_INDEX_SPANS=1`: with `-fno-index-spans`; `SHARC_BENCH_SPLIT_STREAMS=1`:
    /// with `-fsplit-streams`; `SHARC_BENCH_WCET_SAFE=1`: with `-fwcet-safe`, the build of
    /// firmware whose budget is the worst case).
    pub fn opts(self) -> sharc_cc::driver::Opts {
        let knob = |name: &str| std::env::var_os(name).is_some_and(|v| v != "0");
        sharc_cc::driver::Opts {
            fast_math: self == Set::Fast,
            opt_size: self == Set::Os,
            circbuf: knob("SHARC_BENCH_CIRCBUF"),
            split_streams: knob("SHARC_BENCH_SPLIT_STREAMS"),
            no_index_spans: knob("SHARC_BENCH_NO_INDEX_SPANS"),
            wcet_safe: knob("SHARC_BENCH_WCET_SAFE"),
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-071
    /// Whether results must equal the in-order interpreter (and the host build) bit for bit.
    pub fn bit_exact(self) -> bool {
        self != Set::Fast
    }
}

/// Largest difference of a `-ffast-math` result from the in-order interpreter result,
/// relative to the largest output magnitude (reassociated reductions; each reduction alone
/// stays within 2 (n - 1) 2^-24 of its magnitude sum, sharc-cc tests/fast_math.rs, but filter
/// states feed differences back).
pub const FAST_TOL: f64 = 1e-4;

// TRLC-LINKS: REQ-TC-071
fn lower((src, name): (&str, &str), (opt, fast): (bool, bool)) -> Result<sir::Module, String> {
    let tu = cfront::parse(src, name, &cfront::Options::default()).map_err(|d| {
        d.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join("\n")
    })?;
    let mut m = cfront::lower::lower_opts(&tu, false, fast).map_err(|e| e.to_string())?;
    sir::verify_module(&m).map_err(|e| e.to_string())?;
    if opt {
        sir::opt::optimize(&mut m);
        sir::verify_module(&m).map_err(|e| format!("after opt: {}", e))?;
    }
    Ok(m)
}

/// `out[..words]` after `bench_init(); bench_run();` in the `sir` interpreter.
// TRLC-LINKS: REQ-TC-071
pub fn interp(
    (src, name): (&str, &str),
    words: u32,
    (opt, fast): (bool, bool),
) -> Result<Vec<u32>, String> {
    let unit = libm::with_libm(src);
    let m = lower((&unit, name), (opt, fast))?;
    // The default layout leaves 32K words between the globals and the stack top, and the
    // stack grows down into them unchecked; some kernels need more, so the globals go above
    // the stack here (addresses do not affect the results).
    let layout = sir::interp::Layout {
        dm_base: 0x0010_0000,
        ..Default::default()
    };
    let mut it = sir::Interp::with_layout(&m, layout);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 1_000_000_000;
    for f in ["_bench_init", "_bench_run"] {
        it.call(f, &[])
            .map_err(|e| format!("interp {}: {:?}", f, e))?;
    }
    it.read_global("_out", words)
        .ok_or_else(|| "no global _out".to_string())
}

// TRLC-LINKS: REQ-TC-150, REQ-TC-151
/// `out[..words]` after `bench_init(); bench_run();` in the `sir` interpreter, for a kernel of
/// C sources and `.sir` modules (the SIR path of a Faust program), with the modules' promises
/// checked ([`sir::Interp::enable_fact_checks`]): a broken one is an error.
pub fn interp_checked(
    sources: &[(&str, &str)],
    words: u32,
    fast: bool,
) -> Result<Vec<u32>, String> {
    let mut m = sir::Module::default();
    for &(src, name) in sources {
        let part = lower_part((src, name), fast)?;
        link_part(&mut m, part).map_err(|e| format!("{}: {}", name, e))?;
    }
    keep_undefined_externs(&mut m);
    sir::verify_module(&m).map_err(|e| e.to_string())?;
    let layout = sir::interp::Layout {
        dm_base: 0x0010_0000,
        ..Default::default()
    };
    let mut it = sir::Interp::with_layout(&m, layout);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 4_000_000_000;
    it.enable_fact_checks();
    for f in ["_bench_init", "_bench_run"] {
        it.call(f, &[])
            .map_err(|e| format!("interp {}: {:?}", f, e))?;
    }
    it.read_global("_out", words)
        .ok_or_else(|| "no global _out".to_string())
}

// TRLC-LINKS: REQ-TC-151
/// One source as sir: a `.sir` module with the driver's meaning of `.sir` input
/// ([`sharc_cc::sirin`]), or C lowered by cfront.
fn lower_part((src, name): (&str, &str), fast: bool) -> Result<sir::Module, String> {
    if !name.ends_with(".sir") {
        return lower((&libm::with_libm(src), name), (false, fast));
    }
    let mut k = sir::parse_module(src).map_err(|e| format!("{}: {}", name, e))?;
    let o = sharc_cc::driver::Opts {
        fast_math: fast,
        ..Default::default()
    };
    sharc_cc::sirin::apply(&mut k, &o).map_err(|e| format!("{}: {}", name, e))?;
    Ok(k)
}

// TRLC-LINKS: REQ-TC-151
/// Links `part` into `m`. A symbol defined twice is an error unless both definitions are the
/// same text (inline helpers of the C headers that the C sources and a `.sir` module's library
/// wrappers both bring); the first is kept.
fn link_part(m: &mut sir::Module, part: sir::Module) -> Result<(), String> {
    link_globals(m, part.globals)?;
    link_funcs(m, part.funcs)?;
    m.externs.extend(part.externs);
    m.asm.extend(part.asm);
    Ok(())
}

// TRLC-LINKS: REQ-TC-151
/// The globals of [`link_part`].
fn link_globals(m: &mut sir::Module, globals: Vec<sir::Global>) -> Result<(), String> {
    for g in globals {
        match m.global(&g.name) {
            None => m.globals.push(g),
            Some(o) => same_definition(&o.name, (format!("{:?}", o), format!("{:?}", g)))?,
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-151
/// The functions of [`link_part`].
fn link_funcs(m: &mut sir::Module, funcs: Vec<sir::Function>) -> Result<(), String> {
    for f in funcs {
        match m.func(&f.name) {
            None => m.funcs.push(f),
            Some(o) => same_definition(&o.name, (o.to_string(), f.to_string()))?,
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-151
/// Ok when the two texts of `name`'s definitions are the same.
fn same_definition(name: &str, (a, b): (String, String)) -> Result<(), String> {
    if a == b {
        return Ok(());
    }
    Err(format!("@{} defined twice", name))
}

// TRLC-LINKS: REQ-TC-151
/// Keeps one declaration of each extern the linked module does not define.
fn keep_undefined_externs(m: &mut sir::Module) {
    let mut seen = std::collections::BTreeSet::new();
    let externs: Vec<sir::Extern> = m
        .externs
        .iter()
        .filter(|e| {
            let n = match e {
                sir::Extern::Func(n, _) | sir::Extern::Data(n, _) => n,
            };
            m.func(n).is_none() && m.global(n).is_none() && seen.insert(n.clone())
        })
        .cloned()
        .collect();
    m.externs = externs;
}

// TRLC-LINKS: REQ-TC-071, REQ-TC-052
/// The first differing word of two results, described.
pub fn first_diff(a: &[u32], b: &[u32]) -> Option<String> {
    if a.len() != b.len() {
        return Some(format!("lengths {} and {}", a.len(), b.len()));
    }
    a.iter().zip(b).position(|(x, y)| x != y).map(|i| {
        format!(
            "out[{}]: {:#010x} ({:e}) vs {:#010x} ({:e})",
            i,
            a[i],
            f32::from_bits(a[i]),
            b[i],
            f32::from_bits(b[i])
        )
    })
}

// TRLC-LINKS: REQ-TC-071
/// The largest of `values`, at least `floor`, and NaN as soon as one of them is (`f64::max` would
/// drop it, and a result that is no number would count as a perfect one).
fn largest(floor: f64, values: impl Iterator<Item = f64>) -> f64 {
    values.fold(floor, |m, v| if m.is_nan() || v <= m { m } else { v })
}

// TRLC-LINKS: REQ-TC-071
/// Largest difference relative to the largest magnitude of `want`; not finite when a word of
/// either is not, and when they differ in length.
pub fn rel_diff(want: &[u32], got: &[u32]) -> f64 {
    let f = |w: &u32| f64::from(f32::from_bits(*w));
    let scale = largest(1e-30, want.iter().map(|w| f(w).abs()));
    if want.len() != got.len() || !scale.is_finite() {
        return f64::NAN;
    }
    let pairs = want.iter().zip(got);
    largest(0.0, pairs.map(|(a, b)| (f(a) - f(b)).abs() / scale))
}

/// A checked measurement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Measured {
    /// Simulator cycles of `bench_run()`.
    pub cycles: u64,
    /// Executed instructions of `bench_run()` that access the stack.
    pub stack: u64,
    /// The programs measured (sim::program_id).
    pub code: u64,
}

/// Measures `k` with `set`, checking every oracle that applies: the interpreter (unoptimised
/// and optimised IR agree; bit for bit with the simulator, or within [`FAST_TOL`] with
/// `-ffast-math`) and, for bit-exact sets and `k.host`, the x86 build bit for bit.
// TRLC-LINKS: REQ-TC-071, REQ-TC-070
pub fn check(k: &Kernel, set: Set) -> Result<Measured, String> {
    check_on(k, set, sharc_isa::target::Cpu::default())
}

/// [`check`] compiled for and run on `cpu` (`sharc-bench --all --cpu`).
// TRLC-LINKS: REQ-TC-071, REQ-TC-070, REQ-TC-1330
pub fn check_on(k: &Kernel, set: Set, cpu: sharc_isa::target::Cpu) -> Result<Measured, String> {
    let fast = set == Set::Fast;
    let want = interp((k.src, k.file), k.out, (false, fast))?;
    let want_opt = interp((k.src, k.file), k.out, (true, fast))?;
    if let Some(d) = first_diff(&want, &want_opt) {
        return Err(format!("interp unopt vs opt: {}", d));
    }
    let o = sharc_cc::driver::Opts { cpu, ..set.opts() };
    let run = sim::run((k.src, k.file), (k.out, 0), &o)?;
    if set.bit_exact() {
        check_exact(k, &want, &run.out)?;
    } else {
        check_fast(&want, &run.out)?;
    }
    Ok(Measured {
        cycles: run.cycles,
        stack: run.stack,
        code: run.code,
    })
}

// TRLC-LINKS: REQ-TC-071, REQ-TC-052
/// A `-ffast-math` result within [`FAST_TOL`] of the interpreter's.
fn check_fast(want: &[u32], out: &[u32]) -> Result<(), String> {
    let err = rel_diff(want, out);
    if err.is_nan() || err > FAST_TOL {
        return Err(format!("fast-math result off by {:e} (relative)", err));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-071, REQ-TC-052
/// A bit-exact result: the interpreter's, and for `k.host` the x86 build's.
fn check_exact(k: &Kernel, want: &[u32], out: &[u32]) -> Result<(), String> {
    if let Some(d) = first_diff(want, out) {
        return Err(format!("interp vs simulator: {}", d));
    }
    if !k.host {
        return Ok(());
    }
    let x86 = host::run(k.src, k.file, k.out)?;
    match first_diff(&x86, out) {
        Some(d) => Err(format!("x86 vs simulator: {}", d)),
        None => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-071
/// Runs `f` over `items` on up to `threads` threads; results in item order.
pub fn parallel<T: Sync, R: Send>(
    items: &[T],
    threads: usize,
    f: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Mutex;
    let next = AtomicUsize::new(0);
    let res: Mutex<Vec<Option<R>>> = Mutex::new((0..items.len()).map(|_| None).collect());
    std::thread::scope(|sc| {
        for _ in 0..threads.clamp(1, items.len().max(1)) {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(it) = items.get(i) else { break };
                let r = f(it);
                res.lock().unwrap()[i] = Some(r);
            });
        }
    });
    res.into_inner()
        .unwrap()
        .into_iter()
        .map(|r| r.expect("every item ran"))
        .collect()
}

// TRLC-LINKS: REQ-TC-071, REQ-TC-1330
/// The kernels `SHARC_BENCH_ONLY=a.c,b.c` (or the older `SHARC_CC_BENCH_ONLY`) names, else
/// all of them.
pub fn selected() -> Vec<&'static Kernel> {
    let only = std::env::var("SHARC_BENCH_ONLY")
        .or_else(|_| std::env::var("SHARC_CC_BENCH_ONLY"))
        .ok();
    KERNELS
        .iter()
        .filter(|k| {
            only.as_ref()
                .is_none_or(|o| o.split(',').any(|f| f == k.file))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-071
/// Worker threads: `SHARC_BENCH_THREADS`, else the available parallelism.
pub fn threads() -> usize {
    std::env::var("SHARC_BENCH_THREADS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, |n| n.get()))
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-071
    #[test]
    fn a_result_that_is_no_number_is_no_match() {
        let words = |v: &[f32]| v.iter().map(|x| x.to_bits()).collect::<Vec<_>>();
        let want = words(&[1.0, -4.0, 2.0]);
        assert_eq!(rel_diff(&want, &want), 0.0);
        assert_eq!(rel_diff(&want, &words(&[1.0, -4.0, 3.0])), 0.25);
        assert!(check_fast(&want, &want).is_ok());
        let nan = f32::NAN;
        for wrong in [
            words(&[nan, -4.0, 2.0]),
            words(&[nan, nan, nan]),
            words(&[1.0, -4.0, nan]),
            words(&[1.0, f32::INFINITY, 2.0]),
            words(&[1.0, -4.0]),
            words(&[1.0, -4.0, 2.1]),
        ] {
            assert!(check_fast(&want, &wrong).is_err(), "{wrong:x?}");
            assert!(check_fast(&wrong, &want).is_err(), "{wrong:x?}");
        }
    }
}
