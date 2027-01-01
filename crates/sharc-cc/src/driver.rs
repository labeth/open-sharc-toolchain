// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Command-line driver: compile (`-S`, `-c`), assemble and link with `libsharc-rt`.
//! `sharc-cc --help` prints [`USAGE`]:
//!
//! ```text
//! sharc-cc -S x.c [-o x.s]           C or .sir to assembly
//! sharc-cc -c x.c [-o x.o]           ... and assemble (sharc-as)
//! sharc-cc a.c b.o c.s -o prog.elf   compile/assemble as needed and link with crt0 and the
//!                                    run-time library on the default ADSP-21469 memory map
//! options: -mcpu=adsp-2146x (default) | adsp-2137x | adsp-21489 | adsp-2156x,
//!          -I dir, -D name[=value], -O0 | -Os | -O2, -fno-unroll-loops, -fno-version-loops,
//!          -fno-inline-functions, -fno-simd, -fno-modulo-sched, -ffast-math,
//!          -fdouble=32|40|64 (-fdouble64), -flong-double=32|40, -fwcet-safe,
//!          -fkernel-cache=FILE, -fno-kernel-cache (the kernel search cache, crate::clockk),
//!          -fclock-profile-generate, -fclock-profile-use=FILE, -fno-clock-profile
//!          (crate::clockprof; a C or .sir input `X` is compiled with `X.clockprof` when that
//!          file exists and neither -fclock-profile-use nor -fno-clock-profile is given),
//!          --emit-sir,
//!          -nostdlib, -lm (libm even with -nostdlib), -T memfile,
//!          -Map file, -e entry, --read-within=DIR (what a source may read, cfront::reads),
//!          --whole-program, --units FILE (crate::wp), -fipa-ra (crate::ipra)
//! ```

mod gc;

/// What `sharc-cc --help` prints.
pub const USAGE: &str = "\
usage: sharc-cc -S x.c [-o x.s]           C or .sir to assembly
       sharc-cc -c x.c [-o x.o]           ... and assemble (sharc-as)
       sharc-cc a.c b.o c.s -o prog.elf   compile and assemble as needed, link with crt0 and
                                          libsharc-rt on the default memory map
  -mcpu=adsp-2146x (default) | adsp-2137x | adsp-21489 | adsp-2156x
  -I dir, -D name[=value], -T memfile, -Map file, -e entry, -nostdlib, -nostartfiles, -lm, -g
  --gc-sections                 discard unreachable C functions at final link
  -O2 (default: speed) | -Os (size) | -O0 (no optimiser: slow and large, to compare with; the
                                 run-time library is the same). -O, -O1 and -O3 are -O2
  -fno-unroll-loops, -fno-version-loops, -fno-inline-functions, -fno-simd,
  -fno-modulo-sched              one code-growing transformation off each
  -ffast-math                    quick float division: up to 3 units in the last place off in
                                 the simulator, 4 on a chip, so that int(a / b) of a whole
                                 quotient can come out one lower; x / 0 is NaN. Sums may be
                                 added in another order
  -fapprox-sqrt                  approximate float sqrt, relative error < 2^-21 for positive
                                 normals; strict special values. Independent of -ffast-math
  -fdouble=32|40|64              double is IEEE single (32, the default), the SHARC 40-bit
                                 extended float (40) or IEEE double (64; -fdouble64 too).
                                 long double follows it. Objects of different double formats
                                 do not link together (sharc-ld)
  -flong-double=32|40            long double's format, at least as wide as double's (else an
                                 error): -flong-double=40 with the default double
  -fwcet-safe                    keep the worst case of every loop: no clocked loop and no
                                 kernel, whatever SIR_CLOCK* or a clocking profile say
                                 (clocked loops are on by default, SIR_CLOCK=0 turns them
                                 off; their every-sample-fires cost is above the plain
                                 loop's). For factory and firmware builds. -fno-wcet-safe
                                 undoes it.
  -fclock-profile-generate       a profile run's build: every clocked loop keeps its kernel
                                 and its note names the key of its code
  -fclock-profile-use=FILE       weigh each clocked loop at the fire rate a profile run
                                 measured (a line measured on other code is ignored with a
                                 note). Without it a C or .sir input X uses X.clockprof
                                 when that file exists (sharc-bench writes it), with a note
  -fno-clock-profile             no clocking profile: X.clockprof and -fclock-profile-use
                                 ignored (clocked loops weighed without a measured rate)
  -fwcet-info                    also the constant loop counts in .wcet.loops
  -fkernel-cache=FILE            the kernel search cache in FILE; -fno-kernel-cache none.
                                 By default the clocked loops' kernel searches are kept per
                                 user ($XDG_CACHE_HOME or ~/.cache, sharc-cc/ksyn-cache), so
                                 a rebuild replays them; SIR_CLOCK_CACHE=FILE names another
                                 file, SIR_CLOCK_CACHE=0 none. The code is the same either way
  -fcircbuf, -fno-wrapped-rings, -fno-index-spans, -fipa-ra, -fno-ipa-ra
  -fsplit-streams                independent recurrences of a loop nest in nests of their own
                                 (off by default)
  --read-within=DIR              for sources from somebody else: inputs, all that they
                                 include (an asm in them too), -T and X.clockprof are read
                                 only from DIR and below; give it once for each folder. A
                                 link counts by the file it leads to. The headers of the
                                 compiler are there as always. Files named by -fprofile-use,
                                 -fclock-profile-use, --units and -fkernel-cache are not
                                 limited
  --emit-sir, --whole-program, --units FILE
";

use std::path::Path;

pub use cfront::{Files, FloatFormat, Reads};

/// The default memory description (crates/sharc-ld/mem/adsp21469.mem).
pub const DEFAULT_MEM: &str = sharc_ld::memory::ADSP21469;
/// The default memory description for SHARC+ (crates/sharc-ld/mem/adsp21569.mem).
pub const DEFAULT_MEM_PLUS: &str = sharc_ld::memory::ADSP21569;

/// The default memory description of a target.
pub fn default_mem(cpu: sharc_isa::target::Cpu) -> &'static str {
    cpu.chip().memory_map
}

/// The C predefined macros of the target beyond cfront's own: `__SHARC_PLUS__` and
/// `__ADSP2156x__` for SHARC+ (the run-time sources select their SHARC+ code with them);
/// `__FAST_MATH__` with `-ffast-math`, as GCC and Clang define it (`<math.h>` then makes
/// `fminf`/`fmaxf` the MIN/MAX instructions, which assume no NaN argument).
pub fn target_defines(o: &Opts) -> Vec<(String, Option<String>)> {
    let mut d = o.defines.clone();
    if o.fast_math {
        d.push(("__FAST_MATH__".into(), Some("1".into())));
    }
    let own = o.cpu.chip().c_macros.iter();
    let new = own.filter(|m| !sharc_isa::chip::default_macros().0.contains(m));
    d.extend(new.map(|m| (m.to_string(), Some("1".into()))));
    if !o.cpu.external_simd() {
        d.push(("__SHARC_INTERNAL_SIMD__".into(), Some("1".into())));
    }
    d
}

// TRLC-LINKS: REQ-TC-091
/// The default target's part macros that are not the target's.
pub fn target_undefines(o: &Opts) -> Vec<String> {
    let default = sharc_isa::chip::default_macros().0.iter();
    let other = default.filter(|m| !o.cpu.chip().c_macros.contains(m));
    other.map(|m| m.to_string()).collect()
}

/// Parsed options.
#[derive(Default, Debug, Clone)]
pub struct Opts {
    pub inputs: Vec<String>,
    pub output: Option<String>,
    pub emit_sir: bool,
    pub asm_only: bool,
    pub compile_only: bool,
    pub include_dirs: Vec<String>,
    pub defines: Vec<(String, Option<String>)>,
    /// `-fdouble=32|40|64` (`-fdouble64` is `-fdouble=64`): the format of `double`, IEEE single
    /// by default. The last one given wins.
    pub double: FloatFormat,
    pub nostdlib: bool,
    /// `-nostartfiles`: the run-time library without its start-up code and vector table (the
    /// program brings its own).
    pub nostartfiles: bool,
    /// `-lm`: link the libm members (lazily) even with `-nostdlib`; without `-nostdlib` they
    /// are always offered.
    pub libm: bool,
    pub memfile: Option<String>,
    pub map: Option<String>,
    pub entry: Option<String>,
    /// Discard unreachable functions before archive member selection.
    pub gc_sections: bool,
    /// `-g`: emit `.loc` line information (DWARF line table via sharc-as).
    pub debug: bool,
    /// Arrays inside other objects are marked in the `sir` (cfront `Lowering::array_marks`): for
    /// a check of memory accesses, not for code. No option sets it.
    pub array_marks: bool,
    /// `-ffast-math`: `float` division by RECIPS and two Newton steps (not correctly
    /// rounded: at most 4 ulp for any seed table of the documented 8-bit accuracy, 3 with
    /// the simulator's; the exact bits depend on the silicon's table, tests/fdiv_bound.rs).
    pub fast_math: bool,
    /// Independent opt-in for bounded-error binary32 square root (not correct rounding).
    pub approx_sqrt: bool,
    /// `-flong-double=32|40`: the format of `long double`; without it, that of `double`. It may
    /// not be narrower than `double` (cfront::Options::float_formats: an error).
    pub long_double: Option<FloatFormat>,
    /// `-Os`: optimise for size by default (functions marked `hot` or
    /// `__attribute__((optimize("O2")))` still for speed); `-O2` (the default) the reverse.
    pub opt_size: bool,
    /// `-O0`: no optimiser, and of code generation only what the machine needs: slow code to
    /// compare the optimised code with.
    pub no_opt: bool,
    /// `-fno-unroll-loops`, `-fno-version-loops`, `-fno-inline-functions`, `-fno-simd`,
    /// `-fno-modulo-sched`: one code-growing transformation off each (for `-O2` code).
    pub no_unroll: bool,
    pub no_version: bool,
    pub no_inline: bool,
    pub no_simd: bool,
    pub no_pipeline: bool,
    /// `-fcircbuf`: ring-buffer idioms to `circ` values (sir `ring_idioms`, `wrapped_rings`)
    /// in DAG circular buffers; off by default (ADR-TC-CIRCBUF-IDIOMS).
    pub circbuf: bool,
    /// `-fsplit-streams`: a loop nest that updates several independent recurrences (stereo
    /// channels, a filter bank) becomes one nest per stream, under a run-time test where the
    /// streams' memory is not disjoint by construction (sir `split_streams`); off by default.
    pub split_streams: bool,
    /// `-finternal-pointers`: on a processor without SIMD accesses to external memory (the
    /// ADSP-2137x), a pointer of unknown origin points into internal memory (crate::extmem).
    pub internal_pointers: bool,
    /// `-fno-index-spans`: the loop memory passes ignore index value ranges (sir `span`:
    /// masks, remainders, clamps) and prove ring buffers disjoint from struct fields only
    /// with `-fcircbuf`, as before 2026-12 (owner decision D6 pending).
    pub no_index_spans: bool,
    /// `-fno-wrapped-rings`: without `-fcircbuf`, wrapped ring positions (sir
    /// `wrapped_rings`) stay as written; by default they become DAG circular buffers in a
    /// versioned copy (ADR-TC-RING-DEFAULT).
    pub no_wrapped_rings: bool,
    /// `-fwcet-info`: also the loop bounds the compiler found itself in `.wcet.loops`.
    pub wcet_info: bool,
    /// `-fdata-sections`: each object in a section of its own (crate::emit).
    pub data_sections: bool,
    /// `-fwcet-safe`: no transformation that lowers the average cost but raises the worst
    /// case above the plain pipeline's code: no loop is clocked, none bound to a kernel
    /// (sir `FuncAttrs::wcet_safe`, docs/design/clocking.md 4.25). For factory and firmware
    /// builds, whose timing budget is the worst case; `-fno-wcet-safe` undoes it. Off by
    /// default; it wins over the `SIR_CLOCK*` settings.
    pub wcet_safe: bool,
    /// `-fsearch-seed=N`: another, equally valid choice at the backend's heuristic ties
    /// (crate::seed); 0 (the default) is the normal output.
    pub search_seed: u64,
    /// `-fno-fill-return-slot`: leave the return's first delay slot a NOP (by default it
    /// takes the instruction before the return-address load).
    pub no_fill_ret_slot: bool,
    /// `-fdag-same-loads`: permit pre-modify loads of a DAG register through its own DAG
    /// (crate::dagsplit; off by default, the PGR does not allow them).
    pub dag_same_loads: bool,
    /// `-fprofile-use=FILE` (with `-fprofile-hot=N`, `-fprofile-hot-call=N`): speed for the
    /// functions the profile shows running, size for the others (crate::profile).
    pub profile: Option<crate::profile::Use>,
    /// `-Werror=profile`: a profile line naming a function this file lacks is an error.
    pub werror_profile: bool,
    /// `-fclock-profile-use=FILE`: the fires and samples a profile run measured per clocked
    /// loop, weighed by the gain decision (crate::clockprof, docs/design/clocking.md 4.30).
    pub clock_profile: Option<crate::clockprof::Profile>,
    /// `-fclock-profile-generate`: a profile run's build: every bound kernel kept, every
    /// loop recorded with the key of its code (crate::clockprof).
    pub clock_profile_generate: bool,
    /// `-fno-clock-profile`: no clocking profile, neither the one beside an input
    /// ([`beside_profile`]) nor `-fclock-profile-use`.
    pub no_clock_profile: bool,
    /// Hook flags enabled with `-f<flag>` (registered hooks, crate::hooks) and disabled with
    /// `-fno-<flag>`.
    pub flags: std::collections::BTreeSet<String>,
    pub no_flags: std::collections::BTreeSet<String>,
    /// `--whole-program` (`-fwhole-program`): the C inputs are compiled together, small
    /// functions inlined across files (crate::wp); each keeps its own output.
    pub whole_program: bool,
    /// `--units FILE`: further whole-program inputs, one per line with options of their own
    /// (crate::wp::read_units); implies `--whole-program`.
    pub units: Option<String>,
    /// `-fwhole-program-inline=N`: largest function (instructions after the clean-ups
    /// before inlining) another file may inline (crate::wp); default `sir::opt::INLINE_MAX`.
    pub wp_inline_max: Option<usize>,
    /// `-mcpu=`: the target processor (sharc_isa::target), the ADSP-2146x by default. For
    /// SHARC+ the code is the 2146x code (the instruction set is a superset) scheduled with
    /// the SHARC+ timing model, linked with the SHARC+ run-time library on the ADSP-21569
    /// memory map.
    pub cpu: sharc_isa::target::Cpu,
    /// `-fipa-ra` / `-fno-ipa-ra`: callers know what their compiled callees write
    /// (crate::ipra). Default: on with `--whole-program`, off for a single file.
    pub ipa_ra: Option<bool>,
    /// `-mno-f1-loops`: SHARC+ counter loops stay E2-active (an eleven-cycle flush at every
    /// exit); by default the assembler marks the loops that may run F1-active `(F)`
    /// (sharc_as::loops rule F, PRM 4-37).
    pub no_f1_loops: bool,
    /// `-fkernel-cache=FILE` (`Some(Some(FILE))`) or `-fno-kernel-cache` (`Some(None)`): the
    /// kernel search cache of the `sharc-cc` command over `SIR_CLOCK_CACHE` and the
    /// per-user default (crate::clockk, docs/design/clocking.md 4.25).
    pub kernel_cache: Option<Option<String>>,
    /// The files that are read: inputs, what they include (an `asm` in them too), `-T` and the
    /// profile beside a source. `--read-within=DIR` limits them to folders; callers that hold
    /// their sources in memory (crates/sharc-embed) give those.
    pub reads: Reads,
}

impl Opts {
    // TRLC-LINKS: REQ-TC-1460
    /// The floating data model as cfront takes it (the rest default): `double` and the
    /// `long double` option.
    pub fn cfront_float_options(&self) -> cfront::Options {
        cfront::Options {
            double: self.double,
            long_double: self.long_double,
            ..Default::default()
        }
    }

    /// Whether per-callee clobber sets are used (`-fipa-ra`, crate::ipra).
    pub fn ipa_ra(&self) -> bool {
        self.ipa_ra.unwrap_or(self.whole_program)
    }
}

/// The options without a value: each flag and how it sets [`Opts`].
#[allow(clippy::type_complexity)]
const FLAGS: &[(&[&str], fn(&mut Opts, &str))] = &[
    (&["-S"], |o, _| o.asm_only = true),
    (&["-c"], |o, _| o.compile_only = true),
    (&["--emit-sir"], |o, _| o.emit_sir = true),
    (&["-fdouble64", "-fdouble=64"], |o, _| {
        o.double = FloatFormat::F64
    }),
    (&["-fdouble=40"], |o, _| o.double = FloatFormat::F40),
    (&["-fdouble=32"], |o, _| o.double = FloatFormat::F32),
    (&["-nostdlib"], |o, _| o.nostdlib = true),
    (&["-nostartfiles"], |o, _| o.nostartfiles = true),
    (&["--gc-sections"], |o, _| o.gc_sections = true),
    (&["-lm"], |o, _| o.libm = true),
    (&["-g"], |o, _| o.debug = true),
    (&["-ffast-math"], |o, _| o.fast_math = true),
    (&["-fapprox-sqrt"], |o, _| o.approx_sqrt = true),
    (&["-fno-approx-sqrt"], |o, _| o.approx_sqrt = false),
    (&["-flong-double=40"], |o, _| {
        o.long_double = Some(FloatFormat::F40)
    }),
    (&["-flong-double=32"], |o, _| {
        o.long_double = Some(FloatFormat::F32)
    }),
    (&["-Os", "-Oz"], |o, _| {
        (o.opt_size, o.no_opt) = (true, false)
    }),
    (&["-fno-unroll-loops"], |o, _| o.no_unroll = true),
    (&["-fno-version-loops"], |o, _| o.no_version = true),
    (&["-fno-inline-functions"], |o, _| o.no_inline = true),
    (&["-fno-simd", "-fno-tree-vectorize"], |o, _| {
        o.no_simd = true
    }),
    (&["-fno-modulo-sched", "-fno-software-pipeline"], |o, _| {
        o.no_pipeline = true
    }),
    (&["-fwcet-info"], |o, _| o.wcet_info = true),
    (&["-fdata-sections"], |o, _| o.data_sections = true),
    (&["-fwcet-safe", "-fno-wcet-safe"], |o, a| {
        o.wcet_safe = a == "-fwcet-safe"
    }),
    (&["-fcircbuf"], |o, _| o.circbuf = true),
    (
        &["-finternal-pointers", "-fno-internal-pointers"],
        |o, a| o.internal_pointers = a == "-finternal-pointers",
    ),
    (&["-fsplit-streams", "-fno-split-streams"], |o, a| {
        o.split_streams = a == "-fsplit-streams"
    }),
    (&["-fwrapped-rings", "-fno-wrapped-rings"], |o, a| {
        o.no_wrapped_rings = a.starts_with("-fno-")
    }),
    (&["-findex-spans", "-fno-index-spans"], |o, a| {
        o.no_index_spans = a.starts_with("-fno-")
    }),
    (&["-ffill-return-slot"], |o, _| o.no_fill_ret_slot = false),
    (&["-fno-fill-return-slot"], |o, _| o.no_fill_ret_slot = true),
    (&["-mf1-loops"], |o, _| o.no_f1_loops = false),
    (&["-mno-f1-loops"], |o, _| o.no_f1_loops = true),
    (&["-fdag-same-loads", "-fno-dag-same-loads"], |o, a| {
        o.dag_same_loads = a == "-fdag-same-loads"
    }),
    (&["-fipa-ra", "-fno-ipa-ra"], |o, a| {
        o.ipa_ra = Some(a == "-fipa-ra")
    }),
    (&["-Werror=profile"], |o, _| o.werror_profile = true),
    (
        &["-fclock-profile-generate", "-fno-clock-profile-generate"],
        |o, a| o.clock_profile_generate = a == "-fclock-profile-generate",
    ),
    (&["-fclock-profile", "-fno-clock-profile"], |o, a| {
        o.no_clock_profile = a == "-fno-clock-profile"
    }),
    (&["--whole-program", "-fwhole-program"], |o, _| {
        o.whole_program = true
    }),
    (&["-fno-whole-program"], |o, _| o.whole_program = false),
    (&["-fno-kernel-cache"], |o, _| o.kernel_cache = Some(None)),
    (&["-O0"], |o, _| (o.opt_size, o.no_opt) = (false, true)),
    (&["-O", "-O1", "-O2", "-O3"], |o, _| {
        (o.opt_size, o.no_opt) = (false, false)
    }),
];

/// Sets the option of `a` when it is one of [`FLAGS`].
fn set_flag(o: &mut Opts, a: &str) -> bool {
    FLAGS
        .iter()
        .find(|(names, _)| names.contains(&a))
        .map(|(_, set)| set(o, a))
        .is_some()
}

/// The profile settings of `o`, created with the default hotness threshold 1.
fn profile_use(o: &mut Opts) -> &mut crate::profile::Use {
    o.profile.get_or_insert_with(|| crate::profile::Use {
        hot: 1,
        ..Default::default()
    })
}

/// Options followed by a value (the next argument): how each stores it.
#[allow(clippy::type_complexity)]
const VALUE_OPTS: &[(&str, fn(&mut Opts, String))] = &[
    ("-o", |o, v| o.output = Some(v)),
    ("-T", |o, v| o.memfile = Some(v)),
    ("-Map", |o, v| o.map = Some(v)),
    ("-e", |o, v| o.entry = Some(v)),
    ("-I", |o, v| o.include_dirs.push(v)),
    ("-D", |o, v| o.defines.push(split_define(&v))),
    ("--units", |o, v| {
        o.units = Some(v);
        o.whole_program = true;
    }),
];

/// Options with a value after a prefix (`-fprofile-hot=N`): the prefix and the setter, which
/// gets the whole argument.
#[allow(clippy::type_complexity)]
const PREFIX_OPTS: &[(&str, fn(&mut Opts, &str) -> Result<(), String>)] = &[
    ("-fprofile-use=", opt_profile_use),
    ("-fclock-profile-use=", opt_clock_profile_use),
    ("-fprofile-hot=", opt_profile_hot),
    ("-fprofile-hot-call=", opt_profile_hot_call),
    ("-fwhole-program-inline=", opt_wp_inline),
    ("-fsearch-seed=", opt_search_seed),
    ("-fkernel-cache=", opt_kernel_cache),
    ("--read-within=", opt_read_within),
];

/// The number after `prefix` in argument `s`; the error names it as `what`.
// TRLC-LINKS: REQ-TC-226
fn num_after<T: std::str::FromStr>(s: &str, prefix: &str, what: &str) -> Result<T, String> {
    s[prefix.len()..]
        .parse()
        .map_err(|_| format!("bad {} in {}", what, s))
}

/// `-fprofile-use=FILE`: reads and parses the profile.
// TRLC-LINKS: REQ-TC-391
fn opt_profile_use(o: &mut Opts, s: &str) -> Result<(), String> {
    let path = &s["-fprofile-use=".len()..];
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read profile {}: {}", path, e))?;
    let p = crate::profile::Profile::parse(&text).map_err(|e| format!("{}: {}", path, e))?;
    let u = profile_use(o);
    u.profile = p;
    u.loaded = true;
    Ok(())
}

/// `-fclock-profile-use=FILE`: reads and parses the clocking profile.
// TRLC-LINKS: REQ-TC-1021
fn opt_clock_profile_use(o: &mut Opts, s: &str) -> Result<(), String> {
    let path = &s["-fclock-profile-use=".len()..];
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read clock profile {}: {}", path, e))?;
    let p = crate::clockprof::Profile::parse(&text).map_err(|e| format!("{}: {}", path, e))?;
    o.clock_profile = Some(p);
    Ok(())
}

/// `--read-within=DIR`: one more folder that files are read from, and from no other.
// TRLC-LINKS: REQ-TC-1640
fn opt_read_within(o: &mut Opts, s: &str) -> Result<(), String> {
    let dir = &s["--read-within=".len()..];
    let allowed = o.reads.allow(Path::new(dir));
    allowed.map_err(|e| format!("--read-within: {dir}: {e}"))
}

/// `-fprofile-hot=N`.
// TRLC-LINKS: REQ-TC-391
fn opt_profile_hot(o: &mut Opts, s: &str) -> Result<(), String> {
    let n = num_after(s, "-fprofile-hot=", "number")?;
    profile_use(o).hot = n;
    Ok(())
}

/// `-fprofile-hot-call=N`.
// TRLC-LINKS: REQ-TC-391
fn opt_profile_hot_call(o: &mut Opts, s: &str) -> Result<(), String> {
    let n = num_after(s, "-fprofile-hot-call=", "number")?;
    profile_use(o).hot_call = Some(n);
    Ok(())
}

/// `-fwhole-program-inline=N`.
// TRLC-LINKS: REQ-TC-226
fn opt_wp_inline(o: &mut Opts, s: &str) -> Result<(), String> {
    o.wp_inline_max = Some(num_after(s, "-fwhole-program-inline=", "number")?);
    Ok(())
}

/// `-fkernel-cache=FILE`: the kernel search cache file.
// TRLC-LINKS: REQ-TC-1400
fn opt_kernel_cache(o: &mut Opts, s: &str) -> Result<(), String> {
    let file = &s["-fkernel-cache=".len()..];
    if file.is_empty() {
        return Err("-fkernel-cache= needs a file".into());
    }
    o.kernel_cache = Some(Some(file.to_string()));
    Ok(())
}

/// `-fsearch-seed=N`.
// TRLC-LINKS: REQ-TC-226
fn opt_search_seed(o: &mut Opts, s: &str) -> Result<(), String> {
    o.search_seed = num_after(s, "-fsearch-seed=", "seed")?;
    Ok(())
}

/// `-f<hook>` and `-fno-<hook>` of a hook flag; false for any other argument.
// TRLC-LINKS: REQ-TC-203
fn hook_opt(o: &mut Opts, s: &str) -> bool {
    if let Some(f) = s.strip_prefix("-fno-").filter(|f| hook_flag(f)) {
        o.no_flags.insert(f.to_string());
        return true;
    }
    if let Some(f) = s.strip_prefix("-f").filter(|f| hook_flag(f)) {
        o.flags.insert(f.to_string());
        return true;
    }
    false
}

/// One argument that is neither a flag nor an option with a separate value: a prefixed
/// option, a hook flag, `-Idir`, `-Dname`, or an input file.
// TRLC-LINKS: REQ-TC-226
fn parse_word(o: &mut Opts, s: &str) -> Result<(), String> {
    if let Some((_, set)) = PREFIX_OPTS.iter().find(|(p, _)| s.starts_with(p)) {
        return set(o, s);
    }
    if hook_opt(o, s) {
        return Ok(());
    }
    if let Some(d) = s.strip_prefix("-I") {
        o.include_dirs.push(d.to_string());
    } else if let Some(d) = s.strip_prefix("-D") {
        o.defines.push(split_define(d));
    } else if s.starts_with('-') {
        return Err(format!("unknown option {}", s));
    } else {
        o.inputs.push(s.to_string());
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-226
// ENGMODEL-LINKS: STATE-CCD-ARGS
pub fn parse_args(args: &[String]) -> Result<Opts, String> {
    let (mut o, args) = with_mcpu(args)?;
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if let Some((_, set)) = VALUE_OPTS.iter().find(|(n, _)| n == a) {
            i += 1;
            let v = args.get(i).cloned();
            set(&mut o, v.ok_or_else(|| format!("{} needs a value", a))?);
        } else if !set_flag(&mut o, a) {
            parse_word(&mut o, a)?;
        }
        i += 1;
    }
    o.cfront_float_options().float_formats()?;
    Ok(o)
}

/// The options with the `-mcpu=` of `args` (the default target without one), and the other
/// arguments.
fn with_mcpu(args: &[String]) -> Result<(Opts, Vec<String>), String> {
    let mut o = Opts::default();
    let mut rest = Vec::new();
    for a in args {
        match a.strip_prefix("-mcpu=") {
            Some(c) => {
                o.cpu = sharc_isa::target::Cpu::parse(c).ok_or_else(|| {
                    format!(
                        "unknown processor {c} (adsp-2146x, adsp-2137x, adsp-21489, adsp-2156x)"
                    )
                })?
            }
            None => rest.push(a.clone()),
        }
    }
    Ok((o, rest))
}

/// Flags of hooks (crate::hooks): the registered ones and the well-known names, so a build
/// without them accepts the flag (and does nothing).
fn hook_flag(f: &str) -> bool {
    matches!(f, "egraph" | "validate" | "proven-peep")
        || crate::hooks::registered().flags().contains(f)
}

fn split_define(d: &str) -> (String, Option<String>) {
    match d.split_once('=') {
        Some((n, v)) => (n.to_string(), Some(v.to_string())),
        None => (d.to_string(), None),
    }
}

// ENGMODEL-LINKS: STATE-CCD-FRONT, TR-CCD-SIR, TR-CCD-FRONT-FAILED, EVT-SM-CCD-SIR-READY, FLOW-TC-FAUST-SIR
// TRLC-LINKS: REQ-TC-150, REQ-TC-151, REQ-TC-226
/// Compiles one C or `.sir` source to a `sir` module.
pub fn to_sir(src: &str, name: &str, o: &Opts) -> Result<sir::Module, String> {
    let m = if name.ends_with(".sir") {
        let mut m = sir::parse_module(src).map_err(|e| format!("{}: {}", name, e))?;
        sir::verify_module(&m).map_err(|e| format!("{}: {}", name, e))?;
        if sir::facts::uses_prec(&m) {
            return Err(format!(
                "{}: `prec` is reserved and not implemented yet",
                name
            ));
        }
        crate::sirin::apply(&mut m, o).map_err(|e| format!("{}: {}", name, e))?;
        crate::optimize_with(&mut m, o, &crate::hooks::Active::for_opts(o))
            .map_err(|e| format!("{}: {}", name, e))?;
        m
    } else {
        crate::c_to_sir(src, name, o)?
    };
    sir::verify_module(&m).map_err(|e| format!("{}: internal error: {}", name, e))?;
    Ok(m)
}

// TRLC-LINKS: REQ-TC-226
// ENGMODEL-LINKS: STATE-CCD-CODEGEN, TR-CCD-ASM, TR-CCD-CODEGEN-FAILED, EVT-SM-CCD-ASM-READY
/// Compiles one source (C, `.sir`) to assembly text.
pub fn to_asm(src: &str, name: &str, o: &Opts) -> Result<String, String> {
    to_asm_abi(src, name, o).map(|(asm, _)| asm)
}

// TRLC-LINKS: REQ-TC-226, REQ-TC-1465
/// [`to_asm`] with the floating formats of the source's interface (`sir::FloatAbi`), which
/// [`input_object`] records in the object.
pub fn to_asm_abi(src: &str, name: &str, o: &Opts) -> Result<(String, sir::FloatAbi), String> {
    // A loop bound to a kernel keeps it only when it beats the plain loop (REQ-TC-949).
    let fb = crate::clockgain::Feedback {
        profile: o.clock_profile.as_ref().filter(|_| !o.no_clock_profile),
        generate: o.clock_profile_generate,
    };
    let abi = std::sync::Mutex::new(sir::FloatAbi::default());
    let asm = crate::clockgain::gated(
        fb,
        || to_sir(src, name, o),
        |m| {
            *abi.lock().unwrap_or_else(|e| e.into_inner()) = m.float_abi;
            crate::compile_opts(m, o).map_err(|e| format!("{}: {}", name, e))
        },
    )?;
    Ok((asm, abi.into_inner().unwrap_or_else(|e| e.into_inner())))
}

// TRLC-LINKS: REQ-TC-1465
/// Records the floating formats of a compiled source's interface in its object (`e_flags`,
/// sharc_obj::float_abi_flags).
pub fn mark_float_abi(obj: &mut sharc_obj::Object, abi: sir::FloatAbi) {
    obj.flags |= sharc_obj::float_abi_flags(abi.double, abi.long_double);
}

/// The files of [`Opts::reads`] as the assembler reads them.
struct Named<'a>(&'a Reads);

impl sharc_as::pp::Fs for Named<'_> {
    // TRLC-LINKS: REQ-TC-1570, REQ-TC-1640
    fn read(&self, path: &Path) -> Option<String> {
        self.0.text(path)?.ok()
    }
}

thread_local! {
    /// Under [`hearing`]: the warnings said so far on this thread.
    static HEARD: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

// TRLC-LINKS: REQ-TC-1572
/// Reports a warning: to standard error, or to the caller of [`hearing`].
pub fn say(w: &str) {
    let mine = HEARD.with(|h| match h.borrow_mut().as_mut() {
        Some(v) => {
            v.push(w.to_string());
            true
        }
        None => false,
    });
    if !mine {
        eprintln!("{w}");
    }
}

// TRLC-LINKS: REQ-TC-1572
/// Runs `f` and returns the warnings of the front end and the assembler with its result,
/// instead of printing them.
pub fn hearing<T>(f: impl FnOnce() -> T) -> (T, Vec<String>) {
    let outer = HEARD.with(|h| h.replace(Some(Vec::new())));
    let r = f();
    let mine = HEARD.with(|h| h.replace(outer));
    (r, mine.unwrap_or_default())
}

// TRLC-LINKS: REQ-TC-131
/// Assembles text with sharc-as.
pub fn assemble(text: &str, name: &str, o: &Opts) -> Result<sharc_obj::Object, String> {
    let opts = sharc_as::Options {
        include_dirs: o
            .include_dirs
            .iter()
            .map(std::path::PathBuf::from)
            .collect(),
        defines: o
            .defines
            .iter()
            .map(|(n, v)| (n.clone(), v.clone().unwrap_or_else(|| "1".into())))
            .collect(),
        cpu: o.cpu,
        no_f1_loops: o.no_f1_loops,
        ..Default::default()
    };
    let (obj, d) = sharc_as::assemble_with_fs((Path::new(name), text), &opts, &Named(&o.reads));
    for w in &d.warnings {
        say(w);
    }
    obj.ok_or_else(|| d.errors.join("\n"))
}

/// Options the run-time library is built with: `-Os` (its hot routines, the division and
/// square-root helpers, carry `__attribute__((hot))`).
pub fn runtime_opts() -> Opts {
    Opts {
        opt_size: true,
        ..Default::default()
    }
}

/// Named objects of a library, or why it did not compile: built once per process.
type LibraryCache = std::sync::OnceLock<Result<Vec<(String, sharc_obj::Object)>, String>>;

/// One [`LibraryCache`] per processor.
struct LibraryCaches([LibraryCache; sharc_isa::target::Cpu::ALL.len()]);

impl LibraryCaches {
    const fn new() -> LibraryCaches {
        LibraryCaches([const { LibraryCache::new() }; sharc_isa::target::Cpu::ALL.len()])
    }

    /// The library of `cpu`, built by `build` the first time.
    fn get(
        &'static self,
        cpu: sharc_isa::target::Cpu,
        build: impl FnOnce() -> Result<Vec<(String, sharc_obj::Object)>, String>,
    ) -> Result<&'static [(String, sharc_obj::Object)], String> {
        let k = sharc_isa::target::Cpu::ALL.iter().position(|c| *c == cpu);
        self.0[k.unwrap_or(0)]
            .get_or_init(build)
            .as_deref()
            .map_err(Clone::clone)
    }
}

// TRLC-LINKS: REQ-TC-1578
/// The run-time library as objects: crt0 and the compiled C helpers ([`runtime_library`]).
pub fn runtime_objects(o: &Opts) -> Result<Vec<(String, sharc_obj::Object)>, String> {
    runtime_library(o.cpu).map(<[_]>::to_vec)
}

// TRLC-LINKS: REQ-TC-1578
/// The objects of [`runtime_objects`] for `cpu`, built once per process and processor.
pub fn runtime_library(
    cpu: sharc_isa::target::Cpu,
) -> Result<&'static [(String, sharc_obj::Object)], String> {
    static CACHES: LibraryCaches = LibraryCaches::new();
    CACHES.get(cpu, || {
        if cpu.has_dp() {
            runtime_objects_plus(cpu)
        } else {
            runtime_objects_base(cpu)
        }
    })
}

/// The C of the run-time library that every program is linked with, on every processor.
const RUNTIME_C: [(&str, &str); 4] = [
    ("rt", libsharc_rt::RT_C),
    ("softdouble", libsharc_rt::SOFTDOUBLE_C),
    ("rt40", libsharc_rt::RT40_C),
    ("string", libsharc_rt::STRING_C),
];

/// The objects of [`RUNTIME_C`], compiled with `ro` and assembled with `a`.
fn runtime_c_objects(ro: &Opts, a: &Opts) -> Result<Vec<(String, sharc_obj::Object)>, String> {
    let object = |(name, src): (&str, &str)| {
        let asm = to_asm(src, &format!("libsharc-rt/{name}.c"), ro)?;
        let obj = assemble(&asm, &format!("libsharc-rt/{name}.s"), a)?;
        Ok((format!("{name}.o"), obj))
    };
    if !ro.cpu.small_program_memory() {
        return RUNTIME_C.into_iter().map(object).collect();
    }
    let parts = libsharc_rt::rt_members();
    let parts = parts
        .iter()
        .map(|(name, src)| (name.as_str(), src.as_str()));
    let rest = RUNTIME_C.into_iter().filter(|(name, _)| *name != "rt");
    parts.chain(rest).map(object).collect()
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-226
/// The run-time library of a link: the objects every program takes, and those it takes when it
/// refers to them. A processor with little program memory (`Cpu::small_program_memory`) takes
/// only the start-up code always; `-nostartfiles` leaves that out.
fn runtime_inputs(o: &Opts) -> Result<(Vec<sharc_ld::Input>, Vec<sharc_ld::Input>), String> {
    if o.nostdlib {
        return Ok((Vec::new(), Vec::new()));
    }
    let start = |i: &sharc_ld::Input| i.name == "crt0.o";
    let input = |(name, obj)| sharc_ld::Input { name, obj };
    let all = runtime_objects(o)?.into_iter().map(input);
    let all = all.filter(|i| !(o.nostartfiles && start(i)));
    Ok(all.partition(|i| start(i) || !o.cpu.small_program_memory()))
}

/// The run-time library of the ADSP-2146x and the ADSP-2137x, whose vector tables are the same
/// (PGR table B-2): crt0 and [`RUNTIME_C`].
fn runtime_objects_base(
    cpu: sharc_isa::target::Cpu,
) -> Result<Vec<(String, sharc_obj::Object)>, String> {
    let ro = Opts {
        cpu,
        ..runtime_opts()
    };
    let a = Opts {
        cpu,
        ..Default::default()
    };
    let crt0 = assemble(libsharc_rt::CRT0_S, "libsharc-rt/crt0.s", &a)?;
    let mut objects = vec![("crt0.o".into(), crt0)];
    objects.extend(runtime_c_objects(&ro, &a)?);
    Ok(objects)
}

/// The SHARC+ run-time library: its crt0 (L1 IVT, caches, SEC), [`RUNTIME_C`] without the
/// helpers dp.s computes natively, and the SEC dispatch.
fn runtime_objects_plus(
    cpu: sharc_isa::target::Cpu,
) -> Result<Vec<(String, sharc_obj::Object)>, String> {
    let ro = Opts {
        cpu,
        ..runtime_opts()
    };
    let a = Opts {
        cpu,
        ..Default::default()
    };
    let c = |src: &str, name: &str| assemble(&to_asm(src, name, &ro)?, name, &a);
    let crt0 = libsharc_rt::CRT0_PLUS_S;
    let crt0 = assemble(crt0, "libsharc-rt/sharcplus/crt0.s", &a)?;
    let mut objects = vec![("crt0.o".into(), crt0)];
    objects.extend(runtime_c_objects(&ro, &a)?);
    objects.extend([
        (
            "sec.o".into(),
            c(libsharc_rt::SEC_PLUS_C, "libsharc-rt/sharcplus/sec.c")?,
        ),
        (
            "dp.o".into(),
            assemble(libsharc_rt::DP_PLUS_S, "libsharc-rt/sharcplus/dp.s", &a)?,
        ),
    ]);
    Ok(objects)
}

/// Options libm is built with, whatever the program's flags: `-O2`, no fast math, so its
/// results are the same bits in every build (docs/libm.md).
pub fn libm_opts() -> Opts {
    Opts::default()
}

/// The libm members as objects, one per source of `libsharc_rt::LIBM`, compiled once per
/// process (the build does not depend on the program's options).
pub fn libm_objects() -> Result<&'static [(String, sharc_obj::Object)], String> {
    libm_objects_for(sharc_isa::target::Cpu::Adsp2146x)
}

/// [`libm_objects`] for SHARC+.
pub fn libm_objects_plus() -> Result<&'static [(String, sharc_obj::Object)], String> {
    libm_objects_for(sharc_isa::target::Cpu::Adsp2156x)
}

/// [`libm_objects`] for `cpu`.
pub fn libm_objects_for(
    cpu: sharc_isa::target::Cpu,
) -> Result<&'static [(String, sharc_obj::Object)], String> {
    static CACHES: LibraryCaches = LibraryCaches::new();
    CACHES.get(cpu, || libm_build(cpu))
}

/// The 40-bit libm members (`libsharc_rt::LIBM_F40`: the `__sharc_<name>40` functions of
/// `-fdouble=40`, docs/libm.md) as objects, compiled once per process and target, and only
/// when a link asks for one of them ([`wants_libm_f40`]).
pub fn libm_f40_objects(
    cpu: sharc_isa::target::Cpu,
) -> Result<&'static [(String, sharc_obj::Object)], String> {
    static CACHES: LibraryCaches = LibraryCaches::new();
    CACHES.get(cpu, || libm_build_of(libsharc_rt::LIBM_F40, cpu))
}

// TRLC-LINKS: REQ-TC-1487
/// Whether an input leaves a function of the 40-bit libm members undefined
/// (`libsharc_rt::libm_f40_defines`): only then are the members compiled and offered to the
/// link, so other programs build as before, those that use other `*40` helpers included.
fn wants_libm_f40(inputs: &[sharc_ld::Input]) -> bool {
    let symbols = inputs.iter().flat_map(|i| &i.obj.symbols);
    let mut undefined = symbols.filter(|s| s.section == sharc_obj::SymSection::Undef);
    undefined.any(|s| libsharc_rt::libm_f40_defines(&s.name))
}

/// The libm members built for `cpu`.
fn libm_build(cpu: sharc_isa::target::Cpu) -> Result<Vec<(String, sharc_obj::Object)>, String> {
    libm_build_of(libsharc_rt::LIBM, cpu)
}

/// The members of `sources` built for `cpu` with libm's options.
fn libm_build_of(
    sources: &[(&str, &str)],
    cpu: sharc_isa::target::Cpu,
) -> Result<Vec<(String, sharc_obj::Object)>, String> {
    let lo = Opts { cpu, ..libm_opts() };
    let a = Opts {
        cpu,
        ..Default::default()
    };
    sources
        .iter()
        .map(|(file, src)| {
            let name = format!("libsharc-rt/libm/{file}");
            let asm = to_asm(&libsharc_rt::libm_source(src), &name, &lo)?;
            let obj = assemble(&asm, &name, &a)?;
            Ok((format!("libm/{}", file.replace(".c", ".o")), obj))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-226
// ENGMODEL-LINKS: STATE-CCD-ASSEMBLE, TR-CCD-OBJECTS, TR-CCD-ASSEMBLE-FAILED, EVT-SM-CCD-OBJECT-READY
/// Turns any input file into an object.
pub fn input_object(path: &str, o: &Opts) -> Result<sharc_obj::Object, String> {
    if path.ends_with(".o") {
        let file = o.reads.on_disk(Path::new(path));
        let file = file.ok_or_else(|| missing(path, o))?;
        let b = std::fs::read(file).map_err(|e| format!("{}: {}", path, e))?;
        return sharc_obj::Object::parse(&b).map_err(|e| format!("{}: {:?}", path, e));
    }
    let src = read_text(path, o)?;
    if path.ends_with(".s") || path.ends_with(".asm") {
        return assemble(&src, path, o);
    }
    let (asm, abi) = to_asm_abi(&src, path, &*beside_profile(path, o)?)?;
    let mut obj = assemble(&asm, path, o)?;
    mark_float_abi(&mut obj, abi);
    Ok(obj)
}

// TRLC-LINKS: REQ-TC-1091
/// The options for compiling the C or `.sir` input `path`: with the clocking profile
/// `PATH.clockprof` beside it (sharc-bench writes it there, docs/design/clocking.md 4.35)
/// when that file exists and the options name none (`-fclock-profile-use`), refuse one
/// (`-fno-clock-profile`), or make a profile run's build or a WCET-safe one; a note says
/// which profile is used.
pub fn beside_profile<'a>(path: &str, o: &'a Opts) -> Result<std::borrow::Cow<'a, Opts>, String> {
    let p = format!("{path}.clockprof");
    let beside = reads_beside(o).then(|| o.reads.on_disk(Path::new(&p)));
    let Some(file) = beside.flatten() else {
        return Ok(std::borrow::Cow::Borrowed(o));
    };
    let text =
        std::fs::read_to_string(file).map_err(|e| format!("cannot read clock profile {p}: {e}"))?;
    let prof = crate::clockprof::Profile::parse(&text).map_err(|e| format!("{p}: {e}"))?;
    eprintln!(
        "sharc-cc: note: clock profile {p} (beside the source; -fno-clock-profile ignores it)"
    );
    Ok(std::borrow::Cow::Owned(Opts {
        clock_profile: Some(prof),
        ..o.clone()
    }))
}

// TRLC-LINKS: REQ-TC-1091, REQ-TC-1095
/// Whether a compile with options `o` reads a profile beside its source: no profile named
/// or refused, not a profile run's build, not `-fwcet-safe`.
fn reads_beside(o: &Opts) -> bool {
    let chosen = o.clock_profile.is_some() || o.no_clock_profile;
    !(chosen || o.clock_profile_generate || o.wcet_safe)
}

// TRLC-LINKS: REQ-TC-226, REQ-TC-227
// ENGMODEL-LINKS: STATE-CCD-LINK, TR-CCD-LINK-FAILED
/// Links objects (plus the run-time library unless `nostdlib`). The libm members are lazy
/// inputs (sharc_ld::link_lazy): only those the program refers to are linked, so a program
/// without math calls gets the same image as without libm.
pub fn link(objs: Vec<(String, sharc_obj::Object)>, o: &Opts) -> Result<sharc_ld::Output, String> {
    if o.nostdlib {
        if let Some((name, _)) = objs
            .iter()
            .find(|(_, obj)| obj.flags & 0xff != o.cpu.elf_family())
        {
            return Err(format!("{name} was not built for {}", o.cpu));
        }
    }
    let (mut inputs, runtime) = runtime_inputs(o)?;
    for (n, obj) in objs {
        inputs.push(sharc_ld::Input { name: n, obj });
    }
    let mem = memory_map(o)?;
    let opts = sharc_ld::Options {
        entry: o.entry.clone(),
    };
    let mut lazy = lazy_libm(o, wants_libm_f40(&inputs))?;
    lazy.extend(runtime);
    if o.gc_sections {
        let entry = opts.entry.as_deref().or(mem.entry.as_deref());
        gc::collect(&mut inputs, &lazy, entry);
        // Dead callers must not extract archive members. Once selection is
        // fixed, trace the actual callbacks and helpers, not every possible
        // callback from every member in the library.
        let take = sharc_ld::selected_members(&inputs, &lazy);
        inputs.extend(
            lazy.drain(..)
                .zip(take)
                .filter_map(|(m, used)| used.then_some(m)),
        );
        gc::collect(&mut inputs, &[], entry);
    }
    sharc_ld::link_lazy((&inputs, &lazy), &mem, &opts).map_err(|e| e.to_string())
}

// TRLC-LINKS: REQ-TC-1570
/// What is said of a file that [`Opts::reads`] does not give.
fn missing(f: &str, o: &Opts) -> String {
    let limit = match &o.reads {
        Reads::Within(_) => " in the folders of --read-within",
        _ => "",
    };
    format!("{f}: not found{limit}")
}

// TRLC-LINKS: REQ-TC-226, REQ-TC-1570, REQ-TC-1640
/// The text of file `f` ([`Opts::reads`]).
pub(crate) fn read_text(f: &str, o: &Opts) -> Result<String, String> {
    let text = o.reads.text(Path::new(f)).ok_or_else(|| missing(f, o))?;
    text.map_err(|e| format!("{f}: {e}"))
}

/// The memory map of `-T` (or the target's default map).
fn memory_map(o: &Opts) -> Result<sharc_ld::memory::MemoryMap, String> {
    let memtext = match &o.memfile {
        Some(f) => read_text(f, o)?,
        None => default_mem(o.cpu).to_string(),
    };
    sharc_ld::memory::MemoryMap::parse(&memtext).map_err(|e| format!("memory map: {:?}", e))
}

/// The libm members as lazy link inputs (none with `-nostdlib` unless `-lm`; with `f40` the
/// 40-bit members too), then the stdio and conversion members (none with `-nostdlib`).
fn lazy_libm(o: &Opts, f40: bool) -> Result<Vec<sharc_ld::Input>, String> {
    if o.nostdlib && !o.libm {
        return Ok(Vec::new());
    }
    let libm = libm_objects_for(o.cpu)?;
    let libm40 = if f40 { libm_f40_objects(o.cpu)? } else { &[] };
    let libc = if o.nostdlib {
        &[][..]
    } else {
        libc_objects(o.cpu)?
    };
    let mut lazy: Vec<sharc_ld::Input> = libm
        .iter()
        .chain(libm40)
        .chain(libc)
        .map(|(n, obj)| sharc_ld::Input {
            name: n.clone(),
            obj: obj.clone(),
        })
        .collect();
    if !o.nostdlib {
        // REQ-TC-1529: linked only into a program with 40-bit data sections.
        let a = Opts {
            cpu: o.cpu,
            ..Default::default()
        };
        lazy.push(sharc_ld::Input {
            name: "imdw.o".into(),
            obj: assemble(libsharc_rt::IMDW_S, "libsharc-rt/imdw.s", &a)?,
        });
    }
    Ok(lazy)
}

// TRLC-LINKS: REQ-TC-1497
/// The stdio and conversion members (`libsharc_rt::LIBC`) for `cpu`, built once per process
/// with the run-time library's options (`-Os`, [`runtime_opts`]): their output does not depend
/// on the program's options.
pub fn libc_objects(
    cpu: sharc_isa::target::Cpu,
) -> Result<&'static [(String, sharc_obj::Object)], String> {
    static CACHES: LibraryCaches = LibraryCaches::new();
    CACHES.get(cpu, || {
        let co = Opts {
            cpu,
            ..runtime_opts()
        };
        let a = Opts {
            cpu,
            ..Default::default()
        };
        libsharc_rt::LIBC
            .iter()
            .map(|(file, src)| {
                let name = format!("libsharc-rt/libc/{file}");
                let asm = to_asm(&libsharc_rt::libc_source(src), &name, &co)?;
                let obj = assemble(&asm, &name, &a)?;
                Ok((format!("libc/{}", file.replace(".c", ".o")), obj))
            })
            .collect()
    })
}

fn with_ext(input: &str, ext: &str) -> String {
    Path::new(input)
        .with_extension(ext)
        .to_string_lossy()
        .into_owned()
}

/// Writes an output file.
// TRLC-LINKS: REQ-TC-226
fn write_file(path: &str, data: impl AsRef<[u8]>) -> Result<(), String> {
    std::fs::write(path, data).map_err(|e| format!("{}: {}", path, e))
}

/// Whether the run stops before linking (`--emit-sir`, `-S`, `-c`): one output per input.
// TRLC-LINKS: REQ-TC-226
fn separate_outputs(o: &Opts) -> bool {
    o.emit_sir || o.asm_only || o.compile_only
}

/// One input of a per-file `--emit-sir`, `-S` or `-c` run, written to `-o` or next to it.
// TRLC-LINKS: REQ-TC-226
fn compile_one(input: &str, o: &Opts) -> Result<(), String> {
    let src = read_text(input, o)?;
    let out = |ext: &str| o.output.clone().unwrap_or_else(|| with_ext(input, ext));
    if o.emit_sir {
        let m = to_sir(&src, input, o)?;
        write_file(&out("sir"), m.to_string())
    } else if o.asm_only {
        let asm = to_asm(&src, input, &*beside_profile(input, o)?)?;
        write_file(&out("s"), asm)
    } else {
        let obj = input_object(input, o)?;
        write_file(&out("o"), obj.to_bytes())
    }
}

/// A per-file `--emit-sir`, `-S` or `-c` run.
// TRLC-LINKS: REQ-TC-226
fn compile_each(o: &Opts) -> Result<(), String> {
    if o.inputs.len() > 1 && o.output.is_some() {
        return Err("-o with -S/-c/--emit-sir needs a single input".into());
    }
    for input in &o.inputs {
        compile_one(input, o)?;
    }
    Ok(())
}

/// Links the objects and writes the executable (`-o`, else `a.elf`) and the `-Map` file.
// TRLC-LINKS: REQ-TC-226, REQ-TC-227
fn link_and_write(objs: Vec<(String, sharc_obj::Object)>, o: &Opts) -> Result<(), String> {
    let out = link(objs, o)?;
    for w in &out.warnings {
        eprintln!("sharc-ld: warning: {}", w);
    }
    let path = o.output.clone().unwrap_or_else(|| "a.elf".into());
    write_file(&path, out.exe.to_bytes())?;
    if let Some(m) = &o.map {
        write_file(m, &out.map)?;
    }
    Ok(())
}

/// Every input as an object, named by its path.
// TRLC-LINKS: REQ-TC-226
fn input_objects(inputs: &[String], o: &Opts) -> Result<Vec<(String, sharc_obj::Object)>, String> {
    inputs
        .iter()
        .map(|input| Ok((input.clone(), input_object(input, o)?)))
        .collect()
}

/// Runs the driver with command-line arguments.
// ENGMODEL-LINKS: IF-TC-CLI, FLOW-TC-BUILD, STATE-CCD-DONE, TR-CCD-ARGS, TR-CCD-ARGS-FAILED, TR-CCD-EMIT-SIR, TR-CCD-EMIT-ASM, TR-CCD-EMIT-OBJECT, TR-CCD-LINKED, EVT-SM-CCD-ARGS-PARSED, EVT-SM-CCD-STOP, EVT-SM-CCD-LINKED
// TRLC-LINKS: REQ-TC-226, REQ-TC-227
pub fn run(args: &[String]) -> Result<(), String> {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        print!("{USAGE}");
        return Ok(());
    }
    let o = parse_args(args)?;
    if let Some(c) = &o.kernel_cache {
        crate::clockk::choose_cache(c.as_ref().map(Into::into));
    }
    if o.whole_program {
        return run_whole_program(args, &o);
    }
    if o.inputs.is_empty() {
        return Err("no input files".into());
    }
    if separate_outputs(&o) {
        return compile_each(&o);
    }
    let objs = input_objects(&o.inputs, &o)?;
    link_and_write(objs, &o)
}

/// The command-line inputs of a whole-program run: the units (C, `.sir`), each with the
/// command's options, and the other inputs (`.o`, `.s`).
// TRLC-LINKS: REQ-TC-226
fn split_inputs(o: &Opts) -> (Vec<crate::wp::Unit>, Vec<String>) {
    let (units, others): (Vec<&String>, Vec<&String>) = o
        .inputs
        .iter()
        .partition(|input| crate::wp::is_unit_input(input));
    let unit = |input: &String| {
        let mut uo = o.clone();
        uo.inputs = vec![input.clone()];
        uo.units = None;
        crate::wp::Unit {
            input: input.clone(),
            output: None,
            opts: uo,
        }
    };
    let units = units.into_iter().map(unit).collect();
    (units, others.into_iter().cloned().collect())
}

/// The units and other inputs of a whole-program run, with the `--units` file's units; the
/// options every unit shares are the command line without `--units` and its file.
// TRLC-LINKS: REQ-TC-226
fn collect_units(args: &[String], o: &Opts) -> Result<(Vec<crate::wp::Unit>, Vec<String>), String> {
    let common = without_opt(args, "--units");
    let (mut units, others) = split_inputs(o);
    if let Some(f) = &o.units {
        let shared: Vec<String> = common
            .iter()
            .filter(|a| !o.inputs.contains(a))
            .cloned()
            .collect();
        units.extend(crate::wp::read_units(f, &without_output(&shared))?);
    }
    if units.is_empty() && others.is_empty() {
        return Err("no input files".into());
    }
    Ok((units, others))
}

/// `-o` on the command line names the output of a single command-line input.
// TRLC-LINKS: REQ-TC-226
fn single_output(o: &Opts, units: &mut [crate::wp::Unit]) -> Result<(), String> {
    let Some(out) = &o.output else {
        return Ok(());
    };
    if o.inputs.len() != 1 || o.units.is_some() {
        return Err("-o with -S/-c/--emit-sir needs a single input".into());
    }
    if let Some(u) = units.first_mut() {
        u.output = Some(out.clone());
    }
    Ok(())
}

/// The output file of a unit: its `-o`, else its input with extension `ext`.
// TRLC-LINKS: REQ-TC-226
fn unit_out(u: &crate::wp::Unit, ext: &str) -> String {
    u.output.clone().unwrap_or_else(|| with_ext(&u.input, ext))
}

/// `--emit-sir` of a whole-program run: every unit's `sir`.
// TRLC-LINKS: REQ-TC-226
fn write_units_sir(units: &[crate::wp::Unit]) -> Result<(), String> {
    for (u, m) in units.iter().zip(crate::wp::to_sir(units)?) {
        write_file(&unit_out(u, "sir"), m.to_string())?;
    }
    Ok(())
}

/// `-S` of a whole-program run: every unit's assembly text.
// TRLC-LINKS: REQ-TC-226
fn write_units_asm(units: &[crate::wp::Unit], asms: &[String]) -> Result<(), String> {
    for (u, a) in units.iter().zip(asms) {
        write_file(&unit_out(u, "s"), a)?;
    }
    Ok(())
}

/// Assembles every unit: with `-c` each object is written, else they are returned for the
/// link.
// TRLC-LINKS: REQ-TC-226
fn assemble_units(
    units: &[crate::wp::Unit],
    asms: &[(String, sir::FloatAbi)],
    o: &Opts,
) -> Result<Vec<(String, sharc_obj::Object)>, String> {
    let mut objs = Vec::new();
    for (u, (a, abi)) in units.iter().zip(asms) {
        let mut obj = assemble(a, &u.input, &u.opts)?;
        mark_float_abi(&mut obj, *abi);
        if o.compile_only {
            write_file(&unit_out(u, "o"), obj.to_bytes())?;
        } else {
            objs.push((u.input.clone(), obj));
        }
    }
    Ok(objs)
}

/// `-c` of the inputs that are not units: each object next to its input.
// TRLC-LINKS: REQ-TC-226
fn write_other_objects(others: &[String], o: &Opts) -> Result<(), String> {
    for input in others {
        let obj = input_object(input, o)?;
        write_file(&with_ext(input, "o"), obj.to_bytes())?;
    }
    Ok(())
}

/// `--whole-program` / `--units`: every C (and `.sir`) input is a unit of one whole-program
/// compilation (crate::wp); `.o` and `.s` inputs are only assembled or linked.
// TRLC-LINKS: REQ-TC-226
fn run_whole_program(args: &[String], o: &Opts) -> Result<(), String> {
    let (mut units, others) = collect_units(args, o)?;
    if separate_outputs(o) {
        single_output(o, &mut units)?;
    }
    if o.emit_sir {
        return write_units_sir(&units);
    }
    let asms = crate::wp::to_asm_abi(&units)?;
    if o.asm_only {
        let texts: Vec<String> = asms.iter().map(|(a, _)| a.clone()).collect();
        return write_units_asm(&units, &texts);
    }
    let mut objs = assemble_units(&units, &asms, o)?;
    if o.compile_only {
        return write_other_objects(&others, o);
    }
    objs.extend(input_objects(&others, o)?);
    link_and_write(objs, o)
}

/// Arguments without the option `name` and its value.
// TRLC-LINKS: REQ-TC-226
fn without_opt(args: &[String], name: &str) -> Vec<String> {
    let mut v = Vec::new();
    let mut k = 0;
    while k < args.len() {
        if args[k] == name {
            k += 2;
            continue;
        }
        v.push(args[k].clone());
        k += 1;
    }
    v
}

/// Arguments without `-o FILE`.
// TRLC-LINKS: REQ-TC-226
fn without_output(args: &[String]) -> Vec<String> {
    without_opt(args, "-o")
}
