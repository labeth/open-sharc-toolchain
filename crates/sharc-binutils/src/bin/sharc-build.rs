// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! `sharc-build -o OUT.ldr [-T mem] [-I dir] [-D name[=v]] [-g] [--ext-init FILE] [-e entry]
//!  [--nostdlib [-lm]] [--keep DIR] [--strict-dag] [--faust-sir PATH | --faust-via c [--faust
//!  PATH]] [--faust-header DIR] [--exact] [-fwcet-safe] [-fclock-profile-use=FILE]
//!  [-fno-clock-profile] [-fclock-profile-generate] [-fkernel-cache=FILE | -fno-kernel-cache]
//!  [-fdouble=32|40|64] [-flong-double=32|40] inputs...`
//!
//! One command from sources to an SPI-slave boot stream: `.s`/`.asm` are assembled with
//! sharc-as, `.c` compiled with the `sharc-cc` binary (`$SHARC_CC`, next to this program, or on
//! PATH); with C inputs the link goes through `sharc-cc` (crt0 and libsharc-rt), otherwise
//! sharc-ld links directly. Then sharc-ldr builds the stream with the built-in kernel. Writes
//! OUT.ldr, OUT.elf and OUT.map and prints the memory use (sharc-size).
//!
//! A Faust program `NAME.dsp` (docs/faust.md) goes through the SIR backend of tools/faust-sir
//! (`--faust-sir PATH`, `$FAUST_SIR`, `target/faust-sir/bin/faust-sir` or `faust-sir` on PATH),
//! or with `--faust-via c` through Faust's C backend (`--faust PATH`, `$FAUST`, ...), behind the
//! licence gate. sharc-build writes `NAME.h` for the program's C (the prelude, the `NAME` struct
//! type, `initNAME`, `computeNAME`, ...) into `--faust-header DIR`, else the `--keep` directory,
//! else OUT's directory, and compiles C with `-I` that directory, so `#include "NAME.h"` finds
//! it. The module is compiled with `-O2 -ffast-math`, with `--exact` without fast math.
//!
//! `-fwcet-safe` goes to every `sharc-cc` run (the C inputs and the Faust modules): no
//! clocked loop, every loop keeps the worst case of the plain pipeline (docs/design/clocking.md
//! 4.25). Firmware and factory builds whose timing budget is the worst case use it.
//!
//! Clocking profiles (docs/design/clocking.md 4.30, 4.35): the flow is to profile with
//! `sharc-bench` on a representative input, then build. By default `sharc-bench` writes a
//! module's profile beside it (`X.c.clockprof`, `X.sir.clockprof`), and `sharc-cc` compiles a
//! C input `X.c` with `X.c.clockprof` when it exists, so a build of the same sources picks
//! the profile up; a Faust program `NAME.dsp` is compiled with `NAME.dsp.clockprof` when it
//! exists (its module is written to the build directory: put the profile sharc-bench wrote
//! beside the module there). `-fclock-profile-use=FILE` (one profile for every run),
//! `-fno-clock-profile` (none) and `-fclock-profile-generate` (every kernel kept, a profile
//! run's build) go to every `sharc-cc` run. `-fwcet-safe` wins over all of them: no loop is
//! clocked, whatever profile there is.
//!
//! The kernel search cache (docs/design/clocking.md 4.25): `sharc-cc` keeps the searches of
//! the clocked loops' kernels per user by default, so a rebuild of unchanged loops replays
//! them; `-fkernel-cache=FILE` and `-fno-kernel-cache` go to every `sharc-cc` run, and
//! `SIR_CLOCK_CACHE` reaches them through the environment.
//!
//! `-fdouble=N` (and `-fdouble64`) and `-flong-double=N`, the formats of C `double` and
//! `long double`, go to every `sharc-cc` run, the Faust modules' too, so a program is built
//! in one floating data model (objects of different `double` formats do not link).
//!
//! `-lm` with `--nostdlib`: the link still goes through `sharc-cc` (`-nostdlib -lm`), which
//! adds only the libm members the program calls (no crt0, no rt.c).
//!
//! `--strict-dag`: same-DAG loads are errors too, in the assembler and over the image
//! (docs/assembler.md rule R1; by default they are warnings, same-DAG stores always errors).

use std::path::{Path, PathBuf};
use std::process::{exit, Command};

// TRLC-LINKS: REQ-TC-030
fn fail(m: impl std::fmt::Display) -> ! {
    eprintln!("sharc-build: {m}");
    exit(1)
}

// TRLC-LINKS: REQ-TC-030
fn sharc_cc() -> PathBuf {
    if let Ok(p) = std::env::var("SHARC_CC") {
        return PathBuf::from(p);
    }
    if let Ok(me) = std::env::current_exe() {
        let p = me.with_file_name(format!("sharc-cc{}", std::env::consts::EXE_SUFFIX));
        if p.exists() {
            return p;
        }
    }
    PathBuf::from("sharc-cc")
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-020
/// Runs the sharc-cc link; exits when it fails.
fn run_cc(mut c: Command) {
    let st = c
        .status()
        .unwrap_or_else(|e| fail(format!("cannot run sharc-cc ({e}); set SHARC_CC")));
    if !st.success() {
        exit(1);
    }
}

// TRLC-LINKS: REQ-TC-372
/// How the link (and so the map file) names object `o`: relative to the build directory
/// `tmp` for the objects built there, so the map does not depend on the temporary
/// directory's name; else as given.
fn link_name(o: &Path, tmp: &Path) -> PathBuf {
    o.strip_prefix(tmp)
        .map_or_else(|_| o.to_path_buf(), Path::to_path_buf)
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-020, REQ-TC-372
/// Links the objects (built in `tmp` or given) with sharc-ld directly (no C run time) and
/// writes the ELF and the map.
fn link_direct(
    (objs, tmp): (&[PathBuf], &Path),
    (mem, cli): (&sharc_ld::memory::MemoryMap, &Cli),
    (elf, map): (&Path, &Path),
) {
    let mut ins = Vec::new();
    for o in objs {
        let b = std::fs::read(o).unwrap_or_else(|e| fail(format!("{}: {e}", o.display())));
        let obj =
            sharc_obj::Object::parse(&b).unwrap_or_else(|e| fail(format!("{}: {e}", o.display())));
        ins.push(sharc_ld::Input {
            name: link_name(o, tmp).display().to_string(),
            obj,
        });
    }
    let r = sharc_ld::link(
        &ins,
        mem,
        &sharc_ld::Options {
            entry: cli.entry.clone(),
        },
    )
    .unwrap_or_else(|e| fail(e));
    for w in &r.warnings {
        eprintln!("sharc-build: warning: {w}");
    }
    std::fs::write(elf, r.exe.to_bytes())
        .unwrap_or_else(|e| fail(format!("{}: {e}", elf.display())));
    std::fs::write(map, r.map).unwrap_or_else(|e| fail(format!("{}: {e}", map.display())));
}

const USAGE: &str =
    "usage: sharc-build -o OUT.ldr [-T mem] [-I dir] [-D n[=v]] [-g] [--ext-init FILE] [-e entry]
         [-mcpu=adsp-2146x|adsp-2137x|adsp-21489] [-O2|-Os] [--nostdlib [-lm]] [--keep DIR] [--strict-dag]
         [--faust-sir PATH | --faust-via c [--faust PATH]] [--faust-header DIR] [--exact]
         [-fwcet-safe] [-fclock-profile-use=FILE] [-fno-clock-profile]
         [-fclock-profile-generate] [-fkernel-cache=FILE | -fno-kernel-cache]
         [-fdouble=32|40|64] [-flong-double=32|40] inputs...
inputs: .c, .s/.asm, .o/.elf, and Faust programs NAME.dsp (C code includes \"NAME.h\";
--faust-header DIR, else the --keep directory, else OUT's directory; -O2 -ffast-math,
--exact without fast math; docs/faust.md)
-fwcet-safe: sharc-cc keeps the worst case of every loop (no clocked loop, whatever profile;
firmware and factory builds)
clocking profiles: profile with sharc-bench (it writes X.c.clockprof beside X.c), then build:
X.c is compiled with X.c.clockprof and NAME.dsp with NAME.dsp.clockprof when they exist;
-fclock-profile-use=FILE: that profile for every compile; -fno-clock-profile: none;
-fclock-profile-generate: a profile run's build
-fkernel-cache=FILE: sharc-cc keeps its kernel searches in FILE (by default per user, so a
rebuild replays them; SIR_CLOCK_CACHE=0 or -fno-kernel-cache: none; the code is the same)
-fdouble=32|40|64, -flong-double=32|40: the formats of double and long double for every
compile (sharc-cc; objects of different double formats do not link)";

// TRLC-LINKS: REQ-TC-947, REQ-TC-1025
// TRLC-LINKS: REQ-TC-1400, REQ-TC-1468
/// Whether option `a` goes to every `sharc-cc` run as it is: `-fwcet-safe`,
/// `-fclock-profile-generate`, `-fclock-profile-use=FILE`, `-fno-clock-profile`,
/// `-fkernel-cache=FILE`, `-fno-kernel-cache`, and the floating data model `-fdouble=N`,
/// `-fdouble64`, `-flong-double=N` (sharc-cc checks the values).
fn passed_to_cc(a: &str) -> bool {
    const FLAGS: [&str; 7] = [
        "-O2",
        "-Os",
        "-fwcet-safe",
        "-fclock-profile-generate",
        "-fno-clock-profile",
        "-fno-kernel-cache",
        "-fdouble64",
    ];
    const VALUED: [&str; 4] = [
        "-fclock-profile-use=",
        "-fkernel-cache=",
        "-fdouble=",
        "-flong-double=",
    ];
    FLAGS.contains(&a) || VALUED.iter().any(|p| a.starts_with(p))
}

// TRLC-LINKS: REQ-TC-1091
/// The clocking profile of Faust program `dsp` for its module's compile: `DSP.clockprof`
/// beside it when that file exists and no option names or refuses a profile (`sharc-cc`
/// finds a C input's own; the module is written to the build directory, away from it).
fn dsp_profile(dsp: &str, cflags: &[String]) -> Option<String> {
    let named = cflags.iter().any(|f| {
        f.starts_with("-fclock-profile-use=")
            || matches!(
                f.as_str(),
                "-fno-clock-profile" | "-fclock-profile-generate"
            )
    });
    let p = format!("{dsp}.clockprof");
    (!named && Path::new(&p).is_file()).then(|| format!("-fclock-profile-use={p}"))
}

/// The command line.
#[derive(Default)]
struct Cli {
    out: Option<String>,
    mem_file: Option<String>,
    entry: Option<String>,
    ext: Option<String>,
    keep: Option<String>,
    nostdlib: bool,
    libm: bool,
    opts: sharc_as::Options,
    cflags: Vec<String>,
    inputs: Vec<String>,
    faust: Option<String>,
    faust_sir: Option<String>,
    faust_header: Option<String>,
    faust_via: Option<String>,
    exact: bool,
}

// TRLC-LINKS: REQ-TC-030
/// The value of option `a` (the next argument).
fn need(it: &mut impl Iterator<Item = String>, a: &str) -> String {
    it.next()
        .unwrap_or_else(|| fail(format!("{a} needs an argument")))
}

// TRLC-LINKS: REQ-TC-030
/// The command line (None: `--help`, the usage is printed).
fn parse_args(args: Vec<String>) -> Option<Cli> {
    let mut cli = Cli::default();
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        if !cli.arg(a, &mut it) {
            return None;
        }
    }
    Some(cli)
}

/// An option with a file or name value and the setting it fills.
type Slot = (&'static str, fn(&mut Cli) -> &mut Option<String>);

/// The options with a file or name value.
const SLOTS: &[Slot] = &[
    ("-o", |c| &mut c.out),
    ("-T", |c| &mut c.mem_file),
    ("-e", |c| &mut c.entry),
    ("--ext-init", |c| &mut c.ext),
    ("--keep", |c| &mut c.keep),
    ("--faust", |c| &mut c.faust),
    ("--faust-sir", |c| &mut c.faust_sir),
    ("--faust-via", |c| &mut c.faust_via),
    ("--faust-header", |c| &mut c.faust_header),
];

/// An option without a value and its setting.
type Switch = (&'static str, fn(&mut Cli) -> &mut bool);

/// The options without a value that sharc-build itself obeys.
const SWITCHES: &[Switch] = &[
    ("--nostdlib", |c| &mut c.nostdlib),
    ("-nostdlib", |c| &mut c.nostdlib),
    ("-lm", |c| &mut c.libm),
    ("--strict-dag", |c| &mut c.opts.strict_dag),
    ("--exact", |c| &mut c.exact),
];

impl Cli {
    // TRLC-LINKS: REQ-TC-030, REQ-TC-947
    /// The options without a value and `-mcpu=` (false: `a` is none of them).
    fn flag(&mut self, a: &str) -> bool {
        if let Some(name) = a.strip_prefix("-mcpu=") {
            self.processor(name);
            return true;
        }
        if let Some((_, switch)) = SWITCHES.iter().find(|(name, _)| *name == a) {
            *switch(self) = true;
            return true;
        }
        let debug = a == "-g";
        self.opts.debug |= debug;
        let known = debug || passed_to_cc(a);
        if known {
            self.cflags.push(a.to_string());
        }
        known
    }

    // TRLC-LINKS: REQ-TC-030
    /// The setting of an option with a file or name value.
    fn slot(&mut self, a: &str) -> Option<&mut Option<String>> {
        let (_, field) = SLOTS.iter().find(|(name, _)| *name == a)?;
        Some(field(self))
    }

    // TRLC-LINKS: REQ-TC-030
    /// `-mcpu=`: the processor of the assembler and the C compiler.
    fn processor(&mut self, name: &str) {
        self.opts.cpu = sharc_isa::target::Cpu::parse(name)
            .filter(|cpu| !cpu.has_dp())
            .unwrap_or_else(|| {
                fail(format!(
                    "unsupported processor {name} (adsp-2146x, adsp-2137x, adsp-21489)"
                ))
            });
        self.cflags.push(format!("-mcpu={name}"));
    }

    // TRLC-LINKS: REQ-TC-030
    /// One argument (false: `--help`).
    fn arg(&mut self, a: String, it: &mut impl Iterator<Item = String>) -> bool {
        if self.flag(&a) {
            return true;
        }
        if let Some(slot) = self.slot(&a) {
            *slot = Some(need(it, &a));
            return true;
        }
        match a.as_str() {
            "-I" => self.include(need(it, &a)),
            "-D" => self.define(need(it, &a)),
            "-h" | "--help" => return false,
            _ if a.starts_with('-') => fail(format!("unknown option {a}")),
            _ => self.inputs.push(a),
        }
        true
    }

    // TRLC-LINKS: REQ-TC-030
    fn include(&mut self, d: String) {
        self.opts.include_dirs.push(PathBuf::from(&d));
        self.cflags.extend(["-I".to_string(), d]);
    }

    // TRLC-LINKS: REQ-TC-030
    fn define(&mut self, d: String) {
        let (n, v) = d.split_once('=').unwrap_or((&d, "1"));
        self.opts.defines.push((n.into(), v.into()));
        self.cflags.extend(["-D".to_string(), d.clone()]);
    }

    // TRLC-LINKS: REQ-TC-030
    /// The directory of the intermediate objects (`--keep DIR`, else a temporary one).
    fn tmp_dir(&self) -> PathBuf {
        let tmp = match &self.keep {
            Some(d) => PathBuf::from(d),
            None => std::env::temp_dir().join(format!("sharc-build-{}", std::process::id())),
        };
        std::fs::create_dir_all(&tmp).unwrap_or_else(|e| fail(format!("{}: {e}", tmp.display())));
        tmp
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-010
    /// Assembles `p` into `o`; exits when it fails.
    fn assemble(&self, p: &Path, o: &Path) {
        let (obj, d) = sharc_as::assemble_file(p, &self.opts);
        for w in d.warnings.iter().chain(&d.errors) {
            eprintln!("{w}");
        }
        let obj = obj.unwrap_or_else(|| exit(1));
        std::fs::write(o, obj.to_bytes()).unwrap_or_else(|e| fail(format!("{}: {e}", o.display())));
    }

    // TRLC-LINKS: REQ-TC-030
    /// Compiles the C file `f` into `o` with the `sharc-cc` binary; exits when it fails.
    fn compile(&self, f: &str, o: &Path) {
        let st = Command::new(sharc_cc())
            .args(["-c", f, "-o"])
            .arg(o)
            .args(&self.cflags)
            .status()
            .unwrap_or_else(|e| fail(format!("cannot run sharc-cc ({e}); set SHARC_CC")));
        if !st.success() {
            exit(1);
        }
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-055
    /// The directory of the Faust programs' headers: `--faust-header`, else `--keep`, else
    /// OUT's directory.
    fn header_dir(&self, out: &Path) -> PathBuf {
        match (&self.faust_header, &self.keep) {
            (Some(d), _) | (None, Some(d)) => PathBuf::from(d),
            _ => out
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .map_or_else(|| PathBuf::from("."), Path::to_path_buf),
        }
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-055
    // ENGMODEL-LINKS: DO-TC-FAUST-PROGRAM, DO-TC-SIR-MODULE
    /// 0. Faust: each `.dsp` input's module written into `tmp` (by input index) and its
    ///    header into the header directory, which the C compiles then search.
    fn faust_modules(&mut self, tmp: &Path, out: &Path) -> Vec<Option<PathBuf>> {
        use sharc_faust::module::{self, Via};
        let dsps: Vec<(usize, PathBuf)> = (self.inputs.iter().enumerate())
            .filter(|(_, f)| f.ends_with(".dsp"))
            .map(|(k, f)| (k, PathBuf::from(f)))
            .collect();
        let mut srcs = vec![None; self.inputs.len()];
        if dsps.is_empty() {
            return srcs;
        }
        let (via, faust) = match self.faust_via.as_deref() {
            Some("c") => (
                Via::C,
                sharc_faust::find_tool(self.faust.as_deref(), "FAUST", "faust"),
            ),
            None | Some("sir") => (
                Via::Sir,
                sharc_faust::find_tool(self.faust_sir.as_deref(), "FAUST_SIR", "faust-sir"),
            ),
            Some(v) => fail(format!("--faust-via: sir or c, not {v}")),
        };
        let hdir = self.header_dir(out);
        std::fs::create_dir_all(&hdir).unwrap_or_else(|e| fail(format!("{}: {e}", hdir.display())));
        for (k, dsp) in dsps {
            let m = module::build(&dsp, via, &faust)
                .unwrap_or_else(|e| fail(format!("{}: {e}", dsp.display())));
            let h = hdir.join(format!("{}.h", m.name));
            std::fs::write(&h, &m.header).unwrap_or_else(|e| fail(format!("{}: {e}", h.display())));
            let src = tmp.join(format!("{k}-{}.{}", m.name, m.ext));
            std::fs::write(&src, &m.source)
                .unwrap_or_else(|e| fail(format!("{}: {e}", src.display())));
            srcs[k] = Some(src);
        }
        self.include(hdir.display().to_string());
        srcs
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-055
    /// Compiles a Faust module `src` of program `dsp` into `o`: `-O2 -ffast-math`
    /// (`--exact`: `-O2`), with the program's clocking profile ([`dsp_profile`]).
    fn compile_faust(&self, (dsp, src): (&str, &Path), o: &Path) {
        let mut c = Command::new(sharc_cc());
        c.arg("-c").arg(src).arg("-o").arg(o).arg("-O2");
        if !self.exact {
            c.arg("-ffast-math");
        }
        c.args(&self.cflags);
        c.args(dsp_profile(dsp, &self.cflags));
        run_cc(c);
    }

    // TRLC-LINKS: REQ-TC-030
    /// 1. objects: the inputs assembled or compiled into `tmp` (objects as they are, Faust
    ///    programs from their modules `faust`); whether there was C.
    fn objects(&self, tmp: &Path, faust: &[Option<PathBuf>]) -> (Vec<PathBuf>, bool) {
        let mut objs: Vec<PathBuf> = Vec::new();
        let mut have_c = false;
        for (k, f) in self.inputs.iter().enumerate() {
            let p = Path::new(f);
            let stem = p.file_stem().and_then(|s| s.to_str()).unwrap_or("in");
            let o = tmp.join(format!("{k}-{stem}.o"));
            match p.extension().and_then(|e| e.to_str()).unwrap_or("") {
                "s" | "S" | "asm" => self.assemble(p, &o),
                "dsp" => {
                    have_c = true;
                    self.compile_faust((f, faust[k].as_deref().unwrap_or(p)), &o);
                }
                "c" => {
                    have_c = true;
                    self.compile(f, &o);
                }
                "o" | "elf" => {
                    objs.push(p.to_path_buf());
                    continue;
                }
                x => fail(format!("{f}: unknown input type '.{x}'")),
            }
            objs.push(o);
        }
        (objs, have_c)
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-020
    /// The memory map of `-T`, or the default one of the processor of the inputs.
    fn memory_map(&self, e_flags: u32) -> sharc_ld::memory::MemoryMap {
        let mem_text = match &self.mem_file {
            Some(f) => std::fs::read_to_string(f).unwrap_or_else(|e| fail(format!("{f}: {e}"))),
            None => sharc_ld::memory::built_in(e_flags)
                .unwrap_or_else(|| fail("no built-in memory description for this processor"))
                .to_string(),
        };
        sharc_ld::memory::MemoryMap::parse(&mem_text).unwrap_or_else(|e| fail(e))
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-020, REQ-TC-372
    /// The link through `sharc-cc` (crt0 and libsharc-rt, or `-nostdlib -lm`), run in the
    /// build directory `tmp` so the objects built there have names without it ([`link_name`]).
    fn cc_link(&self, (objs, tmp): (&[PathBuf], &Path), (elf, map): (&Path, &Path)) {
        let abs = |p: &Path| std::path::absolute(p).unwrap_or_else(|_| p.to_path_buf());
        let mut c = Command::new(sharc_cc());
        c.current_dir(tmp);
        c.arg(format!("-mcpu={}", self.opts.cpu));
        c.args(objs.iter().map(|o| match o.starts_with(tmp) {
            true => link_name(o, tmp),
            false => abs(o),
        }));
        c.arg("-o").arg(abs(elf)).arg("-Map").arg(abs(map));
        if self.nostdlib {
            c.args(["-nostdlib", "-lm"]);
        }
        if let Some(f) = &self.mem_file {
            c.arg("-T").arg(abs(Path::new(f)));
        }
        if let Some(e) = &self.entry {
            c.args(["-e", e]);
        }
        run_cc(c);
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-020
    /// 2. link: with C inputs through `sharc-cc`, otherwise sharc-ld directly.
    fn link(
        &self,
        (objs, have_c, tmp): (&[PathBuf], bool, &Path),
        mem: &sharc_ld::memory::MemoryMap,
        (elf, map): (&Path, &Path),
    ) {
        if have_c && (!self.nostdlib || self.libm) {
            self.cc_link((objs, tmp), (elf, map));
        } else {
            link_direct((objs, tmp), (mem, self), (elf, map));
        }
    }

    // TRLC-LINKS: REQ-TC-030
    /// The loader options (`--ext-init`).
    fn ldr_options(&self) -> sharc_ldr::build::Options {
        let mut lopts = sharc_ldr::build::Options::default();
        if let Some(f) = &self.ext {
            let t = std::fs::read_to_string(f).unwrap_or_else(|e| fail(format!("{f}: {e}")));
            lopts.ext_init = Some(
                sharc_ldr::ext::ExtInit::parse(&t).unwrap_or_else(|e| fail(format!("{f}: {e}"))),
            );
        }
        lopts
    }

    // TRLC-LINKS: REQ-TC-030
    /// 3. boot stream: built with the kernel, checked and written to `out`; (words, blocks).
    fn boot_stream(&self, exe: &sharc_obj::Object, out: &Path) -> (usize, usize) {
        let lopts = self.ldr_options();
        let kernel = sharc_ldr::kernel::kernel_words_for(exe.flags, lopts.ext_init.as_ref())
            .unwrap_or_else(|e| fail(e));
        let built = sharc_ldr::build::build(exe, &kernel, &lopts).unwrap_or_else(|e| fail(e));
        for w in &built.warnings {
            eprintln!("sharc-build: warning: {w}");
        }
        let s = sharc_ldr::stream::walk(&built.words, sharc_ldr::stream::KERNEL_WORDS)
            .unwrap_or_else(|e| fail(e));
        if !s.problems.is_empty() {
            fail(format!("stream check failed: {:?}", s.problems));
        }
        std::fs::write(out, sharc_ldr::stream::words_to_bytes(&built.words))
            .unwrap_or_else(|e| fail(format!("{}: {e}", out.display())));
        (built.words.len(), s.blocks.len())
    }
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-033
/// Hardware-loop restrictions, effect-latency hazards and the ABI facts (sharc-binutils
/// abicheck) over the whole image (objects may come from elsewhere); exits on an error.
fn check_image(exe: &sharc_obj::Object, (elf, strict_dag): (&Path, bool)) {
    let mut loop_errors = 0;
    for (sec, at, f) in sharc_binutils::loopcheck::check_object(exe) {
        if f.error || (strict_dag && sharc_as::restrict::is_r1(&f.msg)) {
            loop_errors += 1;
            eprintln!(
                "{}: {sec} {:#x} {at}: error: {}",
                elf.display(),
                f.addr,
                f.msg
            );
        }
    }
    if loop_errors > 0 {
        fail(format!(
            "{loop_errors} hardware-loop, hazard or ABI error(s) (PGR 4-54..4-74, A-31..A-35, docs/abi.md)"
        ));
    }
}

// TRLC-LINKS: REQ-TC-030
/// The object or executable at `path`; exits on an error.
fn read_object(path: &Path) -> sharc_obj::Object {
    let bytes = std::fs::read(path).unwrap_or_else(|e| fail(format!("{}: {e}", path.display())));
    sharc_obj::Object::parse(&bytes).unwrap_or_else(|e| fail(e))
}

// ENGMODEL-LINKS: IF-TC-BINUTILS-CLI, DO-TC-EXECUTABLE, DO-TC-BOOT-STREAM
// TRLC-LINKS: REQ-TC-030
fn main() {
    if sharc_obj::version_asked("sharc-build") {
        return;
    }
    let Some(mut cli) = parse_args(std::env::args().skip(1).collect()) else {
        println!("{USAGE}");
        return;
    };
    let out = PathBuf::from(cli.out.clone().unwrap_or_else(|| fail("no -o OUT.ldr")));
    if cli.inputs.is_empty() {
        fail("no inputs");
    }
    let tmp = cli.tmp_dir();
    let faust = cli.faust_modules(&tmp, &out);
    let (objs, have_c) = cli.objects(&tmp, &faust);
    let elf = out.with_extension("elf");
    let map = out.with_extension("map");
    let flags = read_object(&objs[0]).flags;
    if cli.cflags.iter().any(|f| f.starts_with("-mcpu="))
        && flags & 0xff != cli.opts.cpu.elf_family()
    {
        fail(format!(
            "{} was not built for {}",
            objs[0].display(),
            cli.opts.cpu
        ));
    }
    let mem = cli.memory_map(flags);
    cli.link((&objs, have_c, &tmp), &mem, (&elf, &map));
    let exe = read_object(&elf);
    check_image(&exe, (&elf, cli.opts.strict_dag));
    let (words, blocks) = cli.boot_stream(&exe, &out);
    if cli.keep.is_none() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    print!("{}", sharc_binutils::size::size_report(&exe, &mem));
    println!(
        "\n{}: {} words ({} blocks), entry {:#x}; {} {}",
        out.display(),
        words,
        blocks,
        exe.entry,
        elf.display(),
        map.display()
    );
}
