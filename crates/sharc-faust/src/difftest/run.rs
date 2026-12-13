// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! One program of the differential test: generated, run in every flag set on every processor
//! and compared.

use super::compare::{compare, failure, field, verdict, EXACT_SETS, PASSING};
use super::proc::{run_for, stdout_of, Ran};
use super::program::{self, Skip, RATE};
use super::{Args, Via, NAME, SIGNALS};
use crate::json::{self, Value};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

/// The host driver of sharc-bench's x86 oracle, also used for the glibc builds.
const HOST_MAIN: &str = include_str!("../../../sharc-bench/host/host_main.c");

/// A program under test: its result object and what the runs share.
struct Prog<'a> {
    res: Value,
    a: &'a Args,
    /// The generated C.
    path: PathBuf,
    /// Faust's binary64 output with the same harness (glibc builds).
    path_double: Option<PathBuf>,
    /// The SIR path's harness and module.
    sim: Option<[PathBuf; 2]>,
    words: u64,
    nout: u64,
    /// The glibc builds' words by kind.
    refs: HashMap<&'static str, Vec<u32>>,
    /// The simulator's words by (flag set, processor).
    words_of: HashMap<(String, String), Vec<u32>>,
}

/// A simulator run: its words, the x86 oracle's and the cycles.
struct SimRun {
    sim: Vec<u32>,
    host: Vec<u32>,
    cycles: f64,
}

// TRLC-LINKS: REQ-TC-070
fn obj(items: Vec<(&str, Value)>) -> Value {
    Value::Obj(items.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

// TRLC-LINKS: REQ-TC-070
fn write(path: &Path, text: &str) -> Result<(), String> {
    std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

// TRLC-LINKS: REQ-TC-070
/// Hexadecimal words (sharc-bench's `out`/`host`, the x86 driver's lines).
fn hex_words<'v>(items: impl Iterator<Item = &'v str>) -> Result<Vec<u32>, String> {
    items
        .map(|w| u32::from_str_radix(w, 16).map_err(|e| format!("bad word {w}: {e}")))
        .collect()
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-525
/// The sharc-bench options of flag set `set`.
fn set_flags(set: &str) -> Result<&'static [&'static str], String> {
    match set {
        "O2" => Ok(&[]),
        "Os" => Ok(&["--os"]),
        "fast" => Ok(&["--fast"]),
        _ => Err(format!("unknown flag set {set}")),
    }
}

impl Prog<'_> {
    // TRLC-LINKS: REQ-TC-070, REQ-TC-525
    /// The simulator's words, the x86 oracle's and the cycles of one flag set on the path `via`
    /// (`c` or `sir`) and processor `cpu`; Err: the failure verdict object.
    fn sim_words(&self, set: &str, via: &str, cpu: &str) -> Result<SimRun, Value> {
        let fail = |e: String| {
            let tail: String = {
                let n = e.chars().count();
                e.chars().skip(n.saturating_sub(2000)).collect()
            };
            obj(vec![
                ("verdict", Value::Str(failure(&tail).into())),
                ("error", Value::Str(tail)),
            ])
        };
        let mut c = Command::new("nice");
        c.args(["-n", "10"]).arg(&self.a.sharc_bench);
        c.arg(self.path.file_name().unwrap_or_default());
        c.args(["--json", "--host-words", "--out", &self.words.to_string()]);
        c.args(set_flags(set).map_err(fail)?);
        if let (Some([h, k]), "sir") = (&self.sim, via) {
            c.arg("--sim")
                .arg(format!("{},{}", h.display(), k.display()));
        }
        if cpu != "adsp-2146x" {
            c.args(["--cpu", cpu]);
        }
        c.current_dir(self.path.parent().unwrap_or(Path::new(".")));
        c.env("SHARC_BENCH_MAX_STEPS", self.a.max_steps.to_string());
        let o = match run_for(c, self.a.timeout) {
            Ran::Done(o) => o,
            Ran::Timeout => return Err(obj(vec![("verdict", Value::Str("TIMEOUT".into()))])),
            Ran::Error(e) => return Err(fail(e)),
        };
        if !o.ok {
            let e = o.stderr.trim();
            return Err(fail(if e.is_empty() { o.status } else { e.into() }));
        }
        let j = json::parse(o.stdout.trim()).map_err(fail)?;
        let words = |k: &str| {
            let a = j.get(k).and_then(Value::as_arr).ok_or(format!("no {k}"))?;
            hex_words(a.iter().map(|w| w.as_str().unwrap_or("")))
        };
        let cycles = j
            .get("cycles")
            .and_then(Value::as_f64)
            .ok_or("no cycles".to_string());
        Ok(SimRun {
            sim: words("out").map_err(fail)?,
            host: words("host").map_err(fail)?,
            cycles: cycles.map_err(fail)?,
        })
    }

    // TRLC-LINKS: REQ-TC-070
    /// The program built against the system's libm (information only): `kind` strict, fast or
    /// double. None: no source for it.
    fn run_glibc(&self, kind: &str) -> Option<Result<Vec<u32>, String>> {
        let (src, flags): (&Path, &[&str]) = match kind {
            "strict" => (&self.path, &["-ffp-contract=off"]),
            "fast" => (&self.path, &["-ffast-math", "-mrecip=all"]),
            _ => (self.path_double.as_deref()?, &["-ffp-contract=off"]),
        };
        let exe = self.path.with_extension(format!("glibc_{kind}"));
        let driver = self.path.with_file_name("host_main.c");
        let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
        let mut c = Command::new(cc);
        c.arg("-O2")
            .args(flags)
            .args(["-msse2", "-mfpmath=sse", "-w"]);
        c.arg(src).arg(&driver).arg("-lm").arg("-o").arg(&exe);
        let mut r = Command::new(&exe);
        r.arg(self.words.to_string());
        let words = write(&driver, HOST_MAIN)
            .and_then(|()| stdout_of(c, Duration::from_secs(300)))
            .and_then(|_| stdout_of(r, self.a.timeout))
            .and_then(|out| hex_words(out.split_whitespace()));
        Some(words)
    }

    // TRLC-LINKS: REQ-TC-070
    /// Writes the program from Faust's double-precision output next to it (`path_double`).
    fn double_c(&mut self) {
        let dsp = PathBuf::from(super::str_of(&self.res, "dsp"));
        let Ok(code) = program::faust(&dsp, &self.a.faust, ("c", "-double")) else {
            return;
        };
        let Ok(p) = program::program_c(&code, self.a.frames, self.a.settings) else {
            return;
        };
        let path = self.path.with_file_name(format!(
            "{}_double.c",
            self.path.file_stem().unwrap_or_default().to_string_lossy()
        ));
        if write(&path, &p.text).is_ok() {
            self.res
                .set("path_double", Value::Str(path.display().to_string()));
            self.path_double = Some(path);
        }
    }

    // TRLC-LINKS: REQ-TC-070
    /// The glibc builds' words (`strict`, `fast`, `double`) and the distances that measure the
    /// program's sensitivity to rounding: fast math against strict on x86, and binary32 against
    /// Faust's binary64 output.
    fn glibc_refs(&mut self) -> Result<(), String> {
        self.double_c();
        for kind in ["strict", "fast", "double"] {
            match self.run_glibc(kind) {
                Some(Ok(w)) => _ = self.refs.insert(kind, w),
                Some(Err(e)) => self
                    .res
                    .set("glibc_error", Value::Str(e.chars().take(300).collect())),
                None => {}
            }
        }
        self.distances()
    }

    // TRLC-LINKS: REQ-TC-070
    /// The glibc builds' distances from the strict one (fast math, binary64).
    fn distances(&mut self) -> Result<(), String> {
        let pairs = [
            ("fast", "x86_fast_vs_strict"),
            ("double", "float_vs_double"),
        ];
        for (kind, key) in pairs {
            if let (Some(strict), Some(w)) = (self.refs.get("strict"), self.refs.get(kind)) {
                let c = compare(strict, w)?;
                self.res.set(key, c);
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-070, REQ-TC-151, REQ-TC-525
    /// Runs and compares flag set `set` on processor `cpu`. With `--via both` the verdict is the
    /// SIR path's and `sir_vs_c` compares the paths.
    fn one_set(&mut self, set: &str, cpu: &str) -> Result<Value, String> {
        let via = if self.a.via == Via::C { "c" } else { "sir" };
        let run = match self.sim_words(set, via, cpu) {
            Ok(r) => r,
            Err(failed) => return Ok(self.after_failure(failed, set, cpu)),
        };
        let c = compare(&run.sim, &run.host)?;
        let mut out = obj(vec![
            (
                "verdict",
                Value::Str(verdict(set, &c, self.sensitivity()).into()),
            ),
            ("cycles", Value::Num(run.cycles)),
            ("vs_x86", c),
        ]);
        self.words_of
            .insert((set.to_string(), cpu.to_string()), run.sim);
        if self.a.via == Via::Both {
            self.with_c_path(&mut out, set, cpu)?;
        }
        self.extras(&mut out, (set, cpu), &run.host)?;
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-070
    /// The program's sensitivity to rounding: the larger relative distance of fast math against
    /// strict on x86 and of binary32 against binary64.
    fn sensitivity(&self) -> f64 {
        ["x86_fast_vs_strict", "float_vs_double"]
            .iter()
            .filter_map(|k| self.res.get(k))
            .map(|c| field(c, "rel"))
            .fold(0.0, f64::max)
    }

    // TRLC-LINKS: REQ-TC-151, REQ-TC-527
    /// A failed run of `set` (`failed`: its verdict) with `--via both` the C path's run beside it
    /// (`c_path`: its failure, or `ran` and its cycles), so that a crash shows whether it is the
    /// SIR path's alone.
    fn after_failure(&self, mut failed: Value, set: &str, cpu: &str) -> Value {
        if self.a.via == Via::Both {
            let c = self.sim_words(set, "c", cpu).map_or_else(
                |f| f,
                |r| {
                    obj(vec![
                        ("verdict", Value::Str("ran".into())),
                        ("cycles", Value::Num(r.cycles)),
                    ])
                },
            );
            failed.set("c_path", c);
        }
        failed
    }

    // TRLC-LINKS: REQ-TC-070, REQ-TC-525
    /// The WAV files (`--wav`, first processor) and the glibc distance (first flag set) of a run
    /// of `set` on `cpu` (`host`: the x86 oracle's words).
    fn extras(
        &self,
        out: &mut Value,
        (set, cpu): (&str, &str),
        host: &[u32],
    ) -> Result<(), String> {
        if let (Some(dir), true) = (&self.a.wav, cpu == self.a.cpus[0]) {
            self.wavs(dir, set, host)?;
        }
        if let (Some(strict), true) = (self.refs.get("strict"), set == self.a.sets[0]) {
            out.set("glibc_vs_x86", compare(strict, host)?);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-151, REQ-TC-528
    /// `--via both`: the C path's run of the same set and its comparison with the SIR path's
    /// words (`sir_vs_c`, `c_cycles`), or the failing C path (`c_path`), which replaces a passing
    /// verdict with `C-...`; differing words make it `SIR-DIFFERS`.
    fn with_c_path(&self, out: &mut Value, set: &str, cpu: &str) -> Result<(), String> {
        match self.sim_words(set, "c", cpu) {
            Err(f) => {
                let v = format!("C-{}", super::str_of(&f, "verdict"));
                out.set("c_path", f);
                if PASSING.contains(&super::str_of(out, "verdict")) {
                    out.set("verdict", Value::Str(v));
                }
            }
            Ok(r) => {
                let mine = &self.words_of[&(set.to_string(), cpu.to_string())];
                let c = compare(mine, &r.sim)?;
                let differs = field(&c, "diff") != 0.0;
                out.set("sir_vs_c", c);
                out.set("c_cycles", Value::Num(r.cycles));
                if differs {
                    out.set("verdict", Value::Str("SIR-DIFFERS".into()));
                }
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-525, REQ-TC-526
    /// [`Self::one_set`] on a processor after the first, with `vs_cpu` (the words against the
    /// first processor's): in an exact set a difference makes a passing verdict
    /// `TARGET-DIFFERS`.
    fn target_set(&mut self, set: &str, cpu: &str) -> Result<Value, String> {
        let mut out = self.one_set(set, cpu)?;
        let first = self
            .words_of
            .get(&(set.to_string(), self.a.cpus[0].clone()));
        let got = self.words_of.get(&(set.to_string(), cpu.to_string()));
        let (Some(first), Some(got)) = (first, got) else {
            return Ok(out);
        };
        let vs = compare(got, first)?;
        let differs = field(&vs, "diff") != 0.0;
        out.set("vs_cpu", vs);
        if differs && EXACT_SETS.contains(&set) && PASSING.contains(&super::str_of(&out, "verdict"))
        {
            out.set("verdict", Value::Str("TARGET-DIFFERS".into()));
        }
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-070
    /// The simulator's words of `set`, the x86 oracle's and their difference as WAV files.
    fn wavs(&self, dir: &Path, set: &str, host: &[u32]) -> Result<(), String> {
        let sim = &self.words_of[&(set.to_string(), self.a.cpus[0].clone())];
        std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        let clean = |w: &u32| {
            let x = f64::from(f32::from_bits(*w));
            if x.is_finite() {
                x
            } else {
                0.0
            }
        };
        let fs: Vec<f64> = sim.iter().map(clean).collect();
        let fh: Vec<f64> = host.iter().map(clean).collect();
        let diff: Vec<f64> = fs.iter().zip(&fh).map(|(x, y)| x - y).collect();
        let name = super::str_of(&self.res, "program");
        let ch = u16::try_from(self.nout).map_err(|e| e.to_string())?;
        write_wav(&dir.join(format!("{name}_sharc_{set}.wav")), &fs, ch)?;
        write_wav(&dir.join(format!("{name}_x86.wav")), &fh, ch)?;
        write_wav(&dir.join(format!("{name}_diff_{set}.wav")), &diff, ch)
    }
}

// TRLC-LINKS: REQ-TC-070
/// A 32-bit float WAV file (format 3).
fn write_wav(path: &Path, samples: &[f64], channels: u16) -> Result<(), String> {
    let data: Vec<u8> = samples
        .iter()
        .flat_map(|x| (*x as f32).to_le_bytes())
        .collect();
    let ch = u32::from(channels);
    let mut fmt = Vec::new();
    fmt.extend(3u16.to_le_bytes());
    fmt.extend(channels.to_le_bytes());
    fmt.extend(RATE.to_le_bytes());
    fmt.extend((RATE * 4 * ch).to_le_bytes());
    fmt.extend((4 * channels).to_le_bytes());
    fmt.extend(32u16.to_le_bytes());
    let len = |v: &[u8]| u32::try_from(v.len()).unwrap_or(u32::MAX).to_le_bytes();
    let mut f = b"RIFF".to_vec();
    f.extend((4 + 8 + fmt.len() as u32 + 8 + data.len() as u32).to_le_bytes());
    f.extend(b"WAVEfmt ");
    f.extend(len(&fmt));
    f.extend(&fmt);
    f.extend(b"data");
    f.extend(len(&data));
    f.extend(&data);
    std::fs::write(path, f).map_err(|e| format!("{}: {e}", path.display()))
}

// TRLC-LINKS: REQ-TC-151
/// Writes the SIR module and its harness next to the C program.
fn sir_program(p: &mut Prog, dsp: &Path, nin: u64) -> Result<(), Skip> {
    let text = program::faust(dsp, &p.a.faust_sir, ("sir", "-single"))?;
    let class = crate::gen::sir_class(&text, NAME)
        .ok_or_else(|| Skip("faust -lang sir: no class header".into()))?;
    if (class.inputs, class.outputs) != (nin, p.nout) {
        return Err(Skip(
            "harness error: SIR and C channel counts differ".into(),
        ));
    }
    let base = p.path.with_extension("");
    let module = PathBuf::from(format!("{}_k.sir", base.display()));
    let harness = PathBuf::from(format!("{}_h.c", base.display()));
    let c_text = std::fs::read_to_string(&p.path).map_err(|e| Skip(e.to_string()))?;
    let h = program::sir_harness(&c_text, class.words)
        .ok_or_else(|| Skip("harness error: no harness in the C program".into()))?;
    write(&module, &program::place_sir(&text)).map_err(Skip)?;
    write(&harness, &h).map_err(Skip)?;
    let paths = [&harness, &module].map(|x| Value::Str(x.display().to_string()));
    p.res.set("sim", Value::Arr(paths.to_vec()));
    p.sim = Some([harness, module]);
    Ok(())
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-151
/// Generates the C (and with `--via sir|both` the SIR module and harness) of one program: the
/// program, or Err(Ok(result)) when it is skipped, Err(Err(message)) on a harness error.
fn prepare<'a>(dsp: &str, name: &str, a: &'a Args) -> Result<Prog<'a>, Result<Value, String>> {
    let mut res = obj(vec![
        ("program", Value::Str(name.into())),
        ("dsp", Value::Str(dsp.into())),
        ("sets", Value::Obj(Vec::new())),
    ]);
    let generated = program::faust(Path::new(dsp), &a.faust, ("c", "-single"))
        .and_then(|code| program::program_c(&code, a.frames, a.settings));
    let c = match generated {
        Ok(c) => c,
        Err(Skip(why)) => {
            res.set("skip", Value::Str(why));
            return Err(Ok(res));
        }
    };
    let dir = a.work.join(name);
    let path = dir.join(format!("{name}.c"));
    std::fs::create_dir_all(&dir)
        .map_err(|e| format!("{}: {e}", dir.display()))
        .and_then(|()| write(&path, &c.text))
        .map_err(Err)?;
    let words = u64::from(a.settings) * SIGNALS as u64 * u64::from(a.frames) * c.nout;
    for (k, v) in [
        ("path", Value::Str(path.display().to_string())),
        ("nin", Value::Num(c.nin as f64)),
        ("nout", Value::Num(c.nout as f64)),
        ("words", Value::Num(words as f64)),
    ] {
        res.set(k, v);
    }
    let mut p = Prog {
        res,
        a,
        path,
        path_double: None,
        sim: None,
        words,
        nout: c.nout,
        refs: HashMap::new(),
        words_of: HashMap::new(),
    };
    if a.via != Via::C {
        if let Err(Skip(why)) = sir_program(&mut p, Path::new(dsp), c.nin) {
            p.res.set("skip", Value::Str(format!("sir: {why}")));
            return Err(Ok(p.res));
        }
    }
    Ok(p)
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-525, REQ-TC-526
/// Generates, runs and compares one program in every flag set on every processor: its result.
pub fn test_program(dsp: &str, name: &str, a: &Args) -> Result<Value, String> {
    let mut p = match prepare(dsp, name, a) {
        Ok(p) => p,
        Err(done) => return done,
    };
    p.glibc_refs()?;
    let cpu0 = a.cpus[0].clone();
    let sets = a
        .sets
        .iter()
        .map(|s| Ok((s.clone(), p.one_set(s, &cpu0)?)))
        .collect::<Result<Vec<_>, String>>()?;
    p.res.set("sets", Value::Obj(sets));
    let mut targets = Vec::new();
    for cpu in &a.cpus[1..] {
        let sets = a
            .sets
            .iter()
            .map(|s| Ok((s.clone(), p.target_set(s, cpu)?)))
            .collect::<Result<Vec<_>, String>>()?;
        targets.push((cpu.clone(), Value::Obj(sets)));
    }
    if !targets.is_empty() {
        p.res.set("targets", Value::Obj(targets));
    }
    Ok(p.res)
}
