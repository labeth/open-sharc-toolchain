// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! The program description read by the analyser: sources and flags, owned memory, entry
//! points, allocators, contracts of assembly functions and accepted assumptions.
//!
//! One directive per line, `#` starts a comment, paths are relative to `root` (itself
//! relative to the configuration file). Directives:
//!
//! ```text
//! root ../..                                  base of the paths below
//! flags -I dsp/include -DX=1                  sharc-cc flags of every following source
//! source dsp/lib/*.c [-O2 ...]                C sources ('*' in the file name), extra flags
//! exclude dsp/engine/hw_*.c                   drop matching sources added before
//! optimize-list dsp/board/hot_files.txt     -O2 for the sources added before whose
//!                                             `dir-stem` is listed, -Os for the others
//! mem dsp/board/engine21469.mem               linker memory map (labels absolute accesses)
//! owned-defines dsp/engine/board_dsp.h EXT_ARENA LOOP_ARENA
//!                                             owned DDR2 arenas from X_BASE / X_WORDS
//! owned dm 0x0 0x3ffff IOP registers          an owned absolute range (inclusive), a name
//! entry main                                  analysed with no (or unknown) arguments
//! entry-any proto_rx                          arguments unknown: pointers get regions of
//!                                             unknown size, accesses through them state
//!                                             the size they need
//! entry-with f max=64 a0=256 a1=a2             pointer argument 0 points to 256 words, 1 to
//!                                             as many as int argument 2 (0..=max);
//!                                             a0=5135@ohl: one object shared by all entries
//!                                             naming `ohl`, holding what they store
//! alloc mem_alloc 0 zeroed                    allocator: null or a fresh object of at
//!                                             least arg0 words (zeroed | raw)
//! alloc mem_alloc_hot 0 zeroed slot=1         one that also stores the result where arg 1 points
//! contexts 64                                 call contexts kept per function (default 12): the
//!                                             calls beyond are merged into the last one, so the
//!                                             verdict may become "possibly out of bounds", and
//!                                             never "proven" for want of a context
//! steps 20000000                              steps before the check gives up
//!                                             (default 4500000): a count, so that the verdict is
//!                                             the same on every machine
//! extern-data _tbl 256                        size in words of a data symbol defined in asm
//! read-only inputs _tbl                       a store to these is an error: `inputs` is what a block class is given to
//!                                             read (samples, channel tables, event words)
//! asm mem_zero writes 0 0 a1-1                assembly function contract: it writes arg0
//!                                             at word offsets 0 .. arg1-1 (reads|writes|
//!                                             clears, which writes zeros;
//!                                             bounds: constants, aN, aN+c, aN-c, m*aN+c)
//!                                             (also `writes-object N`: any word of the
//!                                             objects arg N points into; `writes-via N`:
//!                                             of the objects whose addresses its words hold)
//! asm-ref dsp/lib/fx_kern.c fx_copy fx_damp   assembly functions analysed through their C
//!                                             reference (the file built with -DDSP_HOST)
//! havoc rx_ring spi_dma_rx_done              objects written by DMA or assembly: any value (a
//!                                             volatile object has any value without it)
//! asm-pure dm_ifloor                          assembly function without memory accesses
//! blockclass n_in=1 n_out=2 n_params=3 state=5 init=6 param=7 process=8 event=9 reset=10
//!            idle=11 words=12 buf=32 n=32 event_max=60 [event_kinds=1:2,2:1,7:n]
//!                                             the block-class contract (see analyze.rs)
//! defines HEADER                            #define values (register names below)
//! dma-reg SPI ii=IISPI c=CSPI im=IMSPI        a DMA channel programmed by its registers
//! dma-tcb rx_tcb stride=4 c=1 im=2 ii=3       an array of transfer control blocks
//!                                             (every buffer base + (C-1)*IM must stay
//!                                             in the buffer's object, HWR 3-35)
//! review looper_proc blocks/looper.c:294 why  an access proved by hand (the analysis lacks the
//!                                             relation): NEEDS-ASSUMPTION A-REVIEW with the text
//! assume A-ID 2026-11-27 text...              an accepted assumption (id, date, text)
//! ```

use std::path::{Path, PathBuf};

use crate::link::Source;

#[derive(Clone, Debug)]
pub struct Owned {
    pub space: sir::Space,
    pub lo: u64,
    pub hi: u64,
    pub name: String,
}

/// A bound of an assembly contract: `arg + c` or a constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bound {
    Const(i64),
    Arg(usize, i64),
    /// `m * aN + c`.
    ArgMul(usize, i64, i64),
}

#[derive(Clone, Debug)]
pub struct AsmAccess {
    pub write: bool,
    /// It writes zeros (`clears`).
    pub zero: bool,
    pub arg: usize,
    pub lo: Bound,
    pub hi: Bound,
    /// Range, whole object, or the objects whose addresses the argument's words hold.
    pub scope: Scope,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    Range,
    /// Any word of the objects the argument points into (`writes-object N`).
    Object,
    /// Any word of the objects whose addresses are stored in the words the argument points
    /// to (`writes-via N`: a relocation step patching through a table of bases).
    Via,
}

#[derive(Clone, Debug)]
pub struct BlockClass {
    pub n_in: usize,
    pub n_out: usize,
    pub n_params: usize,
    pub state: usize,
    pub init: usize,
    pub param: usize,
    pub process: usize,
    pub event: usize,
    pub reset: usize,
    pub idle: usize,
    pub words: u32,
    pub buf: u32,
    pub n: u32,
    pub event_max: u32,
    /// Event kinds with their word count (`None`: any count up to `event_max`); empty
    /// means one context with any kind.
    pub event_kinds: Vec<(u32, Option<u32>)>,
}

#[derive(Clone, Debug)]
pub struct Assumption {
    pub id: String,
    pub date: String,
    pub text: String,
}

/// An entry with argument contracts: function, (argument, size, shared object name), the
/// largest value of a size argument.
pub type EntryWith = (String, Vec<(usize, Bound, Option<String>)>, u64);

/// An allocator function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Alloc {
    pub name: String,
    /// The argument with the number of words.
    pub size: usize,
    /// Its objects are zero (else they hold anything).
    pub zeroed: bool,
    /// The argument that points to the word where it stores the result too.
    pub slot: Option<usize>,
}

#[derive(Clone, Debug, Default)]
pub struct Config {
    pub root: PathBuf,
    pub sources: Vec<Source>,
    pub mem: Option<PathBuf>,
    pub owned: Vec<Owned>,
    pub entries: Vec<(String, bool)>,
    /// Entries with argument contracts: (function, [(arg, size)], max for symbolic sizes).
    pub entries_with: Vec<EntryWith>,
    pub allocs: Vec<Alloc>,
    /// Call contexts kept per function (else [`crate::analyze::MAX_CTX`]).
    pub contexts: Option<usize>,
    /// Steps before the check gives up (else [`crate::analyze::MAX_STEPS`]).
    pub steps: Option<u64>,
    pub extern_data: Vec<(String, u32)>,
    /// What may only be read: global data, and `inputs` for what a block class is given.
    pub read_only: Vec<String>,
    pub asm: Vec<(String, Vec<AsmAccess>)>,
    pub blockclass: Option<BlockClass>,
    pub assumptions: Vec<Assumption>,
    /// `#define` values loaded by `defines` (register names for `dma-reg`).
    pub defs: Vec<(String, u64)>,
    /// DMA channels programmed through registers: name, II, C, IM addresses.
    pub dma_regs: Vec<(String, u64, u64, Option<u64>)>,
    /// TCB arrays: global, words per TCB, offsets of C, IM, II.
    pub dma_tcbs: Vec<(String, u32, u32, u32, u32)>,
    /// Assembly functions analysed through their C reference: the source (compiled with
    /// -DDSP_HOST and the flags in effect) and the function names.
    pub asm_refs: Vec<(Source, Vec<String>)>,
    /// Objects written outside the C program (receive DMA, assembly interrupt handlers):
    /// every word may hold any value.
    pub havoc: Vec<String>,
    /// Reviewed accesses the analysis cannot prove (function, file:line, the argument).
    pub reviews: Vec<(String, String, String)>,
}

// TRLC-LINKS: REQ-TC-120
fn num(s: &str) -> Result<u64, String> {
    let r = if let Some(h) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(h.trim_end_matches('u'), 16)
    } else {
        s.trim_end_matches('u').parse()
    };
    r.map_err(|_| format!("bad number {}", s))
}

// TRLC-LINKS: REQ-TC-120, REQ-TC-121
/// `n`, `n+c` or `n-c` after the `a` of an argument bound: (n, c).
fn arg_offset(r: &str) -> Option<(&str, i64)> {
    let Some(p) = r.find(['+', '-']) else {
        return Some((r, 0));
    };
    let c: i64 = r[p + 1..].parse().ok()?;
    Some((&r[..p], if &r[p..p + 1] == "-" { -c } else { c }))
}

// TRLC-LINKS: REQ-TC-120, REQ-TC-121
fn bound(s: &str) -> Result<Bound, String> {
    let bad = || format!("bad bound {}", s);
    if let Some((m, r)) = s.split_once('*') {
        let m: i64 = m.parse().map_err(|_| bad())?;
        return match bound(r)? {
            Bound::Arg(k, c) => Ok(Bound::ArgMul(k, m, c)),
            _ => Err(bad()),
        };
    }
    let Some(r) = s.strip_prefix('a') else {
        return Ok(Bound::Const(s.parse().map_err(|_| bad())?));
    };
    let (a, c) = arg_offset(r).ok_or_else(bad)?;
    Ok(Bound::Arg(a.parse().map_err(|_| bad())?, c))
}

// TRLC-LINKS: REQ-TC-120
/// Expands `dir/pre*post` against the directory listing (sorted).
fn glob(root: &Path, pat: &str) -> Result<Vec<String>, String> {
    let p = root.join(pat);
    let file = p.file_name().unwrap().to_string_lossy().to_string();
    if !file.contains('*') {
        return Ok(vec![p.to_string_lossy().to_string()]);
    }
    let (pre, post) = file.split_once('*').unwrap();
    let dir = p.parent().unwrap();
    let mut v = Vec::new();
    for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {}", dir.display(), e))? {
        let n = e
            .map_err(|e| e.to_string())?
            .file_name()
            .to_string_lossy()
            .to_string();
        if n.starts_with(pre) && n.ends_with(post) && n.len() >= pre.len() + post.len() {
            v.push(dir.join(&n).to_string_lossy().to_string());
        }
    }
    v.sort();
    Ok(v)
}

// TRLC-LINKS: REQ-TC-120
fn kv(words: &[&str], key: &str) -> Result<u64, String> {
    for w in words {
        if let Some(v) = w.strip_prefix(key).and_then(|r| r.strip_prefix('=')) {
            return num(v);
        }
    }
    Err(format!("blockclass needs {}=", key))
}

// TRLC-LINKS: REQ-TC-120
/// The name and value of a `#define NAME number` line.
fn define_of(l: &str) -> Option<(String, u64)> {
    let w: Vec<&str> = l.split_whitespace().collect();
    if w.len() < 3 || w[0] != "#define" {
        return None;
    }
    num(w[2]).ok().map(|n| (w[1].to_string(), n))
}

// TRLC-LINKS: REQ-TC-120
fn defines(path: &Path) -> Result<Vec<(String, u64)>, String> {
    let t = std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path.display(), e))?;
    Ok(t.lines().filter_map(define_of).collect())
}

/// One directive line: its index and words.
struct Line<'a> {
    ln: usize,
    w: Vec<&'a str>,
}

impl Line<'_> {
    // TRLC-LINKS: REQ-TC-120
    fn err(&self, m: String) -> String {
        format!("line {}: {}", self.ln + 1, m)
    }

    // TRLC-LINKS: REQ-TC-120
    /// At least `n` words (the directive and `n - 1` operands).
    fn need(&self, n: usize) -> Result<(), String> {
        if self.w.len() < n {
            Err(self.err(format!("{} needs {} operands", self.w[0], n - 1)))
        } else {
            Ok(())
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn num(&self, s: &str) -> Result<u64, String> {
        num(s).map_err(|e| self.err(e))
    }

    // TRLC-LINKS: REQ-TC-120, REQ-TC-121
    fn bound(&self, s: &str) -> Result<Bound, String> {
        bound(s).map_err(|e| self.err(e))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The `key=value` number of the words from `from`.
    fn kv(&self, from: usize, key: &str) -> Result<u64, String> {
        kv(&self.w[from..], key).map_err(|e| self.err(e))
    }
}

// TRLC-LINKS: REQ-TC-120
/// The `dir-stem` of a source (build.sh's name for the per-file optimisation).
fn dir_stem(path: &str) -> String {
    let p = Path::new(path);
    let dir = p
        .parent()
        .and_then(|d| d.file_name())
        .map(|d| d.to_string_lossy().to_string())
        .unwrap_or_default();
    let stem = p
        .file_stem()
        .map(|d| d.to_string_lossy().to_string())
        .unwrap_or_default();
    format!("{}-{}", dir, stem)
}

// TRLC-LINKS: REQ-TC-120
/// One argument contract of `entry-with`: `aK=SIZE` or `aK=SIZE@name` (SIZE@name: one
/// object shared by every entry naming it, holding what those functions store; its init
/// function runs first).
fn arg_contract(l: &Line, k: &str, b: &str) -> Result<(usize, Bound, Option<String>), String> {
    let k: usize = k
        .strip_prefix('a')
        .and_then(|k| k.parse().ok())
        .ok_or_else(|| l.err(format!("bad argument {}", k)))?;
    let (b, shared) = match b.split_once('@') {
        Some((b, n)) => (b, Some(n.to_string())),
        None => (b, None),
    };
    Ok((k, l.bound(b)?, shared))
}

// TRLC-LINKS: REQ-TC-121
/// One access of an `asm` contract at word `i`, and the number of words it takes.
fn asm_access(l: &Line, i: usize) -> Result<(AsmAccess, usize), String> {
    let w = &l.w;
    if matches!(w[i], "writes-object" | "writes-via") {
        l.need(i + 2)?;
        let scope = if w[i] == "writes-object" {
            Scope::Object
        } else {
            Scope::Via
        };
        let a = AsmAccess {
            write: true,
            zero: false,
            arg: l.num(w[i + 1])? as usize,
            lo: Bound::Const(0),
            hi: Bound::Const(0),
            scope,
        };
        return Ok((a, 2));
    }
    if i + 4 > w.len() {
        return Err(l.err("asm access needs reads|writes|clears arg lo hi".into()));
    }
    let (write, zero) = match w[i] {
        "writes" => (true, false),
        "clears" => (true, true),
        "reads" => (false, false),
        s => return Err(l.err(format!("bad access kind {}", s))),
    };
    let a = AsmAccess {
        scope: Scope::Range,
        write,
        zero,
        arg: l.num(w[i + 1])? as usize,
        lo: l.bound(w[i + 2])?,
        hi: l.bound(w[i + 3])?,
    };
    Ok((a, 4))
}

// TRLC-LINKS: REQ-TC-120
/// One `kind:count` of a block class's event kinds (`n`: any count).
fn event_kind(l: &Line, kv: &str) -> Result<(u32, Option<u32>), String> {
    let (k, n) = kv
        .split_once(':')
        .ok_or_else(|| l.err(format!("bad event kind {}", kv)))?;
    let k = l.num(k)? as u32;
    let n = if n == "n" {
        None
    } else {
        Some(l.num(n)? as u32)
    };
    Ok((k, n))
}

// TRLC-LINKS: REQ-TC-120
/// The event kinds of a `blockclass` line.
fn event_kinds(l: &Line) -> Result<Vec<(u32, Option<u32>)>, String> {
    match l.w.iter().find_map(|x| x.strip_prefix("event_kinds=")) {
        None => Ok(Vec::new()),
        Some(list) => list.split(',').map(|kv| event_kind(l, kv)).collect(),
    }
}

/// The parser state: the configuration so far and the flags in effect.
struct Parser<'d> {
    c: Config,
    flags: Vec<String>,
    dir: &'d Path,
}

impl Parser<'_> {
    // TRLC-LINKS: REQ-TC-120
    fn directive(&mut self, l: &Line) -> Result<(), String> {
        match l.w[0] {
            "root" | "flags" | "source" | "optimize-list" | "exclude" | "mem" => self.sources(l),
            "owned-defines" | "owned" | "defines" | "dma-reg" | "dma-tcb" => self.memory(l),
            "entry" | "entry-any" | "entry-with" | "alloc" | "contexts" | "steps"
            | "extern-data" | "read-only" | "havoc" => self.program(l),
            "asm" | "asm-ref" | "asm-pure" | "blockclass" => self.contracts(l),
            "review" | "assume" => self.accepted(l),
            d => Err(l.err(format!("unknown directive {}", d))),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn sources(&mut self, l: &Line) -> Result<(), String> {
        match l.w[0] {
            "root" => {
                l.need(2)?;
                self.c.root = self.dir.join(l.w[1]);
            }
            "flags" => {
                self.flags = l.w[1..]
                    .iter()
                    .map(|f| expand_flag(f, &self.c.root))
                    .collect();
            }
            "source" => self.source(l)?,
            "optimize-list" => self.optimize_list(l)?,
            "exclude" => {
                l.need(2)?;
                let ex = glob(&self.c.root, l.w[1]).map_err(|e| l.err(e))?;
                self.c.sources.retain(|s| !ex.contains(&s.path));
            }
            _ => {
                l.need(2)?;
                self.c.mem = Some(self.c.root.join(l.w[1]));
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    fn source(&mut self, l: &Line) -> Result<(), String> {
        l.need(2)?;
        for p in glob(&self.c.root, l.w[1]).map_err(|e| l.err(e))? {
            let mut fl = self.flags.clone();
            fl.extend(l.w[2..].iter().map(|s| s.to_string()));
            self.c.sources.push(Source { path: p, flags: fl });
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// build.sh's per-file optimisation: "dir-stem" listed -> -O2, else -Os.
    fn optimize_list(&mut self, l: &Line) -> Result<(), String> {
        l.need(2)?;
        let t = std::fs::read_to_string(self.c.root.join(l.w[1]))
            .map_err(|e| l.err(format!("{}: {}", l.w[1], e)))?;
        let hot: Vec<String> = t
            .lines()
            .map(|l| l.trim().to_string())
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .collect();
        for s in &mut self.c.sources {
            let o = if hot.contains(&dir_stem(&s.path)) {
                "-O2"
            } else {
                "-Os"
            };
            s.flags.push(o.to_string());
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    fn memory(&mut self, l: &Line) -> Result<(), String> {
        match l.w[0] {
            "owned-defines" => self.owned_defines(l),
            "owned" => self.owned(l),
            "defines" => {
                l.need(2)?;
                let d = defines(&self.c.root.join(l.w[1])).map_err(|e| l.err(e))?;
                self.c.defs.extend(d);
                Ok(())
            }
            "dma-reg" => self.dma_reg(l),
            _ => self.dma_tcb(l),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn owned_defines(&mut self, l: &Line) -> Result<(), String> {
        l.need(3)?;
        let d = defines(&self.c.root.join(l.w[1])).map_err(|e| l.err(e))?;
        for name in &l.w[2..] {
            let get = |s: &str| {
                d.iter()
                    .find(|(n, _)| n == &format!("{}_{}", name, s))
                    .map(|x| x.1)
                    .ok_or_else(|| l.err(format!("{}_{} not defined", name, s)))
            };
            let (b, n) = (get("BASE")?, get("WORDS")?);
            self.c.owned.push(Owned {
                space: sir::Space::Dm,
                lo: b,
                hi: b + n - 1,
                name: name.to_string(),
            });
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    fn owned(&mut self, l: &Line) -> Result<(), String> {
        l.need(5)?;
        let space = match l.w[1] {
            "dm" => sir::Space::Dm,
            "pm" => sir::Space::Pm,
            s => return Err(l.err(format!("bad space {}", s))),
        };
        self.c.owned.push(Owned {
            space,
            lo: l.num(l.w[2])?,
            hi: l.num(l.w[3])?,
            name: l.w[4..].join(" "),
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// A register of `dma-reg`: a number or a defined name (`None` when not given).
    fn reg(&self, l: &Line, k: &str) -> Result<Option<u64>, String> {
        let Some(v) = l.w[2..]
            .iter()
            .find_map(|x| x.strip_prefix(k).and_then(|r| r.strip_prefix('=')))
        else {
            return Ok(None);
        };
        if let Ok(n) = num(v) {
            return Ok(Some(n));
        }
        self.c
            .defs
            .iter()
            .rev()
            .find(|(n, _)| n == v)
            .map(|x| Some(x.1))
            .ok_or_else(|| l.err(format!("register {} not defined", v)))
    }

    // TRLC-LINKS: REQ-TC-120
    /// `dma-reg NAME ii=REG c=REG [im=REG]`: a channel programmed by register.
    fn dma_reg(&mut self, l: &Line) -> Result<(), String> {
        l.need(4)?;
        let ii = self
            .reg(l, "ii")?
            .ok_or_else(|| l.err("dma-reg needs ii=".into()))?;
        let cc = self
            .reg(l, "c")?
            .ok_or_else(|| l.err("dma-reg needs c=".into()))?;
        let im = self.reg(l, "im")?;
        self.c.dma_regs.push((l.w[1].to_string(), ii, cc, im));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// `dma-tcb GLOBAL stride=4 c=1 im=2 ii=3`.
    fn dma_tcb(&mut self, l: &Line) -> Result<(), String> {
        l.need(2)?;
        self.c.dma_tcbs.push((
            l.w[1].to_string(),
            l.kv(2, "stride")? as u32,
            l.kv(2, "c")? as u32,
            l.kv(2, "im")? as u32,
            l.kv(2, "ii")? as u32,
        ));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    fn program(&mut self, l: &Line) -> Result<(), String> {
        match l.w[0] {
            "entry" | "entry-any" => {
                l.need(2)?;
                self.c
                    .entries
                    .push((l.w[1].to_string(), l.w[0] == "entry-any"));
            }
            "entry-with" => self.entry_with(l)?,
            "alloc" => {
                l.need(4)?;
                self.c.allocs.push(Alloc {
                    name: l.w[1].to_string(),
                    size: l.num(l.w[2])? as usize,
                    zeroed: l.w[3] == "zeroed",
                    slot: if l.w.len() > 4 {
                        Some(l.kv(4, "slot")? as usize)
                    } else {
                        None
                    },
                });
            }
            "contexts" => {
                l.need(2)?;
                self.c.contexts = Some(l.num(l.w[1])? as usize);
            }
            "steps" => {
                l.need(2)?;
                self.c.steps = Some(l.num(l.w[1])?);
            }
            _ => self.data(l)?,
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// What is known of global data.
    fn data(&mut self, l: &Line) -> Result<(), String> {
        let names = l.w[1..].iter().map(|x| x.to_string());
        match l.w[0] {
            "extern-data" => {
                l.need(3)?;
                let words = l.num(l.w[2])? as u32;
                self.c.extern_data.push((l.w[1].to_string(), words));
            }
            "read-only" => self.c.read_only.extend(names),
            _ => self.c.havoc.extend(names),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// `entry-with f max=N a0=256 a2=a3`: pointer arg k points to an object of that many
    /// words (a constant, or the value of int arg j, 0 <= it <= max).
    fn entry_with(&mut self, l: &Line) -> Result<(), String> {
        l.need(2)?;
        let mut v = Vec::new();
        let mut max = u32::MAX as u64;
        for x in &l.w[2..] {
            let (k, b) = x
                .split_once('=')
                .ok_or_else(|| l.err(format!("bad argument contract {}", x)))?;
            if k == "max" {
                max = l.num(b)?;
                continue;
            }
            v.push(arg_contract(l, k, b)?);
        }
        self.c.entries_with.push((l.w[1].to_string(), v, max));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-121
    fn contracts(&mut self, l: &Line) -> Result<(), String> {
        match l.w[0] {
            "asm" => self.asm(l),
            "asm-ref" => {
                l.need(3)?;
                let mut fl = self.flags.clone();
                fl.push("-DDSP_HOST".into());
                let path = self.c.root.join(l.w[1]).to_string_lossy().to_string();
                let names = l.w[2..].iter().map(|x| x.to_string()).collect();
                self.c.asm_refs.push((Source { path, flags: fl }, names));
                Ok(())
            }
            "asm-pure" => {
                for n in &l.w[1..] {
                    self.c.asm.push((n.to_string(), Vec::new()));
                }
                Ok(())
            }
            _ => self.blockclass(l),
        }
    }

    // TRLC-LINKS: REQ-TC-121
    fn asm(&mut self, l: &Line) -> Result<(), String> {
        l.need(2)?;
        let mut acc = Vec::new();
        let mut i = 2;
        while i < l.w.len() {
            let (a, n) = asm_access(l, i)?;
            acc.push(a);
            i += n;
        }
        self.c.asm.push((l.w[1].to_string(), acc));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    fn blockclass(&mut self, l: &Line) -> Result<(), String> {
        self.c.blockclass = Some(BlockClass {
            n_in: l.kv(1, "n_in")? as usize,
            n_out: l.kv(1, "n_out")? as usize,
            n_params: l.kv(1, "n_params")? as usize,
            state: l.kv(1, "state")? as usize,
            init: l.kv(1, "init")? as usize,
            param: l.kv(1, "param")? as usize,
            process: l.kv(1, "process")? as usize,
            event: l.kv(1, "event")? as usize,
            reset: l.kv(1, "reset")? as usize,
            idle: l.kv(1, "idle")? as usize,
            words: l.kv(1, "words")? as u32,
            buf: l.kv(1, "buf")? as u32,
            n: l.kv(1, "n")? as u32,
            event_max: l.kv(1, "event_max")? as u32,
            event_kinds: event_kinds(l)?,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    fn accepted(&mut self, l: &Line) -> Result<(), String> {
        l.need(4)?;
        if l.w[0] == "review" {
            let r = (l.w[1].to_string(), l.w[2].to_string(), l.w[3..].join(" "));
            self.c.reviews.push(r);
        } else {
            self.c.assumptions.push(Assumption {
                id: l.w[1].to_string(),
                date: l.w[2].to_string(),
                text: l.w[3..].join(" "),
            });
        }
        Ok(())
    }
}

impl Config {
    // TRLC-LINKS: REQ-TC-120
    pub fn parse_file(path: &Path) -> Result<Config, String> {
        let text =
            std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path.display(), e))?;
        let dir = path.parent().unwrap_or(Path::new(".")).to_path_buf();
        Config::parse(&text, &dir)
    }

    // ENGMODEL-LINKS: IF-TC-BOUNDS-CLI, DO-TC-BOUNDS-CONFIG
    // TRLC-LINKS: REQ-TC-120
    pub fn parse(text: &str, dir: &Path) -> Result<Config, String> {
        let mut p = Parser {
            c: Config {
                root: dir.to_path_buf(),
                ..Default::default()
            },
            flags: Vec::new(),
            dir,
        };
        for (ln, line) in text.lines().enumerate() {
            let line = line.split('#').next().unwrap_or("");
            let w: Vec<&str> = line.split_whitespace().collect();
            if !w.is_empty() {
                p.directive(&Line { ln, w })?;
            }
        }
        Ok(p.c)
    }

    // TRLC-LINKS: REQ-TC-121
    /// The contract of an assembly function, by C or assembly name.
    pub fn asm_contract(&self, name: &str) -> Option<&[AsmAccess]> {
        let c = crate::link::c_name(name);
        self.asm
            .iter()
            .find(|(n, _)| *n == c || n == name)
            .map(|(_, a)| a.as_slice())
    }
    // TRLC-LINKS: REQ-TC-120
    /// The allocator with this C or assembly name.
    pub fn alloc(&self, name: &str) -> Option<&Alloc> {
        let c = crate::link::c_name(name);
        self.allocs.iter().find(|a| a.name == c)
    }
}

// TRLC-LINKS: REQ-TC-120
/// `-I dir` paths relative to the root.
fn expand_flag(f: &str, root: &Path) -> String {
    if let Some(p) = f.strip_prefix("-I") {
        if !p.is_empty() && !p.starts_with('/') {
            return format!("-I{}", root.join(p).display());
        }
    }
    f.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parsed() -> Config {
        Config::parse(
            "asm mem_zero writes 0 0 a1-1\nalloc mem_alloc 0 zeroed\nowned dm 0 0x3ffff IOP regs\n\
             assume A-X 2026-11-27 something holds\n",
            Path::new("."),
        )
        .unwrap()
    }

    // TRLC-LINKS: REQ-TC-121
    #[test]
    fn parses_contracts() {
        let c = parsed();
        let a = c.asm_contract("_mem_zero").unwrap();
        assert_eq!(a[0].hi, Bound::Arg(1, -1));
        assert_eq!(bound("2*a1-1"), Ok(Bound::ArgMul(1, 2, -1)));
        let alloc = c.alloc("_mem_alloc").unwrap();
        assert_eq!((alloc.size, alloc.zeroed, alloc.slot), (0, true, None));
    }

    // TRLC-LINKS: REQ-TC-120
    #[test]
    fn parses_owned_memory_and_assumptions() {
        let c = parsed();
        assert_eq!(c.owned[0].hi, 0x3ffff);
        assert_eq!(c.assumptions[0].text, "something holds");
    }
}
