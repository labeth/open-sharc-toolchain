// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! The generator (docs/faust.md): Faust's C output made self-contained for sharc-cc, the SIR
//! module and its declarations, the sharc-bench harness, and the module header `sharc-build`
//! writes for a `.dsp` input.
//!
//! Faust runs as `faust -lang c -single -cn NAME` (binary32 throughout, the class named NAME).
//! Its output is made self-contained: `#include <stdlib.h>` is dropped and so are `newNAME()` /
//! `deleteNAME()`, the only users of calloc/free (libsharc-rt has no heap; a program places the
//! DSP struct itself), and the prelude declares the UI and metadata glue types and the integer
//! `max`/`min` a Faust architecture file would supply.

use crate::licence::{self, Pair};
use crate::text;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The Faust release the generator and tools/faust-sir are built for.
pub const FAUST_VERSION: &str = "2.79.3";

/// An error of the generator, with the message it prints.
#[derive(Debug)]
pub struct Error(pub String);

impl std::fmt::Display for Error {
    // TRLC-LINKS: REQ-TC-055
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl From<licence::Refused> for Error {
    // TRLC-LINKS: REQ-TC-055
    fn from(r: licence::Refused) -> Error {
        Error(r.to_string().trim_end().to_string())
    }
}

// TRLC-LINKS: REQ-TC-055
fn err<T>(m: impl Into<String>) -> Result<T, Error> {
    Err(Error(m.into()))
}

/// What to generate. `dsp` and `out` are shown in the header as given.
#[derive(Clone, Debug, Default)]
pub struct Request {
    /// The C name of the DSP (`-cn NAME`): the struct type and the function suffix.
    pub name: String,
    /// The Faust source.
    pub dsp: String,
    /// The C output file (`OUT.c`; the SIR files are `OUT.sir` and `OUT_h.c`).
    pub out: String,
    /// Append the sharc-bench harness.
    pub bench: bool,
    /// Reorder the DSP struct: scalars (most used first), then arrays (smallest first).
    pub scalars_first: bool,
    /// The directory Faust runs in (None: the current one); `dsp` is relative to it.
    pub cwd: Option<PathBuf>,
    /// Environment variables for Faust (the backend's switches, `FAUST_SIR_EVENTS=0`).
    pub env: Vec<(String, String)>,
    /// Words appended to the DSP struct of the SIR path for the compiler (`--reserve N`,
    /// [`reserve_sir`]); 0: none.
    pub reserve: u64,
    /// Words of the reserve's part in program memory (`--reserve-pm N`, with a reserve):
    /// the struct gets one more word, which holds the address of each instance's own block
    /// of N words in program memory (docs/design/clocking.md 4.18); 0: none.
    pub reserve_pm: u64,
}

// TRLC-LINKS: REQ-TC-055
/// Runs `faust` with `args` in the request's directory: its standard output, or the message.
fn run(faust: &Path, args: &[&str], req: &Request) -> Result<String, String> {
    let mut c = Command::new(faust);
    c.args(args);
    if let Some(d) = &req.cwd {
        c.current_dir(d);
    }
    c.envs(req.env.iter().map(|(k, v)| (k, v)));
    let o = c
        .output()
        .map_err(|e| format!("cannot run {}: {e}", faust.display()))?;
    if !o.status.success() {
        return Err(String::from_utf8_lossy(&o.stderr).trim().to_string());
    }
    String::from_utf8(o.stdout).map_err(|e| format!("{}: {e}", faust.display()))
}

// TRLC-LINKS: REQ-TC-055
// ENGMODEL-LINKS: DO-TC-FAUST-PROGRAM
/// Faust's C output of the request's program (`faust -lang c -single -cn NAME DSP`).
pub fn faust_c(faust: &Path, req: &Request) -> Result<String, Error> {
    let args = ["-lang", "c", "-single", "-cn", &req.name, &req.dsp];
    run(faust, &args, req).or_else(|e| {
        err(format!(
            "faust failed on {}{}",
            req.dsp,
            if e.is_empty() {
                String::new()
            } else {
                format!(": {e}")
            }
        ))
    })
}

// TRLC-LINKS: REQ-TC-055
// ENGMODEL-LINKS: FLOW-TC-FAUST-SIR, IF-TC-FAUST-SIR, DO-TC-FAUST-PROGRAM, DO-TC-SIR-MODULE
/// The SIR module of the request's program (`faust-sir -lang sir -single -cn NAME DSP`).
pub fn faust_sir(faust_sir: &Path, req: &Request) -> Result<String, Error> {
    let args = ["-lang", "sir", "-single", "-cn", &req.name, &req.dsp];
    run(faust_sir, &args, req)
        .or_else(|e| err(format!("faust -lang sir failed on {}: {e}", req.dsp)))
}

// TRLC-LINKS: REQ-TC-055
/// Removes every `head ... tail` span of `code` (shortest), leaving a newline: (code, count).
fn remove_spans(code: &str, head: &str, tail: &str) -> (String, usize) {
    let mut out = String::new();
    let mut from = 0;
    let mut n = 0;
    while let Some((a, b)) = text::span(code, (head, tail), from) {
        out.push_str(&code[from..a]);
        out.push('\n');
        from = b;
        n += 1;
    }
    out.push_str(&code[from..]);
    (out, n)
}

// TRLC-LINKS: REQ-TC-055
/// Faust's C output without its heap and `stdlib.h` use.
pub fn adapt(code: &str, name: &str) -> Result<String, Error> {
    let mut code = code.replace("#include <stdlib.h>\n", "");
    let spans = [
        format!("\n{name}* new{name}() {{"),
        format!("\nvoid delete{name}({name}* dsp) {{"),
    ];
    for head in &spans {
        let (c, n) = remove_spans(&code, head, "\n}\n");
        if n != 1 {
            return err("unexpected Faust output (allocation function not found)");
        }
        code = c;
    }
    Ok(code)
}

// TRLC-LINKS: REQ-TC-055
/// `HEAD[N]` as (HEAD, Some(N)), or `decl` as (decl, None).
fn array_suffix(decl: &str) -> Option<(&str, Option<u64>)> {
    let Some(d) = decl.strip_suffix(']') else {
        return Some((decl, None));
    };
    let (head, n) = d.rsplit_once('[')?;
    let (v, rest) = text::number_prefix(n)?;
    rest.is_empty().then_some((head, Some(v)))
}

// TRLC-LINKS: REQ-TC-055
/// A member's type: a letter or `_` first, then words and spaces, ending in a space.
fn is_member_type(ty: &str) -> bool {
    let starts = ty.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
    let words = ty.chars().all(|c| text::is_word(c) || c == ' ');
    starts && words && ty.ends_with(' ')
}

// TRLC-LINKS: REQ-TC-055
/// (name, array length or None) of a struct member line `\tTYPE NAME[N];` (type words and
/// spaces only), or None for any other line.
fn member(line: &str) -> Option<(&str, Option<u64>)> {
    let decl = line.trim_start();
    if decl.len() == line.len() {
        return None;
    }
    let (head, len) = array_suffix(decl.trim_end().strip_suffix(';')?)?;
    let start = head.rfind(|c| !text::is_word(c)).map_or(0, |k| k + 1);
    let (ty, name) = head.split_at(start);
    (is_member_type(ty) && !name.is_empty()).then_some((name, len))
}

// TRLC-LINKS: REQ-TC-055
/// The DSP struct's members reordered: scalars first, most used in compute first, then the
/// arrays, smallest first (Faust's C names members only through the struct, so their order is
/// free). Hot scalars then sit within the 6-bit offset of the struct pointer, where loads and
/// stores pack beside computations.
pub fn scalars_first(code: &str, name: &str) -> Result<String, Error> {
    let end = code.find(&format!("\n}} {name};\n"));
    let start = end.and_then(|e| code[..e].rfind("typedef struct {\n"));
    let (Some(end), Some(start)) = (end, start) else {
        return err(format!("unexpected Faust output (struct {name} not found)"));
    };
    let start = start + "typedef struct {\n".len();
    let lines: Vec<&str> = code[start..end].split('\n').collect();
    let Some(members) = lines.iter().map(|l| member(l)).collect::<Option<Vec<_>>>() else {
        return Ok(code.to_string());
    };
    let head = format!("\nvoid compute{name}(");
    let body = text::span(code, (&head, "\n}\n"), 0).map_or("", |(a, b)| &code[a..b]);
    let size = |k: usize| members[k].1.unwrap_or(1);
    let mut order: Vec<usize> = (0..lines.len()).collect();
    order.sort_by_key(|&k| {
        let uses = text::count_word(body, members[k].0);
        (size(k) > 1, size(k), std::cmp::Reverse(uses), k)
    });
    let new: Vec<&str> = order.iter().map(|&k| lines[k]).collect();
    Ok(format!(
        "{}{}{}",
        &code[..start],
        new.join("\n"),
        &code[end..]
    ))
}

// TRLC-LINKS: REQ-TC-055
/// The number of input or output channels (`what`: "Inputs" or "Outputs") of Faust's C output.
pub fn channels(code: &str, name: &str, what: &str) -> Result<u64, Error> {
    let head = format!("int getNum{what}{name}(");
    let mut from = 0;
    while let Some(k) = code[from..].find(&head) {
        let rest = &code[from + k + head.len()..];
        let found = rest
            .find(')')
            .and_then(|p| rest[p..].strip_prefix(") {"))
            .and_then(|r| r.trim_start().strip_prefix("return "))
            .and_then(text::number_prefix)
            .filter(|(_, r)| r.starts_with(';'));
        if let Some((n, _)) = found {
            return Ok(n);
        }
        from += k + 1;
    }
    err(format!("no getNum{what} in the Faust output"))
}

/// The class line of a SIR module: (struct words, inputs, outputs).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SirClass {
    pub words: u64,
    pub inputs: u64,
    pub outputs: u64,
}

// TRLC-LINKS: REQ-TC-055
/// The module's `; faust-sir class NAME words W inputs I outputs O` line.
pub fn sir_class(sir: &str, name: &str) -> Option<SirClass> {
    let head = format!("; faust-sir class {name} words ");
    sir.lines().find_map(|l| {
        let (words, r) = text::number_prefix(l.strip_prefix(&head)?)?;
        let (inputs, r) = text::number_prefix(r.strip_prefix(" inputs ")?)?;
        let (outputs, r) = text::number_prefix(r.strip_prefix(" outputs ")?)?;
        r.is_empty().then_some(SirClass {
            words,
            inputs,
            outputs,
        })
    })
}

// TRLC-LINKS: REQ-TC-055
/// The comment block at the top of every generated file: the command and the licences.
pub fn header(req: &Request, notes: &[Pair]) -> String {
    let mut head = vec![
        format!("/* Generated by sharc-faust (docs/faust.md), Faust {FAUST_VERSION}:"),
        format!(
            " *   sharc-faust {} {} -o {}{}",
            req.name,
            req.dsp,
            req.out,
            if req.bench { " --bench" } else { "" }
        ) + &match req.reserve {
            0 => String::new(),
            n => format!(" --reserve {n}"),
        } + &match req.reserve_pm {
            0 => String::new(),
            n => format!(" --reserve-pm {n}"),
        },
        " * Faust's C output of that source; licences of the Faust library code in it (docs/third-party.md):"
            .to_string(),
    ];
    head.extend(notes.iter().map(|(k, v)| format!(" *   {k}: {v}")));
    if notes.is_empty() {
        head.push(" *   none: the source uses no library code".to_string());
    }
    head.push(" * The prelude and harness are this repository's own code (MIT). */".to_string());
    head.join("\n") + "\n"
}

// TRLC-LINKS: REQ-TC-055
/// The sharc-bench harness for the DSP `name` with `nin` inputs and `nout` outputs.
pub fn bench_harness(name: &str, nin: u64, nout: u64) -> String {
    text::fill(
        text::bench_harness(),
        &[
            ("name", name),
            ("nin", &nin.to_string()),
            ("nout", &nout.to_string()),
        ],
    )
}

// TRLC-LINKS: REQ-TC-055
/// The SIR module's declarations: the DSP struct as a block of `words` words and its functions.
pub fn sir_decls(name: &str, words: u64) -> String {
    let words = words.max(1).to_string();
    text::fill(text::sir_decls(), &[("name", name), ("words", &words)])
}

/// Faust's C output made self-contained, checked by the licence gate.
#[derive(Debug)]
pub struct CProgram {
    /// The adapted C (no prelude, no header).
    pub code: String,
    /// The licences of the library code in it.
    pub notes: Vec<Pair>,
}

// TRLC-LINKS: REQ-TC-055
/// Faust's C output of the request: gated, adapted, reordered with `scalars_first`.
pub fn c_program(faust: &Path, req: &Request) -> Result<CProgram, Error> {
    let raw = faust_c(faust, req)?;
    let notes = licence::check(&raw)?;
    let mut code = adapt(&raw, &req.name)?;
    if req.scalars_first {
        code = scalars_first(&code, &req.name)?;
    }
    Ok(CProgram { code, notes })
}

// TRLC-LINKS: REQ-TC-055
/// The C file: header, prelude, Faust's output and with `bench` the harness.
pub fn c_file(req: &Request, p: &CProgram) -> Result<String, Error> {
    let mut text = header(req, &p.notes) + text::prelude() + &p.code;
    if req.bench {
        let nin = channels(&p.code, &req.name, "Inputs")?;
        let nout = channels(&p.code, &req.name, "Outputs")?;
        text += &bench_harness(&req.name, nin, nout);
    }
    Ok(text)
}

/// The SIR path's files.
#[derive(Debug)]
pub struct SirFiles {
    /// `OUT.sir`: the header as `;` comments, then the module.
    pub sir: String,
    /// `OUT_h.c`: header, prelude, declarations and with `bench` the harness.
    pub decls: String,
    /// The module's class line.
    pub class: SirClass,
}

// TRLC-LINKS: REQ-TC-055
/// The generator's header as `;` comment lines of a SIR module.
pub fn sir_comment(header: &str) -> String {
    header
        .lines()
        .map(|x| {
            let x = ["/*", " */", " *"]
                .iter()
                .find_map(|p| x.strip_prefix(p))
                .map_or(x, |r| r.strip_prefix(char::is_whitespace).unwrap_or(r));
            format!("; {}\n", x.replace(" */", ""))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-055
/// The SIR module of `sir` (Faust's SIR output) and its declarations, after the licence gate on
/// the module's metadata. `notes` are the licences the header lists.
pub fn sir_files(req: &Request, sir: &str, notes: &[Pair]) -> Result<SirFiles, Error> {
    licence::check(&licence::sir_metadata_as_c(sir))?;
    let Some(class) = sir_class(sir, &req.name) else {
        return err("no faust-sir class line in the SIR output");
    };
    let head = header(req, notes);
    if req.reserve_pm > 0 && req.reserve == 0 {
        return err("--reserve-pm needs --reserve");
    }
    let at = class.words + req.reserve;
    let words = at + u64::from(req.reserve_pm > 0);
    let mut decls = head.clone() + text::prelude() + &sir_decls(&req.name, words);
    if req.reserve_pm > 0 {
        decls += &pm_link(&req.name, (at, req.reserve_pm));
    }
    if req.bench {
        let harness = bench_harness(&req.name, class.inputs, class.outputs);
        decls += &match req.reserve_pm {
            0 => harness,
            _ => pm_harness(&harness, &req.name),
        };
    }
    let sir = match req.reserve {
        0 => sir.to_string(),
        k => {
            let r = Reserved {
                words: class.words,
                k,
                pm: req.reserve_pm,
            };
            reserve_sir(sir, &req.name, r)?
        }
    };
    Ok(SirFiles {
        sir: sir_comment(&head) + &sir,
        decls,
        class,
    })
}

// TRLC-LINKS: REQ-TC-930
/// The declarations of the part in program memory of DSP `name` (`--reserve-pm`): its size
/// `NAME_RESERVE_PM` and `reservePmNAME(dsp, part)`, which stores the address of the
/// instance's block `part` in word `at` of the struct. The environment calls it before any
/// other function of the instance; nothing else writes that word.
pub fn pm_link(name: &str, (at, words): (u64, u64)) -> String {
    format!(
        "/* The instance's part in program memory (sharc-faust --reserve-pm, docs/faust.md):\n\
         \x20  word {at} of the struct holds its address; link each instance to its own\n\
         \x20  block before any other call. */\n\
         #define {name}_RESERVE_PM {words}\n\
         static void reservePm{name}({name}* dsp, float __pm *part)\n\
         {{\n    *(float __pm **)&dsp->w[{at}] = part;\n}}\n"
    )
}

// TRLC-LINKS: REQ-TC-930
/// The bench harness `h` of DSP `name` with the instance's block in program memory,
/// linked before `init`.
pub fn pm_harness(h: &str, name: &str) -> String {
    let block = format!("static float __pm bench_dsp_pm[{name}_RESERVE_PM];\n");
    let init = format!("    init{name}(&bench_dsp, 48000);\n");
    let link = format!("    reservePm{name}(&bench_dsp, bench_dsp_pm);\n{init}");
    h.replacen(
        "void bench_init(void)",
        &format!("{block}void bench_init(void)"),
        1,
    )
    .replacen(&init, &link, 1)
}

/// The methods of a DSP whose first parameter is the DSP struct (Faust's C interface).
const DSP_METHODS: [&str; 10] = [
    "getSampleRate",
    "getNumInputs",
    "getNumOutputs",
    "instanceResetUserInterface",
    "instanceClear",
    "instanceConstants",
    "instanceInit",
    "init",
    "buildUserInterface",
    "compute",
];

// TRLC-LINKS: REQ-TC-869, REQ-TC-930
/// The words of the DSP struct for [`reserve_sir`]: Faust's, the reserve after them, and
/// those of the part in program memory (0: none).
#[derive(Clone, Copy, Debug)]
pub struct Reserved {
    /// The struct's words as Faust writes it.
    pub words: u64,
    /// The words of the reserve after them (`--reserve`).
    pub k: u64,
    /// The words of the part in program memory (`--reserve-pm`).
    pub pm: u64,
}

// TRLC-LINKS: REQ-TC-869
/// The SIR module `sir` of DSP `name` with `k` words after the `words` words of its struct
/// for the compiler (docs/design/clocking.md 4.16): every method that takes the struct
/// states `reserve %0 WORDS K` and its `noalias` covers them. Faust's methods are the only
/// code that writes the struct (the host writes the controls through the addresses
/// `buildUserInterface` passes out), which is what the fact says. With `pm` words of a part
/// in program memory (`--reserve-pm`) the fact is `reserve %0 WORDS K pm AT PM` with `AT`
/// the word after the reserve, which the environment sets ([`pm_link`]) and `noalias`
/// covers too. An error when a method line is not of the form the backend writes.
pub fn reserve_sir(sir: &str, name: &str, r: Reserved) -> Result<String, Error> {
    let Reserved { words, k, pm } = r;
    let heads: Vec<String> = DSP_METHODS
        .iter()
        .map(|m| format!("func @_{m}{name}(ptr.dm"))
        .collect();
    let all = words + k + u64::from(pm > 0);
    let (old, new) = (
        format!("ptr.dm noalias {words}"),
        format!("ptr.dm noalias {all}"),
    );
    let part = match pm {
        0 => String::new(),
        n => format!(" pm {} {n}", words + k),
    };
    let mut out = String::new();
    for line in sir.split_inclusive('\n') {
        let body = line.trim_end_matches('\n');
        if !heads.iter().any(|h| body.starts_with(h.as_str())) {
            out += line;
            continue;
        }
        let Some(head) = body.strip_suffix(" {") else {
            return err(format!("a method line without its body: {body}"));
        };
        let at = head.find('(').unwrap_or(0) + 1;
        let head = match head[at..].starts_with(&old) {
            true => format!("{}{new}{}", &head[..at], &head[at + old.len()..]),
            false => head.to_string(),
        };
        out += &format!("{head} reserve %0 {words} {k}{part} {{\n");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const FAUST_C: &str = "#include <math.h>\n#include <stdlib.h>\n\
typedef struct {\n\tfloat fRec0[2];\n\tint fSampleRate;\n\tfloat fConst0;\n} k;\n\
\nk* newk() { \n\tk* dsp = (k*)calloc(1, sizeof(k));\n\treturn dsp;\n}\n\
\nvoid deletek(k* dsp) { \n\tfree(dsp);\n}\n\
int getNumInputsk(k* RESTRICT dsp) {\n\treturn 1;\n}\n\
int getNumOutputsk(k* RESTRICT dsp) {\n\treturn 2;\n}\n\
\nvoid computek(k* dsp) {\n\tdsp->fRec0[0] = dsp->fConst0 * dsp->fConst0;\n}\n";

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn adapt_drops_the_heap() {
        let c = adapt(FAUST_C, "k").unwrap();
        assert!(!c.contains("stdlib") && !c.contains("calloc") && !c.contains("free("));
        assert!(
            adapt(&c, "k").is_err(),
            "a second pass finds no allocation function"
        );
        assert_eq!(channels(&c, "k", "Inputs").unwrap(), 1);
        assert_eq!(channels(&c, "k", "Outputs").unwrap(), 2);
    }

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn scalars_first_orders_by_size_and_use() {
        let c = scalars_first(FAUST_C, "k").unwrap();
        let s = c.find("fConst0;").unwrap();
        assert!(s < c.find("fSampleRate;").unwrap());
        assert!(c.find("fSampleRate;").unwrap() < c.find("fRec0[2];").unwrap());
    }

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn member_lines() {
        let lines = [
            "\tfloat fRec0[3];",
            "\tunsigned int x;  ",
            "\tfloat* p;",
            "float x;",
            "\tfoo;",
        ];
        let want = [
            Some(("fRec0", Some(3))),
            Some(("x", None)),
            None,
            None,
            None,
        ];
        assert_eq!(lines.map(member), want);
    }

    fn reserved(words: u64, k: u64, pm: u64) -> Reserved {
        Reserved { words, k, pm }
    }

    // TRLC-LINKS: REQ-TC-869
    #[test]
    fn a_reserve_is_stated_on_every_method() {
        let sir = "; faust-sir class k words 9 inputs 1 outputs 1\n\
func @_instanceClearer(ptr.dm noalias 9) export init {\n\
func @_instanceCleark(ptr.dm noalias 9) export init {\n\
func @_buildUserInterfacek(ptr.dm, ptr.dm) export {\n\
func @_computek(ptr.dm noalias 9, i32, ptr.dm noalias 1) export ronly %0 0 2 {\n\
func @_classInitk(i32) export init {\n";
        let r = reserve_sir(sir, "k", reserved(9, 16, 0)).unwrap();
        let lines: Vec<&str> = r.lines().collect();
        assert_eq!(
            lines[1],
            "func @_instanceClearer(ptr.dm noalias 9) export init {"
        );
        assert_eq!(
            lines[2],
            "func @_instanceCleark(ptr.dm noalias 25) export init reserve %0 9 16 {"
        );
        assert_eq!(
            lines[3],
            "func @_buildUserInterfacek(ptr.dm, ptr.dm) export reserve %0 9 16 {"
        );
        assert_eq!(
            lines[4],
            "func @_computek(ptr.dm noalias 25, i32, ptr.dm noalias 1) export ronly %0 0 2 reserve %0 9 16 {"
        );
        assert_eq!(lines[5], "func @_classInitk(i32) export init {");
        assert!(reserve_sir(
            "func @_computek(ptr.dm noalias 9)\n",
            "k",
            reserved(9, 1, 0)
        )
        .is_err());
        let p = reserve_sir(sir, "k", reserved(9, 16, 64)).unwrap();
        assert_eq!(
            p.lines().nth(4).unwrap(),
            "func @_computek(ptr.dm noalias 26, i32, ptr.dm noalias 1) export ronly %0 0 2 reserve %0 9 16 pm 25 64 {"
        );
    }

    // TRLC-LINKS: REQ-TC-930
    /// `--reserve-pm`: the link function stores the block's address in the word after the
    /// reserve, and the bench harness links its instance's block before `init`.
    #[test]
    fn a_part_in_program_memory_is_linked_before_init() {
        let link = pm_link("k", (25, 64));
        assert!(link.contains("#define k_RESERVE_PM 64\n"), "{link}");
        assert!(
            link.contains("*(float __pm **)&dsp->w[25] = part;"),
            "{link}"
        );
        let h = pm_harness(&bench_harness("k", 1, 1), "k");
        let (link, init) = (
            h.find("reservePmk(&bench_dsp").unwrap(),
            h.find("initk(&bench_dsp").unwrap(),
        );
        assert!(link < init && h.contains("static float __pm bench_dsp_pm[k_RESERVE_PM];"));
    }

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn sir_class_and_comment() {
        let sir = "; x\n; faust-sir class k words 9 inputs 1 outputs 2\n";
        let c = sir_class(sir, "k").unwrap();
        assert_eq!((c.words, c.inputs, c.outputs), (9, 1, 2));
        assert_eq!(
            sir_comment("/* a:\n *   b\n * c */\n"),
            "; a:\n;   b\n; c\n"
        );
    }
}
