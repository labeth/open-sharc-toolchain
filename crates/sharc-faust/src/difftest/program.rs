// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! The test programs of the differential test: Faust's C output with the prelude, the
//! allocator, the DDR2 placement and the harness; the SIR module and its harness.

use super::proc::{run_for, Ran};
use super::NAME;
use crate::gen;
use crate::text;
use std::path::Path;
use std::time::Duration;

/// Sample rate of the harness.
pub const RATE: u32 = 48000;

/// Why a program is not run (the report's `skipped:` text).
#[derive(Debug)]
pub struct Skip(pub String);

/// The C library headers Faust's C output includes; any other header is a foreign function's.
const C_HEADERS: &[&str] = &["math.h", "stdint.h", "stdlib.h", "string.h"];

/// Faust may take this long on one program.
const FAUST_TIMEOUT: Duration = Duration::from_secs(300);

// TRLC-LINKS: REQ-TC-070
/// The last line of `stderr`, at most 120 characters, or "failed".
fn last_line(stderr: &str) -> String {
    let l = stderr.trim().lines().last().unwrap_or("failed");
    l.chars().take(120).collect()
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-151
/// Faust's output of `dsp` (class NAME) in `lang` (`c` or `sir`) and `precision`, run from
/// the program's directory.
pub fn faust(dsp: &Path, faust: &Path, (lang, precision): (&str, &str)) -> Result<String, Skip> {
    let abs = std::path::absolute(dsp).unwrap_or_else(|_| dsp.to_path_buf());
    let dir = abs.parent().unwrap_or(Path::new("."));
    let file = abs.file_name().unwrap_or_default();
    let mut c = std::process::Command::new(faust);
    c.args(["-lang", lang, precision, "-cn", NAME])
        .arg(file)
        .current_dir(dir);
    let what = if lang == "c" {
        "faust"
    } else {
        "faust -lang sir"
    };
    match run_for(c, FAUST_TIMEOUT) {
        Ran::Done(o) if o.ok => Ok(o.stdout),
        Ran::Done(o) => Err(Skip(format!("{what}: {}", last_line(&o.stderr)))),
        Ran::Timeout => Err(Skip(format!("{what}: timed out"))),
        Ran::Error(e) => Err(Skip(format!("{what}: {e}"))),
    }
}

// TRLC-LINKS: REQ-TC-070
/// The quoted names of every `#include` with delimiters `open`, `close` in `code`.
fn includes(code: &str, open: char, close: char) -> Vec<&str> {
    let head = format!("#include {open}");
    let mut out = Vec::new();
    let mut rest = code;
    while let Some(k) = rest.find(&head) {
        rest = &rest[k + head.len()..];
        if let Some(e) = rest.find(close).filter(|&e| e > 0) {
            out.push(&rest[..e]);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-070
/// The reason the target cannot run this Faust output, or None.
pub fn unsupported(code: &str) -> Option<String> {
    if code.contains("Soundfile") {
        return Some("soundfile (needs files and a loader)".into());
    }
    let mut own = includes(code, '"', '"');
    own.extend(
        includes(code, '<', '>')
            .into_iter()
            .filter(|h| !C_HEADERS.contains(h)),
    );
    (!own.is_empty()).then(|| format!("foreign C function ({})", own.join(", ")))
}

const EXT_DATA: &str = "__attribute__((section(\".ext2\"))) ";
const EXT_CODE: &str = "__attribute__((section(\".exttext\"))) ";

// TRLC-LINKS: REQ-TC-070
/// `static float x[N];` or `static int x[N];` at the start of `line`.
fn is_table(line: &str) -> bool {
    let Some(r) = line
        .strip_prefix("static float ")
        .or_else(|| line.strip_prefix("static int "))
    else {
        return false;
    };
    let n = r.chars().take_while(|c| text::is_word(*c)).count();
    let Some(r) = r[n..].strip_prefix('[').filter(|_| n > 0) else {
        return false;
    };
    text::number_prefix(r).is_some_and(|(_, r)| r.starts_with("];"))
}

// TRLC-LINKS: REQ-TC-070
/// A function definition or declaration other than `computeNAME` at the start of `line`
/// (`[static ](void|int|NAME|NAME*) ident(`).
fn is_cold_function(line: &str) -> bool {
    let r = line.strip_prefix("static ").unwrap_or(line);
    let star = format!("{NAME}* ");
    let plain = format!("{NAME} ");
    let Some(r) = ["void ", "int ", &star, &plain]
        .iter()
        .find_map(|t| r.strip_prefix(t))
    else {
        return false;
    };
    let n = r.chars().take_while(|c| text::is_word(*c)).count();
    n > 0 && r[n..].starts_with('(') && r[..n] != format!("compute{NAME}")
}

// TRLC-LINKS: REQ-TC-070
/// Placement for the 21469 (docs/abi.md): Faust's file-scope tables in DDR2 data (`.ext2`),
/// every function but compute in DDR2 code (`.exttext`), so that large programs fit.
pub fn place(code: &str) -> String {
    let lines: Vec<String> = code
        .split('\n')
        .map(|l| match l {
            _ if is_table(l) => format!("{EXT_DATA}{l}"),
            _ if is_cold_function(l) => format!("{EXT_CODE}{l}"),
            _ => l.to_string(),
        })
        .collect();
    lines.join("\n")
}

/// A generated test program.
#[derive(Debug)]
pub struct CProgram {
    pub text: String,
    pub nin: u64,
    pub nout: u64,
}

// TRLC-LINKS: REQ-TC-070
/// The per-block sweep factor: (1000^(1/frames))^32 in binary32, as the shortest decimal.
fn sweep_ratio(frames: u32) -> String {
    let r = 1000f64.powf(1.0 / f64::from(frames)).powf(32.0);
    format!("{:?}", f64::from(r as f32))
}

// TRLC-LINKS: REQ-TC-070
/// The generated C with the prelude and the harness (`frames` per signal, `nset` settings).
pub fn program_c(code: &str, frames: u32, nset: u32) -> Result<CProgram, Skip> {
    if let Some(why) = unsupported(code) {
        return Err(Skip(why));
    }
    let code = gen::adapt(code, NAME).map_err(|e| Skip(format!("sharc-faust: {e}")))?;
    let ch = |w| gen::channels(&code, NAME, w).map_err(|e| Skip(format!("sharc-faust: {e}")));
    let (nin, nout) = (ch("Inputs")?, ch("Outputs")?);
    if nout == 0 {
        return Err(Skip("no outputs".into()));
    }
    let alloc = if code.contains("calloc(") {
        text::difftest_alloc()
    } else {
        ""
    };
    let vars = [
        ("name", NAME.to_string()),
        ("frames", frames.to_string()),
        ("nset", nset.to_string()),
        ("nin", nin.to_string()),
        ("nout", nout.to_string()),
        ("rate", RATE.to_string()),
        ("ratio", sweep_ratio(frames)),
    ];
    let vars: Vec<(&str, &str)> = vars.iter().map(|(k, v)| (*k, v.as_str())).collect();
    let harness = text::fill(text::difftest_harness(), &vars);
    let text = format!("{}{alloc}{}{harness}", text::prelude(), place(&code));
    Ok(CProgram { text, nin, nout })
}

// TRLC-LINKS: REQ-TC-151
/// The SIR placement of [`place`]: every function but compute in DDR2 code, the tables
/// (zero-initialised globals) in DDR2 data.
pub fn place_sir(sir: &str) -> String {
    let compute = format!("func @_compute{NAME}(");
    let mut out = String::new();
    for line in sir.lines() {
        if line.starts_with("func @") && !line.starts_with(&compute) {
            let keep = line.char_indices().nth_back(1).map_or(0, |(k, _)| k);
            out += &format!("{} section @.exttext {{", &line[..keep]);
        } else if line.starts_with("global @_") && !line.contains(" = [") {
            out += &format!("{line} section @.ext2");
        } else {
            out += line;
        }
        out.push('\n');
    }
    out
}

/// The marker the SIR path's harness file starts its copy of the C harness at.
pub const HARNESS_MARK: &str = "/* ---- faust difftest harness";

// TRLC-LINKS: REQ-TC-151
/// The SIR path's harness file: the prelude, the struct as a block of `words` words, the
/// functions the harness calls, then the C program's harness (`c_text`).
pub fn sir_harness(c_text: &str, words: u64) -> Option<String> {
    let (_, harness) = c_text.split_once(HARNESS_MARK)?;
    let words = words.max(1).to_string();
    let decls = text::fill(
        text::difftest_sir_decls(),
        &[("name", NAME), ("words", &words)],
    );
    Some(format!("{}{decls}{HARNESS_MARK}{harness}", text::prelude()))
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-070
    #[test]
    fn placement_moves_tables_and_cold_code() {
        let c = "static float ftbl0fdSIG0[65536];\nvoid initfd(fd* dsp, int sample_rate) {\n\
                 void computefd(fd* dsp) {\nfd* newfd() {\nstatic int x;\n";
        let p = place(c);
        let lines: Vec<&str> = p.lines().collect();
        let placed = lines.iter().map(|l| l.starts_with("__attribute__"));
        assert_eq!(placed.collect::<Vec<_>>(), [true, true, false, true, false]);
        assert!(lines[0].starts_with(EXT_DATA) && lines[1].starts_with(EXT_CODE));
    }

    // TRLC-LINKS: REQ-TC-070
    #[test]
    fn foreign_headers_are_unsupported() {
        assert_eq!(unsupported("#include <math.h>\n"), None);
        assert_eq!(
            unsupported("#include <bass.h>\n#include \"x.h\"\n").unwrap(),
            "foreign C function (x.h, bass.h)"
        );
    }

    // TRLC-LINKS: REQ-TC-070
    #[test]
    fn sweep_ratio_is_binary32() {
        // Python's repr(float(struct.unpack("f", struct.pack("f", (1000.0 ** (1.0 / L)) ** 32))[0]))
        assert_eq!(sweep_ratio(1024), "1.2409377098083496");
        assert_eq!(sweep_ratio(256), "2.3713736534118652");
    }

    // TRLC-LINKS: REQ-TC-151
    #[test]
    fn sir_placement() {
        let s = "func @_initfd(ptr.dm) export {\nfunc @_computefd(ptr.dm) {\nglobal @_t: dm 4\n";
        assert_eq!(
            place_sir(s),
            "func @_initfd(ptr.dm) export section @.exttext {\nfunc @_computefd(ptr.dm) {\n\
             global @_t: dm 4 section @.ext2\n"
        );
    }
}
