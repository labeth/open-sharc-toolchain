// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Kernels that call the math library (`<math.h>`, `<sharc_math.h>`, docs/libm.md).
//!
//! The simulator build needs nothing here: the driver links the libm members a program calls
//! (ADR-TC-LIBM-LAZY). The two oracles need the libm C itself:
//!
//! - the `sir` interpreter runs one translation unit, so [`with_libm`] appends every libm
//!   source to the kernel. Each file's own `static` names are renamed for the length of the
//!   file (`#define name name__libm<k>` ... `#undef`), and so are its object-like macros, because
//!   several files define helpers and constants of the same names;
//! - the x86 build ([`crate::host`]) compiles each libm source as its own unit, as the
//!   target does, and the kernel against cfront's built-in `<math.h>` and `<sharc_math.h>`
//!   ([`HEADERS`]).
//!
//! On the SHARC, libm defines some functions (expf, logf, sinf) in assembly only, with their
//! C as `__sharc_libm_<name>_c` (the cold path and the specification the assembly reproduces
//! bit for bit, libm tests `assembly_equals_c`). The interpreter cannot run the assembly, so
//! [`with_libm`] also defines each such name as a call of its C ([`asm_wrappers`]).
//!
//! libm is compiled with fixed options in every build mode (`driver::libm_opts`), so a libm
//! result does not depend on the kernel's flag set; the interpreter lowers it with the
//! kernel's options, which give the same bits for this float-only C (`+ - * /` and integer
//! operations, docs/libm.md).

/// The built-in headers a kernel may include, written next to the kernel for the host build.
pub const HEADERS: &[&str] = &["math.h", "sharc_math.h"];

/// Whether a kernel source includes a math header.
// TRLC-LINKS: REQ-TC-071
pub fn uses_libm(src: &str) -> bool {
    HEADERS
        .iter()
        .any(|h| src.contains(&format!("#include <{}>", h)))
}

// TRLC-LINKS: REQ-TC-071
/// Names a libm file declares `static` (functions and tables), from its own text (the
/// spliced libm.h is guarded and appears once, so its names stay as they are).
fn static_names(src: &str) -> Vec<String> {
    let mut v: Vec<String> = Vec::new();
    for n in src.lines().filter_map(static_name) {
        if !v.contains(&n) {
            v.push(n);
        }
    }
    v
}

// TRLC-LINKS: REQ-TC-071
/// The name a `static` declaration line declares: the last identifier before its
/// parameters, array bounds or initialiser.
fn static_name(line: &str) -> Option<String> {
    let rest = line.strip_prefix("static ")?;
    let head = rest.split(['(', '[', '=', ';']).next()?;
    head.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .rfind(|t| !t.is_empty())
        .map(str::to_string)
}

// TRLC-LINKS: REQ-TC-071
/// Object-like and function-like macro names a libm file defines.
fn macro_names(src: &str) -> Vec<String> {
    src.lines()
        .filter_map(|l| l.trim_start().strip_prefix("#define "))
        .filter_map(|r| {
            r.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .next()
                .map(str::to_string)
        })
        .collect()
}

/// `src`, followed by every libm source when it includes a math header (one translation
/// unit for the interpreter).
// TRLC-LINKS: REQ-TC-071
pub fn with_libm(src: &str) -> std::borrow::Cow<'_, str> {
    if !uses_libm(src) {
        return src.into();
    }
    let mut s = String::from(src);
    for (k, (file, text)) in libsharc_rt::LIBM.iter().enumerate() {
        let names = static_names(text);
        s.push_str(&format!("\n/* libm: {} */\n", file));
        for n in &names {
            s.push_str(&format!("#define {} {}__libm{}\n", n, n, k));
        }
        s.push_str(&libsharc_rt::libm_source(text));
        s.push('\n');
        for n in names.iter().chain(&macro_names(text)) {
            s.push_str(&format!("#undef {}\n", n));
        }
        s.push_str(&asm_wrappers(text));
    }
    s.into()
}

// TRLC-LINKS: REQ-TC-071
/// For each function a libm file defines in assembly on the SHARC (`#define LIBM_X
/// __sharc_libm_<name>_c`), a C definition of `<name>` that calls its C version, with the
/// signature of the file's `LIBM_X` definition (`float (float)` without one).
fn asm_wrappers(src: &str) -> String {
    let mut out = String::new();
    for l in src.lines() {
        let Some((mac, c)) = l.strip_prefix("#define ").and_then(asm_define) else {
            continue;
        };
        let Some(name) = c
            .strip_prefix("__sharc_libm_")
            .and_then(|n| n.strip_suffix("_c"))
        else {
            continue;
        };
        let (ret, params) = signature(src, mac).unwrap_or(("float", "float x"));
        let args = arg_names(params);
        let ret_kw = if ret == "void" { "" } else { "return " };
        out.push_str(&format!(
            "{ret} {name}({params}) {{ {ret_kw}{c}({args}); }}\n"
        ));
    }
    out
}

// TRLC-LINKS: REQ-TC-071
/// `LIBM_X c` of a `#define` line: the macro and its replacement.
fn asm_define(r: &str) -> Option<(&str, &str)> {
    let mut w = r.split_whitespace();
    let mac = w.next().filter(|m| m.starts_with("LIBM_"))?;
    Some((mac, w.next()?))
}

// TRLC-LINKS: REQ-TC-071
/// Return type and parameter list of the line defining `mac` (`float LIBM_X(float x)`).
fn signature<'a>(src: &'a str, mac: &str) -> Option<(&'a str, &'a str)> {
    src.lines().find_map(|l| {
        let (ret, rest) = l.split_once(&format!(" {mac}("))?;
        let ret = ret.trim();
        (!ret.is_empty() && !ret.starts_with('#'))
            .then_some(())
            .and_then(|()| rest.strip_suffix(')'))
            .map(|p| (ret, p))
    })
}

// TRLC-LINKS: REQ-TC-071
/// The parameter names of a C parameter list (`float x, float *sp` -> `x, sp`).
fn arg_names(params: &str) -> String {
    params
        .split(',')
        .filter_map(|p| p.rsplit([' ', '*']).next())
        .collect::<Vec<_>>()
        .join(", ")
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-071
    #[test]
    fn names() {
        let src = "static const float tab[4] = {0};\nstatic inline float f(float x)\n\
                   static float g (int);\n#define K 1.0f\n#define M(x) x\nfloat h(void);";
        assert_eq!(static_names(src), ["tab", "f", "g"]);
        assert_eq!(macro_names(src), ["K", "M"]);
        assert!(uses_libm("#include <sharc_math.h>\n"));
        let asm = "#ifdef __SHARC__\n#define LIBM_SINF __sharc_libm_sinf_c\n#else\n#define LIBM_SINF sinf\n#endif\n";
        assert_eq!(
            asm_wrappers(asm),
            "float sinf(float x) { return __sharc_libm_sinf_c(x); }\n"
        );
        let two = "#define LIBM_SINCOSF __sharc_libm_sincosf_c\n\
                   void LIBM_SINCOSF(float x, float *sp, float *cp)\n";
        assert_eq!(
            asm_wrappers(two),
            "void sincosf(float x, float *sp, float *cp) \
             { __sharc_libm_sincosf_c(x, sp, cp); }\n"
        );
        assert!(!uses_libm("float x;"));
    }
}
