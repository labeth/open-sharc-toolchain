// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! cfront: the C11 frontend of the SHARC toolchain (preprocessor, lexer,
//! parser and semantic analysis producing a typed AST).
//!
//! Entry points: [`preprocess`], [`preprocess_to_string`], [`parse`] (typed
//! [`ast::TranslationUnit`]) and [`check`]. Lowering to `sir` lives in the
//! `lower` module (owned by the compiler).
//!
//! # Target model (ADSP-2146x, word addressed, `CHAR_BIT` = 32)
//!
//! | type | bits | `sizeof` (words) |
//! |---|---|---|
//! | `char`, `signed char`, `unsigned char`, `short`, `int`, `long` (and unsigned) | 32 | 1 |
//! | `_Bool` | 32 (values 0/1) | 1 |
//! | `long long`, `unsigned long long` | 64 | 2 |
//! | `float` | IEEE single | 1 |
//! | `double`, `long double` | IEEE single (default) or IEEE double with [`Options::double64`] | 1 or 2 |
//! | `__f40` (and `long double` with [`Options::long_double40`]) | SHARC 40-bit extended float: sign, 8-bit exponent, 31-bit fraction (PGR 3-37); literals with suffix `w`/`W` | 2 |
//! | pointers (word addresses) | 32 | 1 |
//! | `_Fract` (all sizes): signed 1.31, unsigned 0.32 | 32 | 1 |
//! | `_Accum` (all sizes): signed s16.63, unsigned 16.64 | 80 | 3 |
//!
//! Plain `char` is signed. `size_t` is `unsigned int`, `ptrdiff_t` and
//! `wchar_t` are `int`, `char16_t`/`char32_t` are `unsigned int`. Every
//! type has alignment 1: structure members are laid out in consecutive
//! words without padding; bit-fields pack into 32-bit units LSB first and
//! never straddle a unit. Because `unsigned char`/`unsigned short` have the
//! width of `int`, they promote to `unsigned int`.
//!
//! Each string-literal element is one 32-bit word (`"ab"` is 3 words).
//! Plain, `L` and `U` literals store one code point per element, `u8`
//! literals UTF-8 code units, `u` literals UTF-16 code units.
//!
//! Multi-word values in static initializers are split least significant
//! word first (see [`ast::StaticInit`]).
//!
//! Predefined macros include `__STDC__` 1, `__STDC_VERSION__` 201112L,
//! `__STDC_HOSTED__` 0, `__CHAR_BIT__` 32, `__SHARC__` 1, `__ADSP21469__` 1,
//! `__DOUBLES_ARE_FLOATS__` 1 (unless `double64`), `__SHARC_F40__` 1, `__SIZEOF_*__`
//! (`__SIZEOF_F40__` 2), and
//! `__STDC_NO_ATOMICS__`/`_COMPLEX__`/`_THREADS__`/`_VLA__`. `__DATE__` and
//! `__TIME__` are fixed (`"Jan  1 1970"`, `"00:00:00"`) for deterministic
//! builds. Built-in headers: see [`headers::BUILTIN_HEADERS`].
//!
//! # Bounds
//!
//! Far above the translation limits of C17 5.2.4.1 (63 nested parenthesised expressions,
//! blocks, structure definitions and `#if` levels; 12 declarators on a type): 256 levels of
//! expression, declarator, statement, initializer and struct or union nesting (one parenthesis
//! takes two), 4096 binary, comma and postfix operators in the chains being parsed at once,
//! 1024 derivations of one type plus the member nesting of the struct or union it derives from
//! (REQ-TC-921), 256 levels of nesting in an `#if` expression (REQ-TC-922), and macro expansion
//! of 128 Ki tokens plus 16 per source token, counting every level, with 256 levels of macro calls
//! nested in arguments (REQ-TC-923). Beyond a bound the unit is rejected with one error at the
//! place.

pub mod ast;
pub mod builtins;
pub mod diag;
pub mod headers;
pub mod literal;
pub mod lower;
mod parse;
pub mod pp;
pub mod types;

use std::path::PathBuf;

pub use diag::{Diag, Level, Loc};
pub use pp::{Token, TokenKind};

/// Translation options.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Directories searched by `#include` (in order), before the built-in headers.
    pub include_dirs: Vec<PathBuf>,
    /// `-D` definitions: name and optional replacement (`None` means `1`).
    pub defines: Vec<(String, Option<String>)>,
    /// `-U` names, applied after `defines`.
    pub undefines: Vec<String>,
    /// Make `double` and `long double` 64-bit (default: same as `float`).
    pub double64: bool,
    /// `-flong-double=40`: `long double` is the 40-bit `__f40` (overrides `double64` for
    /// `long double` only).
    pub long_double40: bool,
    /// `-Os`: optimise functions for size by default (per function:
    /// `__attribute__((optimize("O2")))` / `hot` for speed, `optimize("Os")` / `cold` for
    /// size).
    pub opt_size: bool,
    /// Size controls for speed-optimised functions (see [`ast::Target`]).
    pub no_unroll: bool,
    pub no_version: bool,
    pub no_inline: bool,
    pub no_simd: bool,
    pub no_pipeline: bool,
    /// `-fcircbuf`: ring idioms to circular buffers (sir `ring_idioms`).
    pub circbuf: bool,
    /// `-fsplit-streams`: independent recurrences of a loop nest in nests of their own (sir
    /// `split_streams`).
    pub split_streams: bool,
    /// `-fpair-streams`: two independent recurrences of a loop nest side by side in the two
    /// processing elements (sir `pair_streams`).
    pub pair_streams: bool,
    /// `-fno-index-spans`: no index value ranges in the loop memory passes (sir `span`).
    pub no_index_spans: bool,
    /// `-fno-wrapped-rings`: wrapped ring positions stay as written (sir `wrapped_rings`).
    pub no_wrapped_rings: bool,
    /// `-fwcet-safe`: every function keeps its worst case (sir `FuncAttrs::wcet_safe`).
    pub wcet_safe: bool,
    /// Replace trigraphs in phase 1 (off by default).
    pub trigraphs: bool,
}

// TRLC-LINKS: REQ-TC-051
/// Runs translation phases 1-4 and returns the preprocessing tokens.
pub fn preprocess(src: &str, file: &str, opts: &Options) -> Result<Vec<Token>, Vec<Diag>> {
    let mut p = pp::Preprocessor::new(opts);
    let toks = p.run(src, file);
    if p.diags.has_errors() {
        Err(p.diags.list)
    } else {
        Ok(toks)
    }
}

// TRLC-LINKS: REQ-TC-051
/// Preprocesses and renders the result as text (like `cc -E`).
pub fn preprocess_to_string(src: &str, file: &str, opts: &Options) -> Result<String, Vec<Diag>> {
    preprocess(src, file, opts).map(|t| pp::tokens_to_string(&t))
}

// TRLC-LINKS: REQ-TC-051
// ENGMODEL-LINKS: DO-TC-C-SOURCE, DO-TC-C-AST
/// Preprocesses, parses and analyses a translation unit, producing the
/// typed AST. Warnings are returned in [`ast::TranslationUnit::warnings`];
/// on any error all diagnostics (errors and warnings) are returned.
pub fn parse(src: &str, file: &str, opts: &Options) -> Result<ast::TranslationUnit, Vec<Diag>> {
    // The parser is recursive; run it on a thread with a generous stack so
    // deeply nested (but depth-limited) input cannot overflow.
    let (s, f, o) = (src.to_string(), file.to_string(), opts.clone());
    match std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || parse_impl(&s, &f, &o))
    {
        Ok(h) => h.join().unwrap_or_else(|_| {
            Err(vec![Diag {
                level: Level::Error,
                file: file.to_string(),
                line: 0,
                col: 0,
                msg: "internal error in parser".into(),
            }])
        }),
        Err(_) => parse_impl(src, file, opts),
    }
}

// TRLC-LINKS: REQ-TC-051
fn parse_impl(src: &str, file: &str, opts: &Options) -> Result<ast::TranslationUnit, Vec<Diag>> {
    let mut p = pp::Preprocessor::new(opts);
    let toks = p.run(src, file);
    if p.fatal {
        // An expansion bound was exceeded (REQ-TC-923): its one error is the result.
        return Err(p.diags.list);
    }
    let files = std::mem::take(&mut p.files);
    let mut diags = std::mem::take(&mut p.diags);
    let ctoks = parse::token::convert(&toks, &files, &mut diags);
    let target = ast::Target {
        double64: opts.double64,
        long_double40: opts.long_double40,
        opt_size: opts.opt_size,
        no_unroll: opts.no_unroll,
        no_version: opts.no_version,
        no_inline: opts.no_inline,
        no_simd: opts.no_simd,
        no_pipeline: opts.no_pipeline,
        circbuf: opts.circbuf,
        split_streams: opts.split_streams,
        pair_streams: opts.pair_streams,
        no_index_spans: opts.no_index_spans,
        no_wrapped_rings: opts.no_wrapped_rings,
        wcet_safe: opts.wcet_safe,
    };
    let mut parser = parse::Parser::new(ctoks, &files, (target, diags));
    parser.translation_unit();
    let diags = std::mem::take(&mut parser.diags);
    if diags.has_errors() {
        return Err(diags.list);
    }
    let mut tu = parser.tu;
    tu.warnings = diags.list;
    Ok(tu)
}

// ENGMODEL-LINKS: IF-TC-CFRONT-API, FLOW-TC-BUILD, DO-TC-C-SOURCE, DO-TC-C-AST
// TRLC-LINKS: REQ-TC-051
/// Like [`parse`] but always returns all diagnostics, and the unit when
/// there were no errors.
pub fn check(src: &str, file: &str, opts: &Options) -> (Option<ast::TranslationUnit>, Vec<Diag>) {
    match parse(src, file, opts) {
        Ok(mut tu) => {
            let d = std::mem::take(&mut tu.warnings);
            tu.warnings = d.clone();
            (Some(tu), d)
        }
        Err(d) => (None, d),
    }
}
