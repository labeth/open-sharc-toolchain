// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Translation phases 5-7 (token side): conversion of preprocessing tokens
//! to C tokens, decoding of constants and concatenation of adjacent string
//! literals (6.4.5p5).

use crate::diag::{Diags, FileTable, Level, Loc};
use crate::literal::{self, Encoding, FixedSuffix, FloatSuffix, IntLiteral, Number};
use crate::pp::{Token, TokenKind};

/// A C token kind.
#[derive(Clone, Debug, PartialEq)]
pub enum Tk {
    /// Identifier or keyword.
    Ident(String),
    /// Punctuator.
    Punct(String),
    /// Integer constant.
    Int(IntLiteral),
    /// Floating constant.
    Float(crate::fpconst::FloatValue, FloatSuffix),
    /// Fixed-point constant.
    Fixed(f64, FixedSuffix),
    /// Character constant (value, encoding).
    Char(i64, Encoding),
    /// String literal after concatenation (elements without the null).
    Str(Vec<u32>, Encoding),
    /// A pragma (its text).
    Pragma(String),
    /// End of input.
    Eof,
}

/// A C token with location.
#[derive(Clone, Debug, PartialEq)]
pub struct CTok {
    /// Kind and value.
    pub tk: Tk,
    /// Location.
    pub loc: Loc,
}

// TRLC-LINKS: REQ-TC-051
/// Converts preprocessing tokens to C tokens.
pub fn convert(toks: &[Token], files: &FileTable, diags: &mut Diags) -> Vec<CTok> {
    let mut out = Vec::with_capacity(toks.len() + 1);
    let mut i = 0;
    while i < toks.len() {
        let t = &toks[i];
        if t.kind == TokenKind::Str {
            let (tok, n) = string_run(&toks[i..], files, diags);
            out.push(tok);
            i += n;
            continue;
        }
        if let Some(tk) = convert_one(t, files, diags) {
            out.push(CTok { tk, loc: t.loc });
        }
        i += 1;
    }
    let end = out.last().map(|t| t.loc).unwrap_or_default();
    out.push(CTok {
        tk: Tk::Eof,
        loc: end,
    });
    out
}

// TRLC-LINKS: REQ-TC-051
/// Converts one non-string token (`None`: dropped, after a diagnostic for `Other`).
fn convert_one(t: &Token, files: &FileTable, diags: &mut Diags) -> Option<Tk> {
    match t.kind {
        TokenKind::Number => Some(number(t, files, diags)),
        TokenKind::Char => Some(char_const(t, files, diags)),
        TokenKind::Other => {
            stray(t, files, diags);
            None
        }
        _ => text_token(t),
    }
}

// TRLC-LINKS: REQ-TC-051
/// An identifier, punctuator or pragma token (`None` for a placemarker).
fn text_token(t: &Token) -> Option<Tk> {
    match t.kind {
        TokenKind::Ident => Some(Tk::Ident(t.text.clone())),
        TokenKind::Punct => Some(Tk::Punct(t.text.clone())),
        TokenKind::Pragma => Some(Tk::Pragma(t.text.clone())),
        TokenKind::Placemarker => None,
        _ => unreachable!("string runs are converted by string_run"),
    }
}

// TRLC-LINKS: REQ-TC-051
/// The diagnostic of a token no C token matches.
fn stray(t: &Token, files: &FileTable, diags: &mut Diags) {
    let q = t.text.trim_start_matches(['u', 'U', 'L', '8']);
    let msg = if q.starts_with('"') || q.starts_with('\'') {
        format!("missing terminating {} character", &q[..1])
    } else {
        format!("stray '{}' in program", t.text)
    };
    diags.emit(files, (Level::Error, t.loc), msg);
}

// TRLC-LINKS: REQ-TC-051
/// A numeric constant (an int 0 after a diagnostic when it does not parse).
fn number(t: &Token, files: &FileTable, diags: &mut Diags) -> Tk {
    match literal::parse_number(&t.text) {
        Ok(Number::Int(v)) => Tk::Int(v),
        Ok(Number::Float(v, s)) => Tk::Float(v, s),
        Ok(Number::Fixed(v, s)) => Tk::Fixed(v, s),
        Err(e) => {
            diags.emit(files, (Level::Error, t.loc), e);
            Tk::Int(IntLiteral {
                value: 0,
                unsigned: false,
                longs: 0,
                decimal: true,
            })
        }
    }
}

// TRLC-LINKS: REQ-TC-051
/// A character constant (a plain 0 after a diagnostic when it does not parse).
fn char_const(t: &Token, files: &FileTable, diags: &mut Diags) -> Tk {
    let loc = t.loc;
    match literal::parse_char(&t.text) {
        Ok((v, enc, multi)) => {
            if multi {
                diags.emit(
                    files,
                    (Level::Warning, loc),
                    "multi-character character constant",
                );
            }
            if enc == Encoding::Utf8 {
                diags.emit(
                    files,
                    (Level::Error, loc),
                    "u8 character constants are not C11",
                );
            }
            Tk::Char(v, enc)
        }
        Err(e) => {
            diags.emit(files, (Level::Error, loc), e);
            Tk::Char(0, Encoding::Plain)
        }
    }
}

// TRLC-LINKS: REQ-TC-051
/// The adjacent string literals at the start of `toks` concatenated into one token, and their
/// number.
fn string_run(toks: &[Token], files: &FileTable, diags: &mut Diags) -> (CTok, usize) {
    let (j, enc) = run_extent(toks, files, diags);
    let mut vals = Vec::new();
    for t in &toks[..j] {
        match literal::parse_string(&t.text, enc) {
            Ok(v) => vals.extend(v),
            Err(e) => diags.emit(files, (Level::Error, t.loc), e),
        }
    }
    let tok = CTok {
        tk: Tk::Str(vals, enc),
        loc: toks[0].loc,
    };
    (tok, j)
}

// TRLC-LINKS: REQ-TC-051
/// The length of the string run at the start of `toks` and its encoding.
fn run_extent(toks: &[Token], files: &FileTable, diags: &mut Diags) -> (usize, Encoding) {
    let mut j = 0;
    let mut enc = Encoding::Plain;
    while j < toks.len() && toks[j].kind == TokenKind::Str {
        let (e, mixed) = run_encoding(enc, &toks[j]);
        if mixed {
            diags.emit(
                files,
                (Level::Error, toks[j].loc),
                "concatenation of string literals with different encoding prefixes",
            );
        }
        enc = e;
        j += 1;
    }
    (j, enc)
}

// TRLC-LINKS: REQ-TC-051
/// The encoding of a string run after `t`, and whether `t` disagrees with the run (6.4.5p2).
fn run_encoding(enc: Encoding, t: &Token) -> (Encoding, bool) {
    let (e, _) = literal::split_prefix(&t.text);
    if e == Encoding::Plain {
        return (enc, false);
    }
    (e, enc != Encoding::Plain && enc != e)
}

// TRLC-LINKS: REQ-TC-051
/// C11 keywords plus the extension keywords recognised by this frontend.
pub fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

/// The words of [`is_keyword`].
const KEYWORDS: &[&str] = &[
    "auto",
    "break",
    "case",
    "char",
    "const",
    "continue",
    "default",
    "do",
    "double",
    "else",
    "enum",
    "extern",
    "float",
    "for",
    "goto",
    "if",
    "inline",
    "int",
    "long",
    "register",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "struct",
    "switch",
    "typedef",
    "union",
    "unsigned",
    "void",
    "volatile",
    "while",
    "_Alignas",
    "_Alignof",
    "_Atomic",
    "_Bool",
    "_Complex",
    "_Generic",
    "_Imaginary",
    "_Noreturn",
    "_Static_assert",
    "_Thread_local",
    "_Fract",
    "__f40",
    "_Accum",
    "_Sat",
    "__pm",
    "__dm",
    "__pm40",
    "__dm40",
    "__attribute__",
    "__attribute",
    "asm",
    "__asm__",
    "__asm",
    "__inline",
    "__inline__",
    "__restrict",
    "__restrict__",
    "__const",
    "__const__",
    "__volatile",
    "__volatile__",
    "__signed",
    "__signed__",
    "__extension__",
    "__typeof__",
    "__typeof",
    "typeof",
    "__alignof__",
    "__alignof",
    "__builtin_va_list",
    "__builtin_va_arg",
    "__builtin_offsetof",
];
