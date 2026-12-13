// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Translation phases 1-3: trigraphs (optional), line splicing, comments and
//! decomposition into preprocessing tokens (C11 5.1.1.2, 6.4).

use super::{HideSet, Token, TokenKind};
use crate::diag::{FileId, Loc};

/// Characters after phases 1-2, each with its original location.
struct Chars {
    c: Vec<char>,
    pos: Vec<(u32, u32)>,
}

// TRLC-LINKS: REQ-TC-051
fn phase12(src: &str, trigraphs: bool) -> Chars {
    let raw: Vec<char> = src.chars().collect();
    phase2(&phase1(&raw, trigraphs))
}

/// A character after phase 1 with its line and column.
type Located = (char, u32, u32);

// TRLC-LINKS: REQ-TC-051
/// The replacement of a trigraph starting at `raw[i]` (5.2.1.1).
fn trigraph(raw: &[char], i: usize) -> Option<char> {
    const MAP: [(char, char); 9] = [
        ('=', '#'),
        ('(', '['),
        ('/', '\\'),
        (')', ']'),
        ('\'', '^'),
        ('<', '{'),
        ('!', '|'),
        ('>', '}'),
        ('-', '~'),
    ];
    match raw.get(i..i + 3)? {
        ['?', '?', c] => MAP.iter().find(|(k, _)| k == c).map(|&(_, r)| r),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// The phase-1 character at `raw[i]`, the number of source characters it takes and
/// whether it ends a line (CR LF or a lone CR is one new-line).
fn phase1_char(raw: &[char], i: usize, trigraphs: bool) -> (char, usize, bool) {
    if let Some(r) = trigraph(raw, i).filter(|_| trigraphs) {
        return (r, 3, false);
    }
    match raw[i] {
        '\r' if raw.get(i + 1) == Some(&'\n') => ('\n', 2, true),
        '\r' | '\n' => ('\n', 1, true),
        ch => (ch, 1, false),
    }
}

// TRLC-LINKS: REQ-TC-051
/// Phase 1: trigraph replacement (optional) and new-line normalisation.
fn phase1(raw: &[char], trigraphs: bool) -> Vec<Located> {
    let mut p1 = Vec::with_capacity(raw.len());
    let (mut line, mut col) = (1u32, 1u32);
    let mut i = 0;
    while i < raw.len() {
        let (ch, n, newline) = phase1_char(raw, i, trigraphs);
        p1.push((ch, line, col));
        if newline {
            line += 1;
            col = 1;
        } else {
            col += n as u32;
        }
        i += n;
    }
    p1
}

// TRLC-LINKS: REQ-TC-051
/// Phase 2: delete backslash new-line.
fn phase2(p1: &[Located]) -> Chars {
    let mut c = Vec::with_capacity(p1.len());
    let mut pos = Vec::with_capacity(p1.len());
    let mut j = 0;
    while j < p1.len() {
        if let Some(next) = splice_end(p1, j) {
            j = next;
            continue;
        }
        c.push(p1[j].0);
        pos.push((p1[j].1, p1[j].2));
        j += 1;
    }
    Chars { c, pos }
}

// TRLC-LINKS: REQ-TC-051
/// When `p1[j]` is a backslash followed by a new-line, the index after the new-line. Spaces
/// and tabs may come between the two (a common extension).
fn splice_end(p1: &[Located], j: usize) -> Option<usize> {
    if p1[j].0 != '\\' {
        return None;
    }
    let blanks = p1[j + 1..]
        .iter()
        .take_while(|x| matches!(x.0, ' ' | '\t'))
        .count();
    let k = j + 1 + blanks;
    (p1.get(k)?.0 == '\n').then_some(k + 1)
}

/// Error produced while lexing (location + message).
pub type LexError = (Loc, String);

// TRLC-LINKS: REQ-TC-051
/// Lexes a whole source file into preprocessing tokens. New-lines are not
/// tokens: the first token of each line has [`Token::bol`] set.
///
/// A UTF-8 byte order mark at the start of the file is not part of the source (the mapping
/// of physical source characters is implementation-defined, C11 5.1.1.2p1, and editors write
/// one in front of otherwise plain files).
pub fn lex(src: &str, file: FileId, trigraphs: bool) -> (Vec<Token>, Vec<LexError>) {
    let src = src.strip_prefix('\u{feff}').unwrap_or(src);
    let ch = phase12(src, trigraphs);
    let mut lx = Lexer {
        ch,
        i: 0,
        file,
        toks: Vec::new(),
        errs: Vec::new(),
    };
    lx.run();
    (lx.toks, lx.errs)
}

// TRLC-LINKS: REQ-TC-051
/// Lexes a string produced inside the preprocessor (token pasting,
/// `_Pragma`) at a given location. Returns `None` on lexical error.
pub fn lex_fragment(src: &str, loc: Loc) -> Option<Vec<Token>> {
    let (mut toks, errs) = lex(src, loc.file, false);
    if !errs.is_empty() {
        return None;
    }
    for t in &mut toks {
        t.loc = loc;
        t.spelling = loc;
        t.bol = false;
    }
    Some(toks)
}

struct Lexer {
    ch: Chars,
    i: usize,
    file: FileId,
    toks: Vec<Token>,
    errs: Vec<LexError>,
}

const PUNCTS: &[&str] = &[
    "%:%:", "...", "<<=", ">>=", "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||",
    "*=", "/=", "%=", "+=", "-=", "&=", "^=", "|=", "##", "<:", ":>", "<%", "%>", "%:", "[", "]",
    "(", ")", "{", "}", ".", "&", "*", "+", "-", "~", "!", "/", "%", "<", ">", "^", "|", "?", ":",
    ";", "=", ",", "#",
];

// TRLC-LINKS: REQ-TC-051
fn canon_punct(p: &str) -> &str {
    match p {
        "<:" => "[",
        ":>" => "]",
        "<%" => "{",
        "%>" => "}",
        "%:" => "#",
        "%:%:" => "##",
        other => other,
    }
}

// TRLC-LINKS: REQ-TC-051
pub(crate) fn is_ident_start(c: char) -> bool {
    if c.is_ascii() {
        c.is_ascii_alphabetic() || matches!(c, '_' | '$')
    } else {
        c.is_alphabetic()
    }
}

// TRLC-LINKS: REQ-TC-051
pub(crate) fn is_ident_cont(c: char) -> bool {
    if c.is_ascii() {
        is_ident_start(c) || c.is_ascii_digit()
    } else {
        c.is_alphanumeric()
    }
}

/// What the lexer found at the cursor.
enum Skip {
    /// A new-line (consumed).
    Newline,
    /// White space or a comment (consumed).
    Space,
    /// The start of a token (not consumed).
    Token,
}

impl Lexer {
    // TRLC-LINKS: REQ-TC-051
    fn peek(&self, k: usize) -> char {
        *self.ch.c.get(self.i + k).unwrap_or(&'\0')
    }
    // TRLC-LINKS: REQ-TC-051
    fn at_end(&self) -> bool {
        self.i >= self.ch.c.len()
    }
    // TRLC-LINKS: REQ-TC-051
    fn loc(&self, i: usize) -> Loc {
        let (line, col) = self.ch.pos.get(i).copied().unwrap_or_else(|| {
            self.ch
                .pos
                .last()
                .map(|&(l, c)| (l, c + 1))
                .unwrap_or((1, 1))
        });
        Loc {
            file: self.file,
            line,
            col,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn run(&mut self) {
        let mut bol = true;
        let mut space = false;
        while !self.at_end() {
            match self.skip() {
                Skip::Newline => {
                    bol = true;
                    space = false;
                }
                Skip::Space => space = true,
                Skip::Token => {
                    self.push_token(bol, space);
                    bol = false;
                    space = false;
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Consumes a new-line, white space or a comment at the cursor.
    fn skip(&mut self) -> Skip {
        let c = self.peek(0);
        if c == '\n' {
            self.i += 1;
            return Skip::Newline;
        }
        if matches!(c, ' ' | '\t' | '\x0b' | '\x0c') {
            self.i += 1;
            return Skip::Space;
        }
        match (c, self.peek(1)) {
            ('/', '/') => self.line_comment(),
            ('/', '*') => self.block_comment(),
            _ => return Skip::Token,
        }
        Skip::Space
    }

    // TRLC-LINKS: REQ-TC-051
    fn line_comment(&mut self) {
        while !self.at_line_end() {
            self.i += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn block_comment(&mut self) {
        let start = self.i;
        self.i += 2;
        loop {
            if self.at_end() {
                self.errs
                    .push((self.loc(start), "unterminated comment".into()));
                return;
            }
            if self.peek(0) == '*' && self.peek(1) == '/' {
                self.i += 2;
                return;
            }
            self.i += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Lexes the token at the cursor and appends it.
    fn push_token(&mut self, bol: bool, space: bool) {
        let start = self.i;
        let kind = self.token();
        let text: String = self.ch.c[start..self.i].iter().collect();
        let text = if kind == TokenKind::Punct {
            canon_punct(&text).to_string()
        } else {
            text
        };
        let loc = self.loc(start);
        self.toks.push(Token {
            kind,
            text,
            loc,
            spelling: loc,
            space,
            bol,
            hide: HideSet::default(),
        });
    }

    // TRLC-LINKS: REQ-TC-051
    fn at_line_end(&self) -> bool {
        self.at_end() || self.peek(0) == '\n'
    }

    // TRLC-LINKS: REQ-TC-051
    fn quoted(&mut self, q: char) -> bool {
        // self.i is at the opening quote.
        self.i += 1;
        loop {
            // An unterminated literal is reported only if the token survives preprocessing
            // (an apostrophe in a skipped group is common in comments-as-text).
            if self.at_line_end() {
                return false;
            }
            let c = self.peek(0);
            self.i += 1;
            if c == q {
                return true;
            }
            if c == '\\' && !self.at_line_end() {
                self.i += 1;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn token(&mut self) -> TokenKind {
        let c = self.peek(0);
        // String / character prefixes.
        let prefix = self.prefix_len(c);
        if prefix > 0 || matches!(c, '"' | '\'') {
            self.i += prefix;
            return self.quoted_token();
        }
        if c.is_ascii_digit() || (c == '.' && self.peek(1).is_ascii_digit()) {
            return self.number();
        }
        if is_ident_start(c) {
            return self.ident();
        }
        self.punct()
    }

    // TRLC-LINKS: REQ-TC-051
    /// A pp-number at its first character.
    fn number(&mut self) -> TokenKind {
        self.i += 1;
        while self.number_continues() {
            self.i += 1;
        }
        TokenKind::Number
    }

    // TRLC-LINKS: REQ-TC-051
    /// An identifier at its first character.
    fn ident(&mut self) -> TokenKind {
        while is_ident_cont(self.peek(0)) {
            self.i += 1;
        }
        TokenKind::Ident
    }

    // TRLC-LINKS: REQ-TC-051
    /// The length of a string or character prefix (`u8`, `u`, `U`, `L`) at the cursor.
    fn prefix_len(&self, c: char) -> usize {
        let (n1, n2) = (self.peek(1), self.peek(2));
        if c == 'u' && n1 == '8' && n2 == '"' {
            return 2;
        }
        let quote = matches!(n1, '"' | '\'');
        usize::from(quote && matches!(c, 'u' | 'U' | 'L'))
    }

    // TRLC-LINKS: REQ-TC-051
    /// A string literal or character constant at its opening quote.
    fn quoted_token(&mut self) -> TokenKind {
        let q = self.peek(0);
        if !self.quoted(q) {
            TokenKind::Other
        } else if q == '"' {
            TokenKind::Str
        } else {
            TokenKind::Char
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Whether the pp-number continues at the cursor (a sign only after an exponent letter).
    fn number_continues(&self) -> bool {
        let d = self.peek(0);
        let sign = matches!(d, '+' | '-') && matches!(self.ch.c[self.i - 1], 'e' | 'E' | 'p' | 'P');
        sign || d == '.' || is_ident_cont(d)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The longest punctuator at the cursor ("<::" is not special in C, only C++), or one
    /// character of kind Other.
    fn punct(&mut self) -> TokenKind {
        let found = PUNCTS
            .iter()
            .find(|p| p.chars().enumerate().all(|(k, pc)| self.peek(k) == pc));
        self.i += found.map_or(1, |p| p.len());
        if found.is_some() {
            TokenKind::Punct
        } else {
            TokenKind::Other
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(s: &str) -> Vec<(TokenKind, String)> {
        lex(s, 0, false)
            .0
            .into_iter()
            .map(|t| (t.kind, t.text))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn basic_tokens() {
        let t = kinds("int x = 0x1fUL+1.5e-3f; // c\n a<<=b");
        let texts: Vec<&str> = t.iter().map(|x| x.1.as_str()).collect();
        assert_eq!(
            texts,
            ["int", "x", "=", "0x1fUL", "+", "1.5e-3f", ";", "a", "<<=", "b"]
        );
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn splice_and_comment() {
        let (t, e) = lex("a\\\nb /* x \n y */ c", 0, false);
        assert!(e.is_empty());
        assert_eq!(t[0].text, "ab");
        assert_eq!(t[1].text, "c");
        assert!(t[1].space && !t[1].bol);
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn strings_and_prefixes() {
        let t = kinds(r#"u8"a\"b" L'x' U"z" '\''"#);
        assert_eq!(t[0], (TokenKind::Str, r#"u8"a\"b""#.into()));
        assert_eq!(t[1].0, TokenKind::Char);
        assert_eq!(t[2].0, TokenKind::Str);
        assert_eq!(t[3].1, r"'\''");
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn digraphs_and_trigraphs() {
        let t = kinds("<: :> <% %> %: %:%:");
        let texts: Vec<&str> = t.iter().map(|x| x.1.as_str()).collect();
        assert_eq!(texts, ["[", "]", "{", "}", "#", "##"]);
        let (t, _) = lex("??=define", 0, true);
        assert_eq!(t[0].text, "#");
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn bol_flags_and_locations() {
        let (t, _) = lex("a\n  b c", 0, false);
        assert!(t[0].bol && t[1].bol && !t[2].bol);
        assert_eq!((t[1].loc.line, t[1].loc.col), (2, 3));
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn unterminated() {
        let (t, e) = lex("\"abc\n/* x", 0, false);
        assert_eq!(e.len(), 1);
        assert_eq!(t[0].kind, TokenKind::Other);
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn pp_number() {
        let t = kinds("1e+5 0x1p-3 1.2.3 .5r 0.25k");
        let texts: Vec<&str> = t.iter().map(|x| x.1.as_str()).collect();
        assert_eq!(texts, ["1e+5", "0x1p-3", "1.2.3", ".5r", "0.25k"]);
    }
}
