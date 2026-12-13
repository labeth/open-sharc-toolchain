// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! Tokenizer shared by instruction and expression parsing.

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    /// Identifier or keyword (letters, digits, `_`, `.`, `$`; not starting with a digit).
    Id(String),
    Num(i64),
    /// Decimal floating-point literal (`0.5`, `1e-3`, `2.5e+2`).
    Float(f64),
    Str(String),
    /// Punctuation / operator.
    P(&'static str),
}

impl Tok {
    // TRLC-LINKS: REQ-TC-010
    pub fn is_p(&self, p: &str) -> bool {
        matches!(self, Tok::P(q) if *q == p)
    }
    // TRLC-LINKS: REQ-TC-010
    /// Case-insensitive keyword test.
    pub fn is_kw(&self, k: &str) -> bool {
        matches!(self, Tok::Id(s) if s.eq_ignore_ascii_case(k))
    }
    // TRLC-LINKS: REQ-TC-010
    pub fn id(&self) -> Option<&str> {
        match self {
            Tok::Id(s) => Some(s),
            _ => None,
        }
    }
}

impl std::fmt::Display for Tok {
    // TRLC-LINKS: REQ-TC-010
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Tok::Id(s) => f.write_str(s),
            Tok::Num(n) => write!(f, "{n}"),
            Tok::Float(x) => write!(f, "{x:?}"),
            Tok::Str(s) => write!(f, "{s:?}"),
            Tok::P(p) => f.write_str(p),
        }
    }
}

const PUNCT: &[&str] = &[
    "<->", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "(", ")", ",", "=", "+", "-", "*", "/",
    "%", "&", "|", "^", "~", "!", "<", ">", ":", "#", "@", "?",
];

// TRLC-LINKS: REQ-TC-010
pub fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || matches!(c, '_' | '.' | '$')
}
// TRLC-LINKS: REQ-TC-010
pub fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$')
}

// TRLC-LINKS: REQ-TC-010
/// Parse an integer literal: `0x1F`, `0b101`, `123`, `'c'` handled by the caller.
pub fn parse_int(s: &str) -> Option<i64> {
    let t = s.replace('_', "");
    let (digits, radix) = if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        (h.to_string(), 16)
    } else if let Some(b) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        (b.to_string(), 2)
    } else {
        (t, 10)
    };
    if digits.is_empty() {
        return None;
    }
    u64::from_str_radix(&digits, radix).ok().map(|v| v as i64)
}

// TRLC-LINKS: REQ-TC-010
/// A `\x` escape of a string literal.
fn str_escape(e: char) -> char {
    match e {
        'n' => '\n',
        't' => '\t',
        'r' => '\r',
        '0' => '\0',
        o => o,
    }
}

// TRLC-LINKS: REQ-TC-010
/// A `\x` escape of a character constant.
fn char_escape(e: char) -> char {
    match e {
        'n' => '\n',
        't' => '\t',
        '0' => '\0',
        o => o,
    }
}

struct Lexer {
    c: Vec<char>,
    i: usize,
}

impl Lexer {
    // TRLC-LINKS: REQ-TC-010
    fn at(&self, k: usize) -> Option<char> {
        self.c.get(k).copied()
    }
    // TRLC-LINKS: REQ-TC-010
    fn digit_at(&self, k: usize) -> bool {
        self.c.get(k).is_some_and(|d| d.is_ascii_digit())
    }
    // TRLC-LINKS: REQ-TC-010
    fn skip_digits(&self, mut j: usize) -> usize {
        while self.digit_at(j) {
            j += 1;
        }
        j
    }
    // TRLC-LINKS: REQ-TC-010
    /// An exponent `e[+-]digits` at `k`.
    fn exp_at(&self, k: usize) -> bool {
        if !matches!(self.at(k), Some('e' | 'E')) {
            return false;
        }
        let signed = matches!(self.at(k + 1), Some('+' | '-')) && self.digit_at(k + 2);
        self.digit_at(k + 1) || signed
    }
    // TRLC-LINKS: REQ-TC-010
    fn text(&self, st: usize, end: usize) -> String {
        self.c[st..end].iter().collect()
    }

    // TRLC-LINKS: REQ-TC-010
    fn token(&mut self, ch: char) -> Result<Tok, String> {
        if ch.is_ascii_digit() {
            return self.number(ch);
        }
        if is_ident_start(ch) {
            return Ok(self.ident());
        }
        if ch == '"' {
            return self.string();
        }
        if ch == '\'' {
            return self.char_const();
        }
        self.punct(ch)
    }

    // TRLC-LINKS: REQ-TC-010
    /// decimal float: digits '.' digits [e[+-]digits] | digits e[+-]digits; else an integer
    fn number(&mut self, ch: char) -> Result<Tok, String> {
        let j = self.skip_digits(self.i);
        let frac = self.at(j) == Some('.') && self.digit_at(j + 1);
        let hex = ch == '0' && matches!(self.at(self.i + 1), Some('x' | 'X' | 'b' | 'B'));
        if !hex && (frac || self.exp_at(j)) {
            return self.float(j, frac);
        }
        self.int()
    }

    // TRLC-LINKS: REQ-TC-010
    fn int(&mut self) -> Result<Tok, String> {
        let st = self.i;
        while self
            .at(self.i)
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            self.i += 1;
        }
        let t = self.text(st, self.i);
        Ok(Tok::Num(
            parse_int(&t).ok_or_else(|| format!("bad number '{t}'"))?,
        ))
    }

    // TRLC-LINKS: REQ-TC-010
    fn float(&mut self, mut j: usize, frac: bool) -> Result<Tok, String> {
        if frac {
            j = self.skip_digits(j + 1);
        }
        if self.exp_at(j) {
            j = self.skip_digits(j + 2);
        }
        let t = self.text(self.i, j);
        self.i = j;
        Ok(Tok::Float(
            t.parse().map_err(|_| format!("bad number '{t}'"))?,
        ))
    }

    // TRLC-LINKS: REQ-TC-010
    fn ident(&mut self) -> Tok {
        let st = self.i;
        while self.at(self.i).is_some_and(is_ident_char) {
            self.i += 1;
        }
        Tok::Id(self.text(st, self.i))
    }

    // TRLC-LINKS: REQ-TC-010
    fn string(&mut self) -> Result<Tok, String> {
        let mut v = String::new();
        self.i += 1;
        loop {
            match self.at(self.i) {
                None => return Err("unterminated string".into()),
                Some('"') => break,
                Some('\\') => {
                    self.i += 1;
                    v.push(str_escape(self.at(self.i).ok_or("bad escape")?));
                }
                Some(o) => v.push(o),
            }
            self.i += 1;
        }
        self.i += 1;
        Ok(Tok::Str(v))
    }

    // TRLC-LINKS: REQ-TC-010
    fn char_const(&mut self) -> Result<Tok, String> {
        let i = self.i;
        let (v, n) = match (self.at(i + 1), self.at(i + 2), self.at(i + 3)) {
            (Some('\\'), Some(e), Some('\'')) => (char_escape(e), 4),
            (Some(x), Some('\''), _) => (x, 3),
            _ => return Err("bad character constant".into()),
        };
        self.i += n;
        Ok(Tok::Num(v as i64))
    }

    // TRLC-LINKS: REQ-TC-010
    fn punct(&mut self, ch: char) -> Result<Tok, String> {
        let rest = self.text(self.i, self.c.len().min(self.i + 3));
        match PUNCT.iter().find(|p| rest.starts_with(**p)) {
            Some(p) => {
                self.i += p.len();
                Ok(Tok::P(p))
            }
            None => Err(format!("unexpected character '{ch}'")),
        }
    }
}

// TRLC-LINKS: REQ-TC-010
pub fn tokenize(s: &str) -> Result<Vec<Tok>, String> {
    let mut lx = Lexer {
        c: s.chars().collect(),
        i: 0,
    };
    let mut out = Vec::new();
    while let Some(ch) = lx.at(lx.i) {
        if ch.is_whitespace() {
            lx.i += 1;
            continue;
        }
        out.push(lx.token(ch)?);
    }
    Ok(out)
}

// TRLC-LINKS: REQ-TC-010
/// The change of the parenthesis depth at `t`.
pub fn paren_delta(t: &Tok) -> i32 {
    match t {
        Tok::P("(") => 1,
        Tok::P(")") => -1,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-010
/// Split at top-level commas (outside parentheses).
pub fn split_commas(t: &[Tok]) -> Vec<Vec<Tok>> {
    let mut parts = vec![Vec::new()];
    let mut depth = 0i32;
    for x in t {
        match x {
            Tok::P("(") => depth += 1,
            Tok::P(")") => depth -= 1,
            Tok::P(",") if depth == 0 => {
                parts.push(Vec::new());
                continue;
            }
            _ => {}
        }
        parts.last_mut().unwrap().push(x.clone());
    }
    parts
}

#[cfg(test)]
mod tests {
    use super::*;
    // TRLC-LINKS: REQ-TC-010
    #[test]
    fn tokens() {
        let t = tokenize("R0 = DM(I1, -0x10), R1<->S2, 'a' \"x\\n\" .L1 0b101").unwrap();
        assert_eq!(t[0], Tok::Id("R0".into()));
        assert!(t.contains(&Tok::P("<->")));
        assert!(t.contains(&Tok::Num(16)));
        assert!(t.contains(&Tok::Num(97)));
    }

    // TRLC-LINKS: REQ-TC-010
    #[test]
    fn strings_labels_binary() {
        let t = tokenize("R0 = DM(I1, -0x10), R1<->S2, 'a' \"x\\n\" .L1 0b101").unwrap();
        assert!(t.contains(&Tok::Str("x\n".into())));
        assert!(t.contains(&Tok::Id(".L1".into())));
        assert!(t.contains(&Tok::Num(5)));
        assert!(tokenize("12z").is_err());
    }

    // TRLC-LINKS: REQ-TC-010
    #[test]
    fn floats_and_ranges() {
        assert_eq!(
            tokenize("0.5 1e-3 2.5E+2 3:8").unwrap()[..3],
            [Tok::Float(0.5), Tok::Float(1e-3), Tok::Float(250.0)]
        );
        assert_eq!(
            tokenize("3:8").unwrap(),
            vec![Tok::Num(3), Tok::P(":"), Tok::Num(8)]
        );
    }
}
