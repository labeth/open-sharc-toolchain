// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Decoding of numeric, character and string literal spellings (C11 6.4.4,
//! 6.4.5; fixed-point suffixes of ISO/IEC TR 18037).

/// Decoded integer constant (type selection is done by the parser).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntLiteral {
    /// The value (must fit in 64 bits).
    pub value: u64,
    /// `u`/`U` suffix present.
    pub unsigned: bool,
    /// 0 = no `l`, 1 = `l`, 2 = `ll`.
    pub longs: u8,
    /// Written in decimal (affects the candidate type list, 6.4.4.1p5).
    pub decimal: bool,
}

/// Floating suffix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatSuffix {
    /// No suffix: `double`.
    None,
    /// `f`/`F`: `float`.
    F,
    /// `l`/`L`: `long double`.
    L,
    /// `w`/`W`: `__f40` (the suffix GCC uses for its extended `__float80`).
    W,
}

/// TR 18037 fixed-point suffix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FixedSuffix {
    /// `k` (accum) rather than `r` (fract).
    pub accum: bool,
    /// `u` present.
    pub unsigned: bool,
    /// -1 = `h`, 0 = none, 1 = `l`.
    pub size: i8,
}

/// A decoded pp-number usable as a C constant.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Number {
    /// Integer constant.
    Int(IntLiteral),
    /// Floating constant.
    Float(f64, FloatSuffix),
    /// Fixed-point constant (value as a real number).
    Fixed(f64, FixedSuffix),
}

// TRLC-LINKS: REQ-TC-051
fn int_suffix(s: &str) -> Option<(bool, u8)> {
    const SUFFIXES: [(&str, (bool, u8)); 8] = [
        ("", (false, 0)),
        ("u", (true, 0)),
        ("l", (false, 1)),
        ("ul", (true, 1)),
        ("lu", (true, 1)),
        ("ll", (false, 2)),
        ("ull", (true, 2)),
        ("llu", (true, 2)),
    ];
    // "lL" and "Ll" are not valid spellings of ll.
    if s.contains("lL") || s.contains("Ll") {
        return None;
    }
    let l = s.to_ascii_lowercase();
    SUFFIXES.iter().find(|(t, _)| *t == l).map(|&(_, v)| v)
}

// TRLC-LINKS: REQ-TC-051
/// Parses an integer constant spelling.
pub fn parse_int(text: &str) -> Result<IntLiteral, String> {
    let t = text.as_bytes();
    let (base, start) = int_base(t);
    let end = digits_end(t, start, base);
    if base == 16 && end == start {
        return Err(format!("invalid integer constant '{text}'"));
    }
    let (unsigned, longs) = int_suffix(&text[end..])
        .ok_or_else(|| format!("invalid suffix on integer constant '{text}'"))?;
    let value = int_value(text, &t[start..end], base)?;
    Ok(IntLiteral {
        value,
        unsigned,
        longs,
        decimal: base == 10,
    })
}

// TRLC-LINKS: REQ-TC-051
/// The base of an integer spelling and the index of its first digit (`0x`, `0b`, `0`).
fn int_base(t: &[u8]) -> (u64, usize) {
    let radix = match t.get(..2) {
        Some([b'0', x]) => x.to_ascii_lowercase(),
        _ => 0,
    };
    match radix {
        b'x' => (16, 2),
        b'b' => (2, 2),
        _ if t[0] == b'0' => (8, 0),
        _ => (10, 0),
    }
}

// TRLC-LINKS: REQ-TC-051
/// The end of the digits from `start` (hex digits in base 16, decimal digits otherwise).
fn digits_end(t: &[u8], start: usize, base: u64) -> usize {
    let digit = |c: &&u8| c.is_ascii_hexdigit() && (base == 16 || c.is_ascii_digit());
    start + t[start..].iter().take_while(digit).count()
}

// TRLC-LINKS: REQ-TC-051
/// The value of `digits` in `base`; an error for a digit not of the base or an overflow.
fn int_value(text: &str, digits: &[u8], base: u64) -> Result<u64, String> {
    digits.iter().try_fold(0u64, |v, &c| {
        let d = (c as char).to_digit(16).unwrap() as u64;
        if d >= base {
            return Err(format!("invalid digit in integer constant '{text}'"));
        }
        v.checked_mul(base)
            .and_then(|x| x.checked_add(d))
            .ok_or_else(|| format!("integer constant '{text}' is too large"))
    })
}

// TRLC-LINKS: REQ-TC-051
fn parse_hex_float(body: &str) -> Option<f64> {
    // body: after 0x, e.g. "1.8p3"
    let (mant, exp) = body.split_once(['p', 'P'])?;
    let exp: i32 = exp.parse().ok()?;
    let (ip, fp) = mant.split_once('.').unwrap_or((mant, ""));
    if ip.is_empty() && fp.is_empty() {
        return None;
    }
    let mut v = 0f64;
    for c in ip.chars() {
        v = v * 16.0 + c.to_digit(16)? as f64;
    }
    let mut scale = 1.0 / 16.0;
    for c in fp.chars() {
        v += c.to_digit(16)? as f64 * scale;
        scale /= 16.0;
    }
    Some(v * 2f64.powi(exp))
}

// TRLC-LINKS: REQ-TC-051
fn parse_real(t: &str) -> Option<f64> {
    if let Some(rest) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        return parse_hex_float(rest);
    }
    if t.is_empty()
        || !t
            .chars()
            .all(|c| c.is_ascii_digit() || matches!(c, '.' | 'e' | 'E' | '+' | '-'))
    {
        return None;
    }
    t.parse::<f64>().ok()
}

// TRLC-LINKS: REQ-TC-051
fn is_floating(text: &str) -> bool {
    let hex = text.starts_with("0x") || text.starts_with("0X");
    if hex {
        text.contains(['p', 'P'])
    } else {
        text.contains(['.', 'e', 'E'])
    }
}

// TRLC-LINKS: REQ-TC-051
/// Parses any arithmetic constant spelling (pp-number).
pub fn parse_number(text: &str) -> Result<Number, String> {
    let lower = text.to_ascii_lowercase();
    let hex = lower.starts_with("0x");
    // Fixed-point suffixes (TR 18037 6.4.4.2a).
    if !hex && lower.ends_with(['r', 'k']) {
        return parse_fixed(text, &lower);
    }
    if is_floating(text) {
        return parse_float(text, &lower, hex);
    }
    parse_int(text).map(Number::Int)
}

// TRLC-LINKS: REQ-TC-051
fn bad_number(text: &str) -> String {
    format!("invalid numeric constant '{text}'")
}

// TRLC-LINKS: REQ-TC-051
/// A fixed-point constant: `lower` (the spelling in lower case) ends in `r` or `k`.
fn parse_fixed(text: &str, lower: &str) -> Result<Number, String> {
    let accum = lower.ends_with('k');
    let rest = &lower[..lower.len() - 1];
    let (rest, size) = if let Some(r) = rest.strip_suffix('h') {
        (r, -1)
    } else if let Some(r) = rest.strip_suffix('l') {
        (r, 1)
    } else {
        (rest, 0)
    };
    let (rest, unsigned) = match rest.strip_suffix('u') {
        Some(r) => (r, true),
        None => (rest, false),
    };
    let v = parse_real(rest).ok_or_else(|| bad_number(text))?;
    Ok(Number::Fixed(
        v,
        FixedSuffix {
            accum,
            unsigned,
            size,
        },
    ))
}

// TRLC-LINKS: REQ-TC-051
/// A floating constant with its optional suffix.
fn parse_float(text: &str, lower: &str, hex: bool) -> Result<Number, String> {
    let cut = || &text[..text.len() - 1];
    let (body, suf) = if lower.ends_with('f') && (!hex || lower.contains('p')) {
        (cut(), FloatSuffix::F)
    } else if lower.ends_with('l') {
        (cut(), FloatSuffix::L)
    } else if lower.ends_with('w') && !hex {
        (cut(), FloatSuffix::W)
    } else {
        (text, FloatSuffix::None)
    };
    let v = parse_real(body).ok_or_else(|| bad_number(text))?;
    Ok(Number::Float(v, suf))
}

/// Encoding prefix of a character constant or string literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Encoding {
    /// No prefix.
    Plain,
    /// `u8` (strings only): UTF-8 code units, one per element.
    Utf8,
    /// `u`: UTF-16 code units (`char16_t`).
    Utf16,
    /// `U`: code points (`char32_t`).
    Utf32,
    /// `L`: code points (`wchar_t`).
    Wide,
}

// TRLC-LINKS: REQ-TC-051
/// Splits the encoding prefix off a char/string spelling.
pub fn split_prefix(text: &str) -> (Encoding, &str) {
    if let Some(r) = text.strip_prefix("u8") {
        (Encoding::Utf8, r)
    } else if let Some(r) = text.strip_prefix('u') {
        (Encoding::Utf16, r)
    } else if let Some(r) = text.strip_prefix('U') {
        (Encoding::Utf32, r)
    } else if let Some(r) = text.strip_prefix('L') {
        (Encoding::Wide, r)
    } else {
        (Encoding::Plain, text)
    }
}

// TRLC-LINKS: REQ-TC-051
/// Decodes the characters between the quotes into code points / escape
/// values. Escape values are kept as-is (they denote one element each);
/// literal characters are marked so they can be encoded.
fn decode_body(body: &str) -> Result<Vec<(u32, bool)>, String> {
    let c: Vec<char> = body.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < c.len() {
        if c[i] != '\\' {
            out.push((c[i] as u32, true));
            i += 1;
            continue;
        }
        let (unit, next) = decode_escape(&c, i + 1)?;
        out.push(unit);
        i = next;
    }
    Ok(out)
}

/// One decoded element and the index after it.
type Decoded = ((u32, bool), usize);

// TRLC-LINKS: REQ-TC-051
/// Decodes the escape sequence whose letter is at `c[i]` (after the backslash).
fn decode_escape(c: &[char], i: usize) -> Result<Decoded, String> {
    let e = *c.get(i).ok_or("incomplete escape sequence")?;
    let i = i + 1;
    match e {
        '0'..='7' => Ok(octal_escape(c, i, e)),
        'x' => hex_escape(c, i),
        'u' | 'U' => ucn_escape(c, i, e),
        // Unknown escapes keep the character (6.4.4.4 note: UB; we warn elsewhere).
        _ => Ok(((simple_escape(e), false), i)),
    }
}

// TRLC-LINKS: REQ-TC-051
/// The value of a simple escape `\e`, or `e` itself when it is not one.
fn simple_escape(e: char) -> u32 {
    const SIMPLE: [(char, u32); 13] = [
        ('\'', 0x27),
        ('"', 0x22),
        ('?', 0x3f),
        ('\\', 0x5c),
        ('a', 7),
        ('b', 8),
        ('f', 12),
        ('n', 10),
        ('r', 13),
        ('t', 9),
        ('v', 11),
        ('e', 27),
        ('E', 27),
    ];
    SIMPLE
        .iter()
        .find(|(k, _)| *k == e)
        .map_or(e as u32, |&(_, v)| v)
}

// TRLC-LINKS: REQ-TC-051
/// An octal escape: up to three digits, the first `e`, the rest from `c[i..]`.
fn octal_escape(c: &[char], mut i: usize, e: char) -> Decoded {
    let mut v = e.to_digit(8).unwrap();
    let mut n = 1;
    while n < 3 && i < c.len() && c[i].is_digit(8) {
        v = v * 8 + c[i].to_digit(8).unwrap();
        i += 1;
        n += 1;
    }
    ((v, false), i)
}

// TRLC-LINKS: REQ-TC-051
/// A hex escape `\x...` whose digits start at `c[i]`.
fn hex_escape(c: &[char], mut i: usize) -> Result<Decoded, String> {
    let mut v: u64 = 0;
    let st = i;
    while i < c.len() && c[i].is_ascii_hexdigit() {
        v = v * 16 + c[i].to_digit(16).unwrap() as u64;
        if v > u32::MAX as u64 {
            return Err("hex escape sequence out of range".into());
        }
        i += 1;
    }
    if i == st {
        return Err("\\x used with no following hex digits".into());
    }
    Ok(((v as u32, false), i))
}

// TRLC-LINKS: REQ-TC-051
/// A universal character name `\u` (4 digits) or `\U` (8 digits) starting at `c[i]`.
fn ucn_escape(c: &[char], i: usize, e: char) -> Result<Decoded, String> {
    let n = if e == 'u' { 4 } else { 8 };
    if i + n > c.len() {
        return Err("incomplete universal character name".into());
    }
    let s: String = c[i..i + n].iter().collect();
    let v = u32::from_str_radix(&s, 16).map_err(|_| "invalid universal character name")?;
    Ok(((v, true), i + n))
}

// TRLC-LINKS: REQ-TC-051
fn encode(units: &[(u32, bool)], enc: Encoding) -> Vec<u32> {
    let mut out = Vec::new();
    for &(v, literal) in units {
        if literal {
            encode_char(v, enc, &mut out);
        } else {
            out.push(v);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-051
/// Appends the code units of literal character `v` in encoding `enc`.
fn encode_char(v: u32, enc: Encoding, out: &mut Vec<u32>) {
    match (enc, char::from_u32(v)) {
        (Encoding::Utf8, Some(ch)) => {
            let mut b = [0u8; 4];
            out.extend(ch.encode_utf8(&mut b).bytes().map(u32::from));
        }
        (Encoding::Utf16, Some(ch)) => {
            let mut b = [0u16; 2];
            out.extend(ch.encode_utf16(&mut b).iter().map(|&u| u as u32));
        }
        _ => out.push(v),
    }
}

// TRLC-LINKS: REQ-TC-051
/// Decodes a string literal spelling (with prefix and quotes) into its
/// elements (without the terminating null), using `enc` as the encoding
/// (which may differ from the literal's own prefix after concatenation).
pub fn parse_string(text: &str, enc: Encoding) -> Result<Vec<u32>, String> {
    let (_, rest) = split_prefix(text);
    let body = rest
        .strip_prefix('"')
        .and_then(|r| r.strip_suffix('"'))
        .ok_or("malformed string literal")?;
    Ok(encode(&decode_body(body)?, enc))
}

// TRLC-LINKS: REQ-TC-051
/// Decodes a character constant. Returns the value (already converted as
/// described in the crate documentation), the encoding, and whether it was
/// a multi-character constant.
pub fn parse_char(text: &str) -> Result<(i64, Encoding, bool), String> {
    let (enc, rest) = split_prefix(text);
    let body = rest
        .strip_prefix('\'')
        .and_then(|r| r.strip_suffix('\''))
        .ok_or("malformed character constant")?;
    let units = encode(&decode_body(body)?, enc);
    if units.is_empty() {
        return Err("empty character constant".into());
    }
    if units.len() == 1 {
        let v = units[0];
        // Plain char and wchar_t are signed 32-bit; char16_t/char32_t unsigned.
        let val = match enc {
            Encoding::Plain | Encoding::Wide | Encoding::Utf8 => v as i32 as i64,
            _ => v as i64,
        };
        return Ok((val, enc, false));
    }
    // Multi-character constant: implementation-defined. Like common
    // compilers, pack each element's low 8 bits, first character most
    // significant, wrapping to 32 bits.
    let mut acc: u32 = 0;
    for u in &units {
        acc = (acc << 8) | (u & 0xff);
    }
    Ok((acc as i32 as i64, enc, true))
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn ints() {
        assert_eq!(
            parse_int("0x1fUL").unwrap(),
            IntLiteral {
                value: 31,
                unsigned: true,
                longs: 1,
                decimal: false
            }
        );
        for (text, value) in [("017", 15), ("18446744073709551615u", u64::MAX)] {
            assert_eq!(parse_int(text).unwrap().value, value, "{text}");
        }
        assert_eq!(parse_int("42ll").unwrap().longs, 2);
        for text in ["09", "1lL", "18446744073709551616"] {
            assert!(parse_int(text).is_err(), "{text}");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn floats() {
        let cases = [
            ("1.5e-3f", 1.5e-3, FloatSuffix::F),
            ("0x1.8p1", 3.0, FloatSuffix::None),
            ("2.L", 2.0, FloatSuffix::L),
        ];
        for (text, v, suf) in cases {
            assert_eq!(parse_number(text).unwrap(), Number::Float(v, suf), "{text}");
        }
        assert!(parse_number("1.2.3").is_err());
        assert!(parse_number("0x1f").is_ok());
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn fixed() {
        let suffix = |accum, unsigned, size| FixedSuffix {
            accum,
            unsigned,
            size,
        };
        let cases = [
            ("0.5r", 0.5, suffix(false, false, 0)),
            ("0.25ulk", 0.25, suffix(true, true, 1)),
            (".5hr", 0.5, suffix(false, false, -1)),
        ];
        for (text, v, suf) in cases {
            assert_eq!(parse_number(text).unwrap(), Number::Fixed(v, suf), "{text}");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn chars() {
        assert_eq!(parse_char("'a'").unwrap(), (97, Encoding::Plain, false));
        assert_eq!(parse_char("'ab'").unwrap(), (0x6162, Encoding::Plain, true));
        for (text, value) in [(r"'\n'", 10), (r"'\377'", 255), (r"'\xffffffff'", -1)] {
            assert_eq!(parse_char(text).unwrap().0, value, "{text}");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn strings() {
        let cases: [(&str, Encoding, &[u32]); 3] = [
            (r#""a\tb""#, Encoding::Plain, &[97, 9, 98]),
            ("u8\"\u{e9}\"", Encoding::Utf8, &[0xc3, 0xa9]),
            ("\"\u{e9}\"", Encoding::Plain, &[0xe9]),
        ];
        for (text, enc, want) in cases {
            assert_eq!(parse_string(text, enc).unwrap(), want, "{text}");
        }
        assert_eq!(
            parse_string("u\"\u{1F600}\"", Encoding::Utf16)
                .unwrap()
                .len(),
            2
        );
    }
}
