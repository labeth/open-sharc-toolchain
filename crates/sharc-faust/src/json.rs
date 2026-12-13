// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Just enough JSON for the differential test: sharc-bench's `--json` report in, the results
//! (`--json`, `--resume` lines) out. Objects keep their key order.

use std::fmt::Write as _;

/// A JSON value.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Value>),
    Obj(Vec<(String, Value)>),
}

impl Value {
    // TRLC-LINKS: REQ-TC-070
    /// The member `k` of an object.
    pub fn get(&self, k: &str) -> Option<&Value> {
        match self {
            Value::Obj(m) => m.iter().find(|(x, _)| x == k).map(|(_, v)| v),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-070
    /// Sets the member `k` of an object (appended when new).
    pub fn set(&mut self, k: &str, v: Value) {
        if let Value::Obj(m) = self {
            match m.iter_mut().find(|(x, _)| x == k) {
                Some(slot) => slot.1 = v,
                None => m.push((k.to_string(), v)),
            }
        }
    }

    // TRLC-LINKS: REQ-TC-070
    /// Removes the member `k` of an object.
    pub fn remove(&mut self, k: &str) -> Option<Value> {
        let Value::Obj(m) = self else { return None };
        let at = m.iter().position(|(x, _)| x == k)?;
        Some(m.remove(at).1)
    }

    // TRLC-LINKS: REQ-TC-070
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::Str(s) => Some(s),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-070
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Value::Num(x) => Some(*x),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-070
    pub fn as_arr(&self) -> Option<&[Value]> {
        match self {
            Value::Arr(a) => Some(a),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-070
    /// The text of the value on one line.
    pub fn to_json(&self) -> String {
        let mut s = String::new();
        self.write(&mut s);
        s
    }

    // TRLC-LINKS: REQ-TC-070
    fn write(&self, s: &mut String) {
        match self {
            Value::Null => s.push_str("null"),
            Value::Bool(b) => s.push_str(if *b { "true" } else { "false" }),
            Value::Num(x) => write_num(s, *x),
            Value::Str(t) => write_str(s, t),
            Value::Arr(a) => s.push_str(&items_text("[]", a, Value::to_json)),
            Value::Obj(m) => s.push_str(&items_text("{}", m, |(k, v)| {
                let mut t = String::new();
                write_str(&mut t, k);
                t + ": " + &v.to_json()
            })),
        }
    }
}

// TRLC-LINKS: REQ-TC-070
/// `items` between the two characters of `brackets`, separated by `, `.
fn items_text<T>(brackets: &str, items: &[T], one: impl Fn(&T) -> String) -> String {
    let (open, close) = brackets.split_at(1);
    let parts: Vec<String> = items.iter().map(one).collect();
    format!("{open}{}{close}", parts.join(", "))
}

// TRLC-LINKS: REQ-TC-070
/// A number: integers without a fraction, infinities and NaN as JavaScript names them (as
/// Python's json module writes them).
fn write_num(s: &mut String, x: f64) {
    if x.is_nan() {
        s.push_str("NaN");
    } else if x.is_infinite() {
        s.push_str(if x > 0.0 { "Infinity" } else { "-Infinity" });
    } else if x.fract() == 0.0 && x.abs() < 1e15 {
        let _ = write!(s, "{}", x as i64);
    } else {
        let _ = write!(s, "{x:?}");
    }
}

// TRLC-LINKS: REQ-TC-070
/// The escape of a character a JSON string cannot hold as it is.
fn escape(c: char) -> Option<String> {
    let named = [
        ('"', "\\\""),
        ('\\', "\\\\"),
        ('\n', "\\n"),
        ('\r', "\\r"),
        ('\t', "\\t"),
    ];
    match named.iter().find(|(x, _)| *x == c) {
        Some((_, e)) => Some((*e).to_string()),
        None => ((c as u32) < 0x20).then(|| format!("\\u{:04x}", c as u32)),
    }
}

// TRLC-LINKS: REQ-TC-070
fn write_str(s: &mut String, t: &str) {
    s.push('"');
    for c in t.chars() {
        match escape(c) {
            Some(e) => s.push_str(&e),
            None => s.push(c),
        }
    }
    s.push('"');
}

/// The parser's position in the text.
struct Parser<'a> {
    b: &'a [u8],
    at: usize,
}

// TRLC-LINKS: REQ-TC-070
/// The value of a JSON text.
pub fn parse(text: &str) -> Result<Value, String> {
    let mut p = Parser {
        b: text.as_bytes(),
        at: 0,
    };
    let v = p.value()?;
    p.ws();
    if p.at != p.b.len() {
        return Err(format!("json: trailing text at {}", p.at));
    }
    Ok(v)
}

impl Parser<'_> {
    // TRLC-LINKS: REQ-TC-070
    fn ws(&mut self) {
        while self.b.get(self.at).is_some_and(u8::is_ascii_whitespace) {
            self.at += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-070
    fn eat(&mut self, lit: &str) -> bool {
        let ok = self.b[self.at..].starts_with(lit.as_bytes());
        if ok {
            self.at += lit.len();
        }
        ok
    }

    // TRLC-LINKS: REQ-TC-070
    fn value(&mut self) -> Result<Value, String> {
        self.ws();
        let literals = [
            ("null", Value::Null),
            ("true", Value::Bool(true)),
            ("false", Value::Bool(false)),
            ("NaN", Value::Num(f64::NAN)),
            ("Infinity", Value::Num(f64::INFINITY)),
            ("-Infinity", Value::Num(f64::NEG_INFINITY)),
        ];
        for (l, v) in literals {
            if self.eat(l) {
                return Ok(v);
            }
        }
        match self.b.get(self.at) {
            Some(b'"') => self.string().map(Value::Str),
            Some(b'[') => self.array(),
            Some(b'{') => self.object(),
            Some(_) => self.number(),
            None => Err("json: unexpected end".into()),
        }
    }

    // TRLC-LINKS: REQ-TC-070
    fn number(&mut self) -> Result<Value, String> {
        let start = self.at;
        while self
            .b
            .get(self.at)
            .is_some_and(|c| c.is_ascii_digit() || b"+-.eE".contains(c))
        {
            self.at += 1;
        }
        let t = std::str::from_utf8(&self.b[start..self.at]).unwrap_or("");
        t.parse()
            .map(Value::Num)
            .map_err(|_| format!("json: bad value at {start}"))
    }

    // TRLC-LINKS: REQ-TC-070
    fn string(&mut self) -> Result<String, String> {
        self.at += 1;
        let mut out = Vec::new();
        loop {
            let c = *self.b.get(self.at).ok_or("json: unterminated string")?;
            self.at += 1;
            match c {
                b'"' => break,
                b'\\' => self.escape(&mut out)?,
                c => out.push(c),
            }
        }
        String::from_utf8(out).map_err(|e| e.to_string())
    }

    // TRLC-LINKS: REQ-TC-070
    fn escape(&mut self, out: &mut Vec<u8>) -> Result<(), String> {
        let c = *self.b.get(self.at).ok_or("json: bad escape")?;
        self.at += 1;
        let ch = match c {
            b'n' => '\n',
            b't' => '\t',
            b'r' => '\r',
            b'b' => '\u{8}',
            b'f' => '\u{c}',
            b'u' => {
                let hex = self.b.get(self.at..self.at + 4).ok_or("json: bad escape")?;
                self.at += 4;
                let v = u32::from_str_radix(std::str::from_utf8(hex).unwrap_or(""), 16)
                    .map_err(|e| e.to_string())?;
                char::from_u32(v).unwrap_or('\u{fffd}')
            }
            c => char::from(c),
        };
        let mut buf = [0; 4];
        out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-070
    /// Items up to `close`, each read by `item`, separated by commas.
    fn items(
        &mut self,
        close: u8,
        mut item: impl FnMut(&mut Self) -> Result<(), String>,
    ) -> Result<(), String> {
        self.at += 1;
        self.ws();
        if self.b.get(self.at) == Some(&close) {
            self.at += 1;
            return Ok(());
        }
        loop {
            item(self)?;
            self.ws();
            match self.b.get(self.at) {
                Some(b',') => self.at += 1,
                Some(c) if *c == close => {
                    self.at += 1;
                    return Ok(());
                }
                _ => return Err(format!("json: expected , at {}", self.at)),
            }
        }
    }

    // TRLC-LINKS: REQ-TC-070
    fn array(&mut self) -> Result<Value, String> {
        let mut a = Vec::new();
        self.items(b']', |p| {
            a.push(p.value()?);
            Ok(())
        })?;
        Ok(Value::Arr(a))
    }

    // TRLC-LINKS: REQ-TC-070
    fn object(&mut self) -> Result<Value, String> {
        let mut m = Vec::new();
        self.items(b'}', |p| {
            p.ws();
            if p.b.get(p.at) != Some(&b'"') {
                return Err(format!("json: expected a key at {}", p.at));
            }
            let k = p.string()?;
            p.ws();
            if !p.eat(":") {
                return Err(format!("json: expected : at {}", p.at));
            }
            m.push((k, p.value()?));
            Ok(())
        })?;
        Ok(Value::Obj(m))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-070
    #[test]
    fn round_trip() {
        let t = r#"{"a": [1, 2.5, "x\"y"], "b": {"c": null, "d": true}, "e": Infinity}"#;
        let v = parse(t).unwrap();
        assert_eq!(v.to_json(), t);
        assert_eq!(v.get("a").unwrap().as_arr().unwrap()[1].as_f64(), Some(2.5));
    }

    // TRLC-LINKS: REQ-TC-070
    #[test]
    fn sharc_bench_report() {
        let v = parse(r#"{"cycles":12,"out":["3f800000"],"host":["3f800000"],"hot":[]}"#).unwrap();
        assert_eq!(v.get("cycles").and_then(Value::as_f64), Some(12.0));
        assert_eq!(
            v.get("out").unwrap().as_arr().unwrap()[0].as_str(),
            Some("3f800000")
        );
    }
}
