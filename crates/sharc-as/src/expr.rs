// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! Assembly-time expressions: C integer operators over constants, section-relative labels and
//! external symbols.

use crate::lex::Tok;

/// Value of an expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Val {
    Abs(i64),
    /// Offset in a section of this file (a label).
    Sec {
        sec: usize,
        off: i64,
    },
    /// A symbol not defined in this file (or not yet), plus addend.
    Sym {
        name: String,
        add: i64,
    },
}

impl Val {
    // TRLC-LINKS: REQ-TC-010
    pub fn abs(&self) -> Option<i64> {
        match self {
            Val::Abs(v) => Some(*v),
            _ => None,
        }
    }
}

/// Symbol lookup for expression evaluation.
pub trait Env {
    /// `None` = unknown symbol (becomes [`Val::Sym`] if `allow_undef`).
    fn lookup(&self, name: &str) -> Option<Val>;
    // TRLC-LINKS: REQ-TC-010
    /// The current location (`.` / `$`), if inside a section.
    fn here(&self) -> Option<Val> {
        None
    }
}

pub struct Parser<'a> {
    t: &'a [Tok],
    pub pos: usize,
    env: &'a dyn Env,
    allow_undef: bool,
}

/// An integer operator: the result, or None for a division by zero.
type IntOp = fn(i64, i64) -> Option<i64>;

const INT_OPS: [(&str, IntOp); 18] = [
    ("+", |x, y| Some(x.wrapping_add(y))),
    ("-", |x, y| Some(x.wrapping_sub(y))),
    ("*", |x, y| Some(x.wrapping_mul(y))),
    ("/", |x, y| (y != 0).then(|| x.wrapping_div(y))),
    ("%", |x, y| (y != 0).then(|| x.wrapping_rem(y))),
    ("<<", |x, y| Some(x.wrapping_shl(y as u32))),
    (">>", |x, y| Some(x.wrapping_shr(y as u32))),
    ("&", |x, y| Some(x & y)),
    ("|", |x, y| Some(x | y)),
    ("^", |x, y| Some(x ^ y)),
    ("==", |x, y| Some((x == y) as i64)),
    ("!=", |x, y| Some((x != y) as i64)),
    ("<", |x, y| Some((x < y) as i64)),
    (">", |x, y| Some((x > y) as i64)),
    ("<=", |x, y| Some((x <= y) as i64)),
    (">=", |x, y| Some((x >= y) as i64)),
    ("&&", |x, y| Some((x != 0 && y != 0) as i64)),
    ("||", |x, y| Some((x != 0 || y != 0) as i64)),
];

// TRLC-LINKS: REQ-TC-010
fn int_op(op: &str, x: i64, y: i64) -> Result<i64, String> {
    let Some((_, f)) = INT_OPS.iter().find(|e| e.0 == op) else {
        return Err(format!("unknown operator {op}"));
    };
    f(x, y).ok_or_else(|| "division by zero".into())
}

// TRLC-LINKS: REQ-TC-010
/// `+`/`-` on a section offset (None: not allowed).
fn sec_bin(op: &str, a: &Val, b: &Val) -> Result<Option<Val>, String> {
    use Val::*;
    let (add, sub) = (op == "+", op == "-");
    Ok(match (a, b) {
        (Sec { sec, off }, Abs(y)) if add || sub => Some(Sec {
            sec: *sec,
            off: int_op(op, *off, *y)?,
        }),
        (Abs(x), Sec { sec, off }) if add => Some(Sec {
            sec: *sec,
            off: off + x,
        }),
        (Sec { sec: s1, off: o1 }, Sec { sec: s2, off: o2 }) if sub && s1 == s2 => {
            Some(Abs(o1 - o2))
        }
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-010
/// `+`/`-` on a symbol (None: not allowed).
fn sym_bin(op: &str, a: &Val, b: &Val) -> Result<Option<Val>, String> {
    use Val::*;
    let (add, sub) = (op == "+", op == "-");
    Ok(match (a, b) {
        (Sym { name, add: a0 }, Abs(y)) if add || sub => Some(Sym {
            name: name.clone(),
            add: int_op(op, *a0, *y)?,
        }),
        (Abs(x), Sym { name, add: a0 }) if add => Some(Sym {
            name: name.clone(),
            add: a0 + x,
        }),
        (Sym { name: n1, add: a1 }, Sym { name: n2, add: a2 }) if sub && n1 == n2 => {
            Some(Abs(a1 - a2))
        }
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-010
fn bin(op: &str, a: Val, b: Val) -> Result<Val, String> {
    if let (Val::Abs(x), Val::Abs(y)) = (&a, &b) {
        return Ok(Val::Abs(int_op(op, *x, *y)?));
    }
    let r = match sec_bin(op, &a, &b)? {
        Some(v) => Some(v),
        None => sym_bin(op, &a, &b)?,
    };
    r.ok_or_else(|| format!("operator '{op}' is not allowed on relocatable values"))
}

const LEVELS: &[&[&str]] = &[
    &["||"],
    &["&&"],
    &["|"],
    &["^"],
    &["&"],
    &["==", "!="],
    &["<", ">", "<=", ">="],
    &["<<", ">>"],
    &["+", "-"],
    &["*", "/", "%"],
];

impl<'a> Parser<'a> {
    // TRLC-LINKS: REQ-TC-010
    pub fn new(t: &'a [Tok], env: &'a dyn Env, allow_undef: bool) -> Parser<'a> {
        Parser {
            t,
            pos: 0,
            env,
            allow_undef,
        }
    }

    // TRLC-LINKS: REQ-TC-010
    pub fn at_end(&self) -> bool {
        self.pos >= self.t.len()
    }

    // TRLC-LINKS: REQ-TC-010
    pub fn expr(&mut self) -> Result<Val, String> {
        self.level(0)
    }

    // TRLC-LINKS: REQ-TC-010
    fn level(&mut self, l: usize) -> Result<Val, String> {
        if l == LEVELS.len() {
            return self.unary();
        }
        let mut a = self.level(l + 1)?;
        while let Some(Tok::P(p)) = self.t.get(self.pos) {
            if !LEVELS[l].contains(p) {
                break;
            }
            let op = *p;
            self.pos += 1;
            let b = self.level(l + 1)?;
            a = bin(op, a, b)?;
        }
        Ok(a)
    }

    // TRLC-LINKS: REQ-TC-010
    fn unary(&mut self) -> Result<Val, String> {
        match self.t.get(self.pos) {
            Some(Tok::P("-")) => {
                self.pos += 1;
                bin("-", Val::Abs(0), self.unary()?)
            }
            Some(Tok::P("+")) => {
                self.pos += 1;
                self.unary()
            }
            Some(Tok::P("~")) => {
                self.pos += 1;
                match self.unary()? {
                    Val::Abs(v) => Ok(Val::Abs(!v)),
                    _ => Err("'~' on a relocatable value".into()),
                }
            }
            Some(Tok::P("!")) => {
                self.pos += 1;
                match self.unary()? {
                    Val::Abs(v) => Ok(Val::Abs((v == 0) as i64)),
                    _ => Err("'!' on a relocatable value".into()),
                }
            }
            _ => self.primary(),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    fn primary(&mut self) -> Result<Val, String> {
        let t = self.t.get(self.pos).cloned().ok_or("expression expected")?;
        self.pos += 1;
        match t {
            Tok::Num(n) => Ok(Val::Abs(n)),
            Tok::P("(") => self.paren(),
            Tok::Id(s) => self.ident(s),
            o => Err(format!("unexpected '{o}' in expression")),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// `( expr )` after its `(`.
    fn paren(&mut self) -> Result<Val, String> {
        let v = self.expr()?;
        if !self.t.get(self.pos).is_some_and(|x| x.is_p(")")) {
            return Err("')' expected".into());
        }
        self.pos += 1;
        Ok(v)
    }

    // TRLC-LINKS: REQ-TC-010
    /// `.`/`$` (here) or a symbol.
    fn ident(&self, s: String) -> Result<Val, String> {
        if s == "." || s == "$" {
            return self
                .env
                .here()
                .ok_or_else(|| "'.' outside a section".into());
        }
        match self.env.lookup(&s) {
            Some(v) => Ok(v),
            None if self.allow_undef => Ok(Val::Sym { name: s, add: 0 }),
            None => Err(format!("undefined symbol {s}")),
        }
    }
}

// TRLC-LINKS: REQ-TC-010
/// Evaluate a whole token slice.
pub fn eval(t: &[Tok], env: &dyn Env, allow_undef: bool) -> Result<Val, String> {
    if t.is_empty() {
        return Err("expression expected".into());
    }
    let mut p = Parser::new(t, env, allow_undef);
    let v = p.expr()?;
    if !p.at_end() {
        return Err(format!("unexpected '{}' after expression", t[p.pos]));
    }
    Ok(v)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lex::tokenize;
    struct E;
    impl Env for E {
        fn lookup(&self, n: &str) -> Option<Val> {
            match n {
                "K" => Some(Val::Abs(10)),
                "a" => Some(Val::Sec { sec: 0, off: 4 }),
                "b" => Some(Val::Sec { sec: 0, off: 9 }),
                "c" => Some(Val::Sec { sec: 1, off: 0 }),
                _ => None,
            }
        }
    }
    fn ev(s: &str) -> Result<Val, String> {
        eval(&tokenize(s).unwrap(), &E, true)
    }
    // TRLC-LINKS: REQ-TC-010
    #[test]
    fn arithmetic() {
        assert_eq!(ev("1 + 2 * 3"), Ok(Val::Abs(7)));
        assert_eq!(ev("(1 << 3) | 1"), Ok(Val::Abs(9)));
        assert_eq!(ev("-K + ~0"), Ok(Val::Abs(-11)));
        assert_eq!(ev("K == 10 && 1"), Ok(Val::Abs(1)));
    }

    // TRLC-LINKS: REQ-TC-010
    #[test]
    fn remainder_and_section_offsets() {
        assert_eq!(ev("0x10 % 3"), Ok(Val::Abs(1)));
        assert_eq!(ev("b - a"), Ok(Val::Abs(5)));
        assert_eq!(ev("a + 2"), Ok(Val::Sec { sec: 0, off: 6 }));
        assert_eq!(
            ev("ext - 1"),
            Ok(Val::Sym {
                name: "ext".into(),
                add: -1
            })
        );
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    #[test]
    fn errors() {
        assert!(ev("a - c").is_err());
        assert!(ev("a * 2").is_err());
        assert!(ev("1 / 0").is_err());
        assert!(ev("1 2").is_err());
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    #[test]
    fn undefined_symbol_without_allow_undef() {
        assert!(eval(&tokenize("zz").unwrap(), &E, false).is_err());
    }
}
