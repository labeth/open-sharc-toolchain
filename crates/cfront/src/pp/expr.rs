// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! `#if` constant expression evaluation (C11 6.10.1): all arithmetic in
//! `intmax_t` / `uintmax_t` (64 bits on this target).

use super::{Token, TokenKind};
use crate::diag::Loc;
use crate::literal;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct V {
    v: u64,
    u: bool,
}

impl V {
    // TRLC-LINKS: REQ-TC-051
    fn s(v: i64) -> V {
        V {
            v: v as u64,
            u: false,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    fn truthy(self) -> bool {
        self.v != 0
    }
}

struct P<'a> {
    t: &'a [Token],
    i: usize,
    err: Option<(Loc, String)>,
    end: Loc,
    /// Parentheses, unary operators and `?:` being evaluated (REQ-TC-922).
    depth: usize,
}

/// The deepest nesting of parentheses, unary operators and `?:` in an `#if` expression
/// (REQ-TC-922): far above the 63 levels of parenthesised expression C17 5.2.4.1 requires,
/// and the evaluator recurses once per level.
pub(super) const MAX_DEPTH: usize = 256;

// TRLC-LINKS: REQ-TC-051
/// Evaluates a fully macro-expanded `#if` line (identifiers already
/// replaced by 0, `defined` already resolved). Returns the truth value.
pub fn eval(toks: &[Token], end: Loc) -> Result<bool, (Loc, String)> {
    if toks.is_empty() {
        return Err((end, "#if with no expression".into()));
    }
    let mut p = P {
        t: toks,
        i: 0,
        err: None,
        end,
        depth: 0,
    };
    let v = p.cond(true);
    if p.err.is_none() && p.i < toks.len() {
        let t = &toks[p.i];
        p.fail(
            t.loc,
            format!("missing binary operator before token \"{}\"", t.text),
        );
    }
    match p.err {
        Some(e) => Err(e),
        None => Ok(v.truthy()),
    }
}

impl P<'_> {
    // TRLC-LINKS: REQ-TC-051
    fn fail(&mut self, loc: Loc, msg: String) {
        if self.err.is_none() {
            self.err = Some((loc, msg));
        }
    }
    // TRLC-LINKS: REQ-TC-051
    fn peek_is_punct(&self, s: &str) -> bool {
        self.t
            .get(self.i)
            .is_some_and(|t| t.kind == TokenKind::Punct && t.text == s)
    }
    // TRLC-LINKS: REQ-TC-051
    fn loc(&self) -> Loc {
        self.t.get(self.i).map(|t| t.loc).unwrap_or(self.end)
    }
    // TRLC-LINKS: REQ-TC-051
    fn expect(&mut self, s: &str) {
        if self.peek_is_punct(s) {
            self.i += 1;
        } else {
            let l = self.loc();
            self.fail(l, format!("expected '{s}' in preprocessor expression"));
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn cond(&mut self, ev: bool) -> V {
        let c = self.binary(0, ev);
        if self.peek_is_punct("?") {
            self.i += 1;
            let a = self.comma(ev && c.truthy());
            self.expect(":");
            let b = self.nested(|p| p.cond(ev && !c.truthy()));
            let u = a.u || b.u;
            let r = if c.truthy() { a } else { b };
            return V { v: r.v, u };
        }
        c
    }

    // TRLC-LINKS: REQ-TC-051
    fn comma(&mut self, ev: bool) -> V {
        let mut v = self.cond(ev);
        while self.peek_is_punct(",") {
            self.i += 1;
            v = self.cond(ev);
        }
        v
    }

    // TRLC-LINKS: REQ-TC-051
    fn prec(op: &str) -> Option<u8> {
        const PREC: [(&str, u8); 18] = [
            ("||", 1),
            ("&&", 2),
            ("|", 3),
            ("^", 4),
            ("&", 5),
            ("==", 6),
            ("!=", 6),
            ("<", 7),
            (">", 7),
            ("<=", 7),
            (">=", 7),
            ("<<", 8),
            (">>", 8),
            ("+", 9),
            ("-", 9),
            ("*", 10),
            ("/", 10),
            ("%", 10),
        ];
        PREC.iter().find(|(o, _)| *o == op).map(|&(_, p)| p)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The binary operator at the cursor (its spelling, location and precedence) when it
    /// binds tighter than `min` and no error is pending.
    fn next_op(&self, min: u8) -> Option<(String, Loc, u8)> {
        if self.err.is_some() {
            return None;
        }
        let t = self.t.get(self.i)?;
        if t.kind != TokenKind::Punct {
            return None;
        }
        let p = Self::prec(&t.text)?;
        (p > min).then(|| (t.text.clone(), t.loc, p))
    }

    // TRLC-LINKS: REQ-TC-051
    fn binary(&mut self, min: u8, ev: bool) -> V {
        let mut l = self.unary(ev);
        while let Some((op, loc, p)) = self.next_op(min) {
            self.i += 1;
            let rev = match op.as_str() {
                "&&" => ev && l.truthy(),
                "||" => ev && !l.truthy(),
                _ => ev,
            };
            let r = self.binary(p, rev);
            l = self.apply(&op, (l, r), (ev, loc));
        }
        l
    }

    // TRLC-LINKS: REQ-TC-051
    /// Applies binary `op` to the operands `(l, r)`; `(ev, loc)` says whether the operation
    /// is evaluated (a division by zero is an error only then) and where.
    fn apply(&mut self, op: &str, (l, r): (V, V), at: (bool, Loc)) -> V {
        match op {
            "&&" | "||" | "==" | "!=" | "<" | ">" | "<=" | ">=" => {
                V::s(Self::compare(op, l, r) as i64)
            }
            "<<" | ">>" => Self::shift(op, l, r),
            "&" | "|" | "^" => Self::bitwise(op, l, r),
            "/" | "%" => self.divide(op, (l, r), at),
            _ => Self::arith(op, l, r),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The logical, equality and relational operators.
    fn compare(op: &str, l: V, r: V) -> bool {
        match op {
            "&&" => l.truthy() && r.truthy(),
            "||" => l.truthy() || r.truthy(),
            "==" => l.v == r.v,
            "!=" => l.v != r.v,
            _ => Self::order(op, l, r),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `<`, `>`, `<=` or `>=`, unsigned when either operand is.
    fn order(op: &str, l: V, r: V) -> bool {
        let ord = if l.u || r.u {
            l.v.cmp(&r.v)
        } else {
            (l.v as i64).cmp(&(r.v as i64))
        };
        match op {
            "<" => ord.is_lt(),
            ">" => ord.is_gt(),
            "<=" => ord.is_le(),
            _ => ord.is_ge(),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `<<` or `>>` (the result has the type of the left operand).
    fn shift(op: &str, l: V, r: V) -> V {
        if op == "<<" {
            let sh = r.v as u32;
            let v = if sh >= 64 { 0 } else { l.v << sh };
            return V { v, u: l.u };
        }
        let sh = (r.v as u32).min(63);
        let v = if l.u {
            l.v >> sh
        } else {
            ((l.v as i64) >> sh) as u64
        };
        V { v, u: l.u }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The additive operators and `*` (anything else is 0).
    fn arith(op: &str, l: V, r: V) -> V {
        let v = match op {
            "+" => l.v.wrapping_add(r.v),
            "-" => l.v.wrapping_sub(r.v),
            "*" => l.v.wrapping_mul(r.v),
            _ => return V::s(0),
        };
        V { v, u: l.u || r.u }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `&`, `|` or `^`.
    fn bitwise(op: &str, l: V, r: V) -> V {
        let v = match op {
            "&" => l.v & r.v,
            "|" => l.v | r.v,
            _ => l.v ^ r.v,
        };
        V { v, u: l.u || r.u }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `/` or `%`; dividing by zero gives 0 and, when evaluated, an error.
    fn divide(&mut self, op: &str, (l, r): (V, V), (ev, loc): (bool, Loc)) -> V {
        let u = l.u || r.u;
        if r.v == 0 {
            if ev {
                self.fail(loc, "division by zero in #if".into());
            }
            return V { v: 0, u };
        }
        let (a, c) = (l.v as i64, r.v as i64);
        let v = match (u, op == "/") {
            (true, true) => l.v / r.v,
            (true, false) => l.v % r.v,
            (false, true) => a.wrapping_div(c) as u64,
            (false, false) => a.wrapping_rem(c) as u64,
        };
        V { v, u }
    }

    // TRLC-LINKS: REQ-TC-922
    /// Evaluates with `f` one nesting level deeper: beyond [`MAX_DEPTH`] (or after an error)
    /// a zero without evaluating, so the recursion is bounded and ends early.
    fn nested(&mut self, f: impl FnOnce(&mut Self) -> V) -> V {
        if self.err.is_some() {
            return V::s(0);
        }
        if self.depth >= MAX_DEPTH {
            let l = self.loc();
            return self.fail_zero(l, "#if expression nested too deeply".into());
        }
        self.depth += 1;
        let v = f(self);
        self.depth -= 1;
        v
    }

    // TRLC-LINKS: REQ-TC-051
    fn unary(&mut self, ev: bool) -> V {
        self.nested(|p| p.unary_operand(ev))
    }

    // TRLC-LINKS: REQ-TC-051
    /// The operand of [`Self::unary`].
    fn unary_operand(&mut self, ev: bool) -> V {
        let Some(t) = self.t.get(self.i).cloned() else {
            let l = self.end;
            return self.fail_zero(l, "expected value in preprocessor expression".into());
        };
        self.i += 1;
        match t.kind {
            TokenKind::Punct => self.prefix(&t, ev),
            TokenKind::Number => self.number(&t),
            TokenKind::Char => match literal::parse_char(&t.text) {
                Ok((v, _, _)) => V::s(v),
                Err(e) => self.fail_zero(t.loc, e),
            },
            _ => self.invalid(&t),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A parenthesised expression or a unary operator applied to the next operand.
    fn prefix(&mut self, t: &Token, ev: bool) -> V {
        match t.text.as_str() {
            "(" => {
                let v = self.comma(ev);
                self.expect(")");
                v
            }
            "+" => self.unary(ev),
            "-" => {
                let v = self.unary(ev);
                V {
                    v: v.v.wrapping_neg(),
                    u: v.u,
                }
            }
            "~" => {
                let v = self.unary(ev);
                V { v: !v.v, u: v.u }
            }
            "!" => {
                let v = self.unary(ev);
                V::s(!v.truthy() as i64)
            }
            _ => self.invalid(t),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// An integer constant: in #if every integer has type intmax_t or uintmax_t (6.10.1p4).
    fn number(&mut self, t: &Token) -> V {
        match literal::parse_number(&t.text) {
            Ok(literal::Number::Int(i)) => V {
                v: i.value,
                u: i.unsigned || i.value > i64::MAX as u64,
            },
            Ok(_) => self.fail_zero(t.loc, "floating constant in preprocessor expression".into()),
            Err(e) => self.fail_zero(t.loc, e),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn invalid(&mut self, t: &Token) -> V {
        let msg = format!(
            "token \"{}\" is not valid in preprocessor expressions",
            t.text
        );
        self.fail_zero(t.loc, msg)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Records the error (if it is the first) and yields 0.
    fn fail_zero(&mut self, loc: Loc, msg: String) -> V {
        self.fail(loc, msg);
        V::s(0)
    }
}
