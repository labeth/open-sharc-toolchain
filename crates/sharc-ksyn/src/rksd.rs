// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The routine section of a `.ksd` text (docs/design/ksyn.md section 3.4), after the
//! kernel's statements:
//!
//! ```text
//! routine SYM
//! table NAME x=EXPR [int]        (a word the setup code fills)
//! state NAME [init=EXPR] [int]   (a word kept between calls, EXPR after clearing, else 0)
//! block NAME
//! v = const 0.5f | -1 | 0x7F     (float literals have a point, an exponent or an f)
//! v = keep NAME x|y
//! v = iter
//! v = load PLACE                 (PLACE: WORD, REGION.OBJ[.x|.y], REGION.OBJ[.x|.y] back K)
//! store PLACE v
//! v = OP a [b]                   (routine::ROp keywords; bset / bclr: v = bset a K)
//! v = sel TEST then a else b
//! br TEST then BLOCK else BLOCK
//! jump BLOCK
//! return
//! ```
//!
//! TEST is `eq|ne|lt|le|gt|ge a [b]` (the flags of a - b, or of a) or `set|clr K a`.

use crate::desc::{Desc, DescError, RegionKind};
use crate::routine::{Exit, Place, RBlock, RCond, ROp, RStmt, Routine, Test, Ty, Word};

type R<T> = Result<T, DescError>;

/// An exit whose blocks are still names.
#[derive(Clone, Debug)]
enum PExit {
    Jump(String),
    Br(Test, String, String),
    Return,
}

/// The routine parser.
pub(crate) struct RParse {
    r: Routine,
    exits: Vec<Option<PExit>>,
    /// The line of each block's `block` statement.
    lines: Vec<usize>,
    pub line: usize,
}

impl RParse {
    // TRLC-LINKS: REQ-TC-785
    pub(crate) fn new(sym: &str) -> RParse {
        RParse {
            r: Routine {
                sym: sym.to_string(),
                ..Routine::default()
            },
            exits: Vec::new(),
            lines: Vec::new(),
            line: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-785
    fn err<T>(&self, msg: impl Into<String>) -> R<T> {
        Err(DescError {
            line: self.line,
            msg: msg.into(),
        })
    }

    // TRLC-LINKS: REQ-TC-785
    /// One line of the routine section.
    pub(crate) fn line_(&mut self, d: &Desc, w: &[&str]) -> R<()> {
        match w[0] {
            "table" | "state" => self.word(w),
            "block" => self.block(w),
            "jump" | "br" | "return" => self.exit(w),
            "store" => self.store(d, w),
            _ => self.assign(d, w),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    fn word(&mut self, w: &[&str]) -> R<()> {
        let Some(name) = w.get(1) else {
            return self.err("table|state NAME ...");
        };
        if self.word_index(name).is_some() {
            return self.err(format!("word {name} declared twice"));
        }
        let table = w[0] == "table";
        let key = if table { "x=" } else { "init=" };
        let expr = w[2..]
            .iter()
            .find_map(|x| x.strip_prefix(key))
            .map(str::to_string);
        if table && expr.is_none() {
            return self.err("a table word needs x=EXPR");
        }
        self.r.words.push(Word {
            name: name.to_string(),
            table,
            expr,
            int: w[2..].contains(&"int"),
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    fn word_index(&self, name: &str) -> Option<usize> {
        self.r.words.iter().position(|x| x.name == name)
    }

    // TRLC-LINKS: REQ-TC-785
    fn block(&mut self, w: &[&str]) -> R<()> {
        let Some(name) = w.get(1) else {
            return self.err("block NAME");
        };
        if self.r.blocks.iter().any(|b| b.name == *name) {
            return self.err(format!("block {name} declared twice"));
        }
        if self.exits.last().is_some_and(Option::is_none) {
            return self.err("the block before has no branch, jump or return");
        }
        self.r.blocks.push(RBlock {
            name: name.to_string(),
            stmts: Vec::new(),
            exit: Exit::Return,
        });
        self.exits.push(None);
        self.lines.push(self.line);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// The open block's statements (an error outside a block or after its exit).
    fn open(&mut self) -> R<&mut Vec<RStmt>> {
        match self.exits.last() {
            Some(None) => Ok(&mut self.r.blocks.last_mut().expect("a block").stmts),
            _ => self.err("a statement outside a block (or after its exit)"),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    fn exit(&mut self, w: &[&str]) -> R<()> {
        let e = match w {
            ["return"] => PExit::Return,
            ["jump", b] => PExit::Jump(b.to_string()),
            ["br", rest @ ..] => {
                let (test, k) = self.test(rest)?;
                match &rest[k..] {
                    ["then", t, "else", f] => PExit::Br(test, t.to_string(), f.to_string()),
                    _ => return self.err("br TEST then BLOCK else BLOCK"),
                }
            }
            _ => return self.err("return | jump BLOCK | br TEST then BLOCK else BLOCK"),
        };
        self.open()?;
        *self.exits.last_mut().expect("a block") = Some(e);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// A test at the start of `w` and the words it took.
    fn test(&mut self, w: &[&str]) -> R<(Test, usize)> {
        let (cond, k) = self.cond(w)?;
        let ops: Vec<&str> = w[k..]
            .iter()
            .take_while(|x| **x != "then")
            .copied()
            .collect();
        let bits = matches!(cond, RCond::Set(_) | RCond::Clr(_));
        let most = if bits { 1 } else { 2 };
        if !(1..=most).contains(&ops.len()) {
            return self.err("a test takes one or two operands (a bit test one)");
        }
        let a = self.use_(ops[0])?;
        let b = ops.get(1).map(|x| self.use_(x)).transpose()?;
        if b.is_some_and(|b| self.r.tys[b] != self.r.tys[a]) {
            return self.err("a test compares two values of one type");
        }
        if bits && self.r.tys[a] != Ty::I {
            return self.err("a bit test is on an integer");
        }
        Ok((Test { cond, a, b }, k + ops.len()))
    }

    // TRLC-LINKS: REQ-TC-785
    fn use_(&self, name: &str) -> R<usize> {
        match self.r.vars.iter().position(|v| v == name) {
            Some(v) => Ok(v),
            None => self.err(format!("variable {name} used before any definition")),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// The variable `name` defined with type `ty` (the same at every definition).
    fn def(&mut self, name: &str, ty: Ty) -> R<usize> {
        if let Some(v) = self.r.vars.iter().position(|v| v == name) {
            if self.r.tys[v] != ty {
                return self.err(format!("{name} defined with two types"));
            }
            return Ok(v);
        }
        self.r.vars.push(name.to_string());
        self.r.tys.push(ty);
        Ok(self.r.vars.len() - 1)
    }

    // TRLC-LINKS: REQ-TC-785
    fn store(&mut self, d: &Desc, w: &[&str]) -> R<()> {
        let [_, place @ .., v] = w else {
            return self.err("store PLACE v");
        };
        let (at, _) = self.place(d, place)?;
        let src = self.use_(v)?;
        self.open()?.push(RStmt::Store { at, src });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// The condition at the start of `w` and the words it took.
    fn cond(&self, w: &[&str]) -> R<(RCond, usize)> {
        const CONDS: [(&str, RCond); 6] = [
            ("eq", RCond::Eq),
            ("ne", RCond::Ne),
            ("lt", RCond::Lt),
            ("le", RCond::Le),
            ("gt", RCond::Gt),
            ("ge", RCond::Ge),
        ];
        let first = w.first().copied().unwrap_or("");
        if let Some((_, c)) = CONDS.iter().find(|x| x.0 == first) {
            return Ok((*c, 1));
        }
        let bit = w
            .get(1)
            .and_then(|b| b.parse::<u8>().ok())
            .filter(|b| *b < 32);
        match (first, bit) {
            ("set", Some(b)) => Ok((RCond::Set(b), 2)),
            ("clr", Some(b)) => Ok((RCond::Clr(b), 2)),
            ("set" | "clr", None) => self.err("set|clr BIT a"),
            _ => self.err("a test: eq|ne|lt|le|gt|ge a [b], set|clr K a"),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// A place and the type of its words.
    fn place(&self, d: &Desc, w: &[&str]) -> R<(Place, Ty)> {
        let back = self.back(w)?;
        if let (Some(k), None) = (self.word_index(w[0]), back) {
            let ty = if self.r.words[k].int { Ty::I } else { Ty::F };
            return Ok((Place::Word(k), ty));
        }
        let (obj, lane) = self.obj_lane(d, w[0])?;
        let ring = matches!(d.regions[d.objs[obj].region].kind, RegionKind::Ring { .. });
        let ty = if d.objs[obj].int { Ty::I } else { Ty::F };
        match (ring, back) {
            (true, Some(back)) => Ok((Place::Ring { obj, lane, back }, ty)),
            (false, None) => Ok((Place::Obj { obj, lane }, ty)),
            _ => self.err("ring objects take `back K`, others not"),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// A place's `back K`, if it has one.
    fn back(&self, w: &[&str]) -> R<Option<u32>> {
        match w {
            [_] => Ok(None),
            [_, "back", k] => k.parse::<u32>().map(Some).or_else(|_| self.err("back K")),
            _ => self.err("PLACE: WORD | REGION.OBJ[.x|.y] [back K]"),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// `REGION.OBJ[.x|.y]`: the object and lane.
    fn obj_lane(&self, d: &Desc, s: &str) -> R<(usize, u8)> {
        let parts: Vec<&str> = s.split('.').collect();
        let (rn, on, lane) = match parts[..] {
            [r, o] | [r, o, "x"] => (r, o, 0),
            [r, o, "y"] => (r, o, 1),
            _ => return self.err(format!("unknown place {s}")),
        };
        let obj = d.region(rn).and_then(|r| d.obj(r, on));
        let obj = obj.map_or_else(|| self.err(format!("unknown object {rn}.{on}")), Ok)?;
        Ok((obj, lane))
    }

    // TRLC-LINKS: REQ-TC-785
    fn assign(&mut self, d: &Desc, w: &[&str]) -> R<()> {
        let [dst, "=", rhs @ ..] = w else {
            return self.err(format!("unknown routine statement {}", w[0]));
        };
        let (s, ty) = match rhs {
            ["const", c] => (RStmt::Const { dst: 0, bits: 0 }, self.literal(c)?.1),
            ["keep", ..] | ["iter"] => self.source(d, rhs)?,
            ["load", place @ ..] => {
                let (at, ty) = self.place(d, place)?;
                (RStmt::Load { dst: 0, at }, ty)
            }
            ["sel", rest @ ..] => self.sel(rest)?,
            [op, args @ ..] => self.op(op, args)?,
            [] => return self.err("missing right-hand side"),
        };
        let v = self.def(dst, ty)?;
        let s = match (s, rhs) {
            (RStmt::Const { .. }, [_, c]) => RStmt::Const {
                dst: v,
                bits: self.literal(c)?.0,
            },
            (s, _) => with_dst(s, v),
        };
        self.open()?.push(s);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// `keep NAME x|y` or `iter`.
    fn source(&self, d: &Desc, rhs: &[&str]) -> R<(RStmt, Ty)> {
        match rhs {
            ["iter"] => Ok((RStmt::Iter { dst: 0 }, Ty::I)),
            ["keep", name, lane @ ("x" | "y")] => {
                let Some(val) = d.val(name) else {
                    return self.err(format!("unknown kernel value {name}"));
                };
                let lane = u8::from(*lane == "y");
                Ok((RStmt::Keep { dst: 0, val, lane }, Ty::F))
            }
            _ => self.err("keep NAME x|y"),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    fn sel(&mut self, w: &[&str]) -> R<(RStmt, Ty)> {
        let (test, k) = self.test(w)?;
        let ["then", a, "else", b] = w[k..] else {
            return self.err("sel TEST then a else b");
        };
        let (a, b) = (self.use_(a)?, self.use_(b)?);
        if self.r.tys[a] != self.r.tys[b] {
            return self.err("sel chooses between two values of one type");
        }
        let ty = self.r.tys[a];
        Ok((RStmt::Sel { dst: 0, test, a, b }, ty))
    }

    // TRLC-LINKS: REQ-TC-785
    fn op(&self, name: &str, args: &[&str]) -> R<(RStmt, Ty)> {
        let Some((op, n, ty)) = ROp::parse(name) else {
            return self.err(format!("unknown routine op {name}"));
        };
        let bit = matches!(op, ROp::BSet(_) | ROp::BClr(_));
        let want = n + usize::from(bit);
        if args.len() != want {
            return self.err(format!("{name} takes {want} operands"));
        }
        let srcs = args[..n]
            .iter()
            .map(|a| self.use_(a))
            .collect::<R<Vec<_>>>()?;
        let op = match (op, args.get(1).and_then(|k| k.parse::<u8>().ok())) {
            (ROp::BSet(_), Some(k)) if k < 32 => ROp::BSet(k),
            (ROp::BClr(_), Some(k)) if k < 32 => ROp::BClr(k),
            (o, _) if !bit => o,
            _ => return self.err("bset|bclr a K, K < 32"),
        };
        Ok((RStmt::Op { op, dst: 0, srcs }, ty))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The bits and type of a literal.
    fn literal(&self, c: &str) -> R<(u32, Ty)> {
        if let Some(h) = c.strip_prefix("0x") {
            return u32::from_str_radix(h, 16)
                .map(|b| (b, Ty::I))
                .or_else(|_| self.err(format!("bad literal {c}")));
        }
        let float = c.contains(['.', 'e', 'f']);
        if float {
            let f: f32 = c
                .trim_end_matches('f')
                .parse()
                .or_else(|_| self.err(format!("bad literal {c}")))?;
            return Ok((f.to_bits(), Ty::F));
        }
        c.parse::<i32>()
            .map(|i| (i.cast_unsigned(), Ty::I))
            .or_else(|_| self.err(format!("bad literal {c}")))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The routine, its exits resolved.
    pub(crate) fn finish(mut self) -> R<Routine> {
        if self.r.blocks.is_empty() {
            return self.err("a routine needs a block");
        }
        for k in 0..self.r.blocks.len() {
            self.line = self.lines[k];
            let exit = match self.exits[k].clone() {
                None => return self.err("block without a branch, jump or return"),
                Some(PExit::Return) => Exit::Return,
                Some(PExit::Jump(b)) => Exit::Jump(self.label(&b)?),
                Some(PExit::Br(test, t, f)) => Exit::Br {
                    test,
                    t: self.label(&t)?,
                    f: self.label(&f)?,
                },
            };
            self.r.blocks[k].exit = exit;
        }
        Ok(self.r)
    }

    // TRLC-LINKS: REQ-TC-785
    fn label(&self, name: &str) -> R<usize> {
        match self.r.blocks.iter().position(|b| b.name == name) {
            Some(b) => Ok(b),
            None => self.err(format!("unknown block {name}")),
        }
    }
}

// TRLC-LINKS: REQ-TC-785
/// Statement `s` defining `v`.
fn with_dst(s: RStmt, v: usize) -> RStmt {
    match s {
        RStmt::Const { bits, .. } => RStmt::Const { dst: v, bits },
        RStmt::Keep { val, lane, .. } => RStmt::Keep { dst: v, val, lane },
        RStmt::Iter { .. } => RStmt::Iter { dst: v },
        RStmt::Load { at, .. } => RStmt::Load { dst: v, at },
        RStmt::Op { op, srcs, .. } => RStmt::Op { op, dst: v, srcs },
        RStmt::Sel { test, a, b, .. } => RStmt::Sel { dst: v, test, a, b },
        s @ RStmt::Store { .. } => s,
    }
}
