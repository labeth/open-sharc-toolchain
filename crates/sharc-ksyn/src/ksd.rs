// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The `.ksd` text form of a kernel description (docs/design/ksyn.md section 3): one
//! declaration or statement per line, `#` starts a comment.
//!
//! ```text
//! kernel NAME
//! lanes 2
//! region NAME table|record|fixed|stream|ring [bus=dm|pm|any] [step=S] [len=N] [circ]
//! obj REGION.NAME [at=K] [x=EXPR] [y=EXPR] [int]
//! pin NAME rN INIT
//! v = load REGION.NAME [bcast]
//! store REGION.NAME v [swap] [junky] [keepx]
//! v = fmul a b            (and the other opcodes of desc::Opc; faddsub has two results: v w = ...)
//! guard call|exit SYM if le|lt|eq|ne on v [keep a,b,...] [writes OBJ,...]
//! once STATEMENT          (a load, store or op run once before the loop, in SISD)
//! setup C-PARAMETER       (the parameter of the generated table setup function, e.g. `trk *d`)
//! routine SYM             (the guard's routine; the rest of the text, crate::rksd)
//! ```
//!
//! An object reference to an undeclared object of a fixed, stream or ring region `R@K` makes
//! the object `@K` at offset K.

use crate::desc::{Bus, Cond, Desc, DescError, Obj, Opc, Pin, Region, RegionKind, Stmt};

type R<T> = Result<T, DescError>;

/// Parser state: the description so far, the current line and whether it is a `once` one.
struct P {
    d: Desc,
    line: usize,
    once: bool,
    /// The routine section, from its `routine` line on.
    rt: Option<crate::rksd::RParse>,
}

/// A declaration or statement keyword and its parser.
type Handler = (&'static str, fn(&mut P, &[&str]) -> R<()>);

/// The keywords that start a line (any other line is an assignment).
const HANDLERS: [Handler; 9] = [
    ("once", P::once),
    ("setup", P::setup),
    ("kernel", P::kernel),
    ("lanes", P::lanes),
    ("region", P::region),
    ("obj", P::obj),
    ("pin", P::pin),
    ("store", P::store),
    ("guard", P::guard),
];

// TRLC-LINKS: REQ-TC-780
/// Parse a `.ksd` text.
pub fn parse(text: &str) -> R<Desc> {
    let mut p = P {
        d: Desc {
            lanes: 1,
            ..Desc::default()
        },
        line: 0,
        once: false,
        rt: None,
    };
    for (k, raw) in text.lines().enumerate() {
        p.line = k + 1;
        let ln = raw.split('#').next().unwrap_or("").trim();
        if !ln.is_empty() {
            p.line_(ln)?;
        }
    }
    if let Some(rt) = p.rt.take() {
        p.d.routine = Some(rt.finish()?);
    }
    crate::check::check(&p.d)?;
    Ok(p.d)
}

// TRLC-LINKS: REQ-TC-780, REQ-TC-822
/// A guard's condition by its name.
fn guard_cond(name: &str) -> Option<Cond> {
    [
        ("le", Cond::Le),
        ("lt", Cond::Lt),
        ("eq", Cond::Eq),
        ("ne", Cond::Ne),
    ]
    .into_iter()
    .find_map(|(n, c)| (n == name).then_some(c))
}

impl P {
    // TRLC-LINKS: REQ-TC-780
    fn err<T>(&self, msg: impl Into<String>) -> R<T> {
        Err(DescError {
            line: self.line,
            msg: msg.into(),
        })
    }

    // TRLC-LINKS: REQ-TC-780
    fn line_(&mut self, ln: &str) -> R<()> {
        let w: Vec<&str> = ln.split_whitespace().collect();
        if let Some(rt) = self.rt.as_mut() {
            rt.line = self.line;
            return rt.line_(&self.d, &w);
        }
        if let ["routine", sym] = w[..] {
            self.rt = Some(crate::rksd::RParse::new(sym));
            return Ok(());
        }
        match HANDLERS.iter().find(|h| h.0 == w[0]) {
            Some(h) => (h.1)(self, &w),
            None => self.assign(&w),
        }
    }

    // TRLC-LINKS: REQ-TC-780
    /// `once STATEMENT`: the statement goes to the run-once list.
    fn once(&mut self, w: &[&str]) -> R<()> {
        let decl = HANDLERS
            .iter()
            .any(|h| h.0 == w.get(1).copied().unwrap_or("once"));
        if w.len() < 2 || (decl && w[1] != "store") {
            return self.err("once STATEMENT (a load, store or op)");
        }
        self.once = true;
        let r = self.line_(&w[1..].join(" "));
        self.once = false;
        r
    }

    // TRLC-LINKS: REQ-TC-780
    fn setup(&mut self, w: &[&str]) -> R<()> {
        if w.len() < 2 {
            return self.err("setup C-PARAMETER");
        }
        self.d.setup = Some(w[1..].join(" "));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-780
    /// Add a statement to the loop or, on a `once` line, to the run-once list.
    fn push(&mut self, s: Stmt) {
        if self.once {
            self.d.once.push(s);
        } else {
            self.d.stmts.push(s);
        }
    }

    // TRLC-LINKS: REQ-TC-780
    fn kernel(&mut self, w: &[&str]) -> R<()> {
        match w {
            [_, name] => {
                self.d.name = name.to_string();
                Ok(())
            }
            _ => self.err("kernel NAME"),
        }
    }

    // TRLC-LINKS: REQ-TC-780
    fn lanes(&mut self, w: &[&str]) -> R<()> {
        match w.get(1).copied() {
            Some("1") => self.d.lanes = 1,
            Some("2") => self.d.lanes = 2,
            _ => return self.err("lanes must be 1 or 2"),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-780
    fn region(&mut self, w: &[&str]) -> R<()> {
        if w.len() < 3 || self.d.region(w[1]).is_some() {
            return self.err("region NAME KIND ..., names unique");
        }
        let kv = KeyVals::new(&w[3..]);
        let kind = self.region_kind(w[2], &kv)?;
        let bus = match kv.get("bus").unwrap_or("any") {
            "dm" => Bus::Dm,
            "pm" => Bus::Pm,
            "any" => Bus::Any,
            b => return self.err(format!("unknown bus {b}")),
        };
        self.d.regions.push(Region {
            name: w[1].to_string(),
            kind,
            bus,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-780
    fn region_kind(&self, k: &str, kv: &KeyVals) -> R<RegionKind> {
        let step = kv.int("step").unwrap_or(1) as i32;
        let len = kv.int("len").filter(|l| *l > 0).map(|l| l as u32);
        Ok(match (k, len) {
            ("table", _) => RegionKind::Table,
            ("record", _) => RegionKind::Record,
            ("scratch", _) => RegionKind::Scratch,
            ("fixed", _) => RegionKind::Fixed,
            ("stream", _) => RegionKind::Stream {
                step,
                circ: kv.flag("circ"),
            },
            ("ring", Some(len)) => RegionKind::Ring { len, step },
            _ => return self.err(format!("unknown region kind {k} (a ring needs len=N)")),
        })
    }

    // TRLC-LINKS: REQ-TC-780
    fn obj(&mut self, w: &[&str]) -> R<()> {
        let Some((rn, on)) = w.get(1).and_then(|s| s.split_once('.')) else {
            return self.err("obj REGION.NAME");
        };
        let Some(region) = self.d.region(rn) else {
            return self.err(format!("unknown region {rn}"));
        };
        if self.d.obj(region, on).is_some() {
            return self.err(format!("object {rn}.{on} declared twice"));
        }
        let kv = KeyVals::new(&w[2..]);
        self.d.objs.push(Obj {
            region,
            name: on.to_string(),
            at: kv.int("at").map(|v| v as u32),
            x: kv.get("x").map(str::to_string),
            y: kv.get("y").map(str::to_string),
            int: kv.flag("int"),
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-780
    fn pin(&mut self, w: &[&str]) -> R<()> {
        let reg = w
            .get(2)
            .and_then(|r| r.strip_prefix('r')?.parse::<u8>().ok());
        let (Some(reg), Some(init)) = (reg.filter(|r| *r < 16), w.get(3)) else {
            return self.err("pin NAME rN INIT");
        };
        let val = self.def(w[1])?;
        self.d.pins.push(Pin {
            val,
            reg,
            init: init.to_string(),
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-780
    fn store(&mut self, w: &[&str]) -> R<()> {
        if w.get(2) == Some(&"idx") {
            return self.scatter(w);
        }
        if w.len() < 3 {
            return self.err("store OBJ v [swap] [junky] [keepx] [lane=x|y]");
        }
        let obj = self.objref(w[1])?;
        let src = self.use_(w[2])?;
        let flags = &w[3..];
        if let Some(f) = flags
            .iter()
            .find(|f| !matches!(**f, "swap" | "junky" | "keepx" | "lane=x" | "lane=y"))
        {
            return self.err(format!("unknown store flag {f}"));
        }
        let lane = flags.iter().find_map(|f| match *f {
            "lane=x" => Some(0),
            "lane=y" => Some(1),
            _ => None,
        });
        self.push(Stmt::Store {
            src,
            obj,
            swap: flags.contains(&"swap"),
            junk_y: flags.contains(&"junky"),
            keep_x: flags.contains(&"keepx"),
            lane,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-780
    /// Parses a comma-separated list of object references (`OBJ,OBJ,...`).
    fn obj_list(&mut self, text: &str) -> R<Vec<usize>> {
        text.split(',').map(|r| self.objref(r)).collect()
    }

    // TRLC-LINKS: REQ-TC-939
    /// Parses a guard `budget OBJ` or `elapsed` clause at `opts[0]`, returning the number of
    /// tokens consumed (`Ok(None)` if `opts[0]` is another clause).
    fn guard_track(&mut self, opts: &[&str], track: &mut crate::desc::Track) -> R<Option<usize>> {
        let (next, step) = match opts {
            ["budget", obj, ..] => (crate::desc::Track::Budget(self.objref(obj)?), 2),
            ["elapsed", ..] => (crate::desc::Track::Elapsed, 1),
            _ => return Ok(None),
        };
        if *track != crate::desc::Track::None {
            return self.err(GUARD_USAGE);
        }
        *track = next;
        Ok(Some(step))
    }

    // TRLC-LINKS: REQ-TC-780, REQ-TC-939
    /// Parses one optional clause of a `guard` statement at `opts[0]`, returning the number
    /// of tokens consumed.
    fn guard_opt(&mut self, opts: &[&str], out: &mut GuardOpts) -> R<usize> {
        if let Some(step) = self.guard_track(opts, &mut out.track)? {
            return Ok(step);
        }
        match opts {
            ["keep", list, ..] => {
                out.keep = list.split(',').map(|v| self.use_(v)).collect::<R<_>>()?;
                Ok(2)
            }
            ["writes", list, ..] => {
                out.writes = Some(self.obj_list(list)?);
                Ok(2)
            }
            ["reads", list, ..] => {
                out.reads = Some(self.obj_list(list)?);
                Ok(2)
            }
            ["leave", obj, ..] if out.leave.is_none() => {
                out.leave = Some(self.objref(obj)?);
                Ok(2)
            }
            _ => self.err(GUARD_USAGE),
        }
    }

    // TRLC-LINKS: REQ-TC-780, REQ-TC-939
    fn guard(&mut self, w: &[&str]) -> R<()> {
        let (head, mut opts) = w.split_at(w.len().min(7));
        let (how, sym, cond, on) = match head {
            ["guard", how @ ("call" | "exit"), sym, "if", c, "on", on] => (how, sym, c, on),
            _ => return self.err(GUARD_USAGE),
        };
        let Some(cond) = guard_cond(cond) else {
            return self.err(GUARD_USAGE);
        };
        let on = self.use_(on)?;
        let mut parsed = GuardOpts::default();
        while !opts.is_empty() {
            let step = self.guard_opt(opts, &mut parsed)?;
            opts = &opts[step..];
        }
        self.d.stmts.push(Stmt::Guard {
            sym: sym.to_string(),
            cond,
            on,
            keep: parsed.keep,
            writes: parsed.writes,
            reads: parsed.reads,
            exit: *how == "exit",
            track: parsed.track,
            leave: parsed.leave,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-780
    /// `d.. = load ...` or `d.. = opc s..`.
    fn assign(&mut self, w: &[&str]) -> R<()> {
        let Some(eq) = w.iter().position(|x| *x == "=") else {
            return self.err(format!("unknown statement {}", w[0]));
        };
        let (dn, rhs) = (&w[..eq], &w[eq + 1..]);
        if rhs.is_empty() {
            return self.err("missing right-hand side");
        }
        if rhs[0] == "load" {
            return self.load(dn, &rhs[1..]);
        }
        if rhs[0] == "fdiv" {
            return self.fdiv(dn, &rhs[1..]);
        }
        let Some(opc) = Opc::parse(rhs[0]) else {
            return self.err(format!("unknown opcode {}", rhs[0]));
        };
        let (na, nr) = opc.arity();
        if rhs.len() != na + 1 || dn.len() != nr {
            return self.err(format!("{} takes {na} operands and {nr} results", rhs[0]));
        }
        let srcs = rhs[1..]
            .iter()
            .map(|s| self.use_(s))
            .collect::<R<Vec<_>>>()?;
        let dsts = dn.iter().map(|s| self.def(s)).collect::<R<Vec<_>>>()?;
        self.push(Stmt::Op { opc, dsts, srcs });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-789
    /// `q = fdiv a b two`: the division sequence of a compiler's fast division (RECIPS seed
    /// and two Newton-Raphson steps, PGR 11-41; `two` holds 2.0), as op statements on fresh
    /// values `q~s` .. `q~n2`.
    fn fdiv(&mut self, dn: &[&str], rest: &[&str]) -> R<()> {
        let ([q], [a, b, two]) = (dn, rest) else {
            return self.err("q = fdiv a b two");
        };
        let t = |s: &str| format!("{q}~{s}");
        let (s0, d1, n1, r1, d2, n2, r2) =
            (t("s"), t("d1"), t("n1"), t("r1"), t("d2"), t("n2"), t("r2"));
        let seq: [(&str, Opc, [&str; 2]); 8] = [
            (&s0, Opc::Recips, [b, b]),
            (&d1, Opc::FMul, [&s0, b]),
            (&n1, Opc::FMul, [&s0, a]),
            (&r1, Opc::FSub, [two, &d1]),
            (&d2, Opc::FMul, [&r1, &d1]),
            (&n2, Opc::FMul, [&r1, &n1]),
            (&r2, Opc::FSub, [two, &d2]),
            (q, Opc::FMul, [&r2, &n2]),
        ];
        for (d, opc, s) in seq {
            let srcs = s[..opc.arity().0]
                .iter()
                .map(|x| self.use_(x))
                .collect::<R<Vec<_>>>()?;
            let dsts = vec![self.def(d)?];
            self.push(Stmt::Op { opc, dsts, srcs });
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-780
    fn load(&mut self, dn: &[&str], rest: &[&str]) -> R<()> {
        if rest.get(1) == Some(&"idx") {
            return self.gather(dn, rest);
        }
        let bcast = match rest.get(1).copied() {
            None => false,
            Some("bcast") => true,
            Some(f) => return self.err(format!("unknown load flag {f}")),
        };
        if dn.len() != 1 || rest.is_empty() {
            return self.err("v = load OBJ [bcast]");
        }
        let obj = self.objref(rest[0])?;
        let dst = self.def(dn[0])?;
        self.push(Stmt::Load { dst, obj, bcast });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-819
    /// `v = load R@K idx i span N`.
    fn gather(&mut self, dn: &[&str], rest: &[&str]) -> R<()> {
        let form = "v = load R@K idx i span N";
        let [o, "idx", i, "span", n] = rest else {
            return self.err(form);
        };
        let span = n.parse::<u32>().ok().filter(|n| *n > 0);
        let (Some(span), [d]) = (span, dn) else {
            return self.err(form);
        };
        let obj = self.objref(o)?;
        let idx = self.use_(i)?;
        let dst = self.def(d)?;
        self.push(Stmt::Gather {
            dst,
            obj,
            idx,
            span,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-850
    /// `store R@K idx i span N v`.
    fn scatter(&mut self, w: &[&str]) -> R<()> {
        let form = "store R@K idx i span N v";
        let ["store", o, "idx", i, "span", n, v] = w else {
            return self.err(form);
        };
        let Some(span) = n.parse::<u32>().ok().filter(|n| *n > 0) else {
            return self.err(form);
        };
        let obj = self.objref(o)?;
        let idx = self.use_(i)?;
        let src = self.use_(v)?;
        self.push(Stmt::Scatter {
            src,
            obj,
            idx,
            span,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-780
    /// A new value (each value is defined once).
    fn def(&mut self, name: &str) -> R<usize> {
        if self.d.val(name).is_some() {
            return self.err(format!("value {name} defined twice"));
        }
        self.d.vals.push(name.to_string());
        Ok(self.d.vals.len() - 1)
    }

    // TRLC-LINKS: REQ-TC-780
    fn use_(&self, name: &str) -> R<usize> {
        match self.d.val(name) {
            Some(v) => Ok(v),
            None => self.err(format!("value {name} used before its definition")),
        }
    }

    // TRLC-LINKS: REQ-TC-780
    /// `REGION.NAME`, or `REGION@K` (fixed, stream and ring regions; declared on first use).
    fn objref(&mut self, s: &str) -> R<usize> {
        if let Some((rn, k)) = s.split_once('@') {
            return self.at_ref(rn, k);
        }
        let found = s.split_once('.').and_then(|(rn, on)| {
            let r = self.d.region(rn)?;
            self.d.obj(r, on)
        });
        match found {
            Some(o) => Ok(o),
            None => self.err(format!("unknown object {s}")),
        }
    }

    // TRLC-LINKS: REQ-TC-780
    fn at_ref(&mut self, rn: &str, k: &str) -> R<usize> {
        let (Some(region), Ok(at)) = (self.d.region(rn), k.parse::<u32>()) else {
            return self.err(format!("bad reference {rn}@{k}"));
        };
        if matches!(
            self.d.regions[region].kind,
            RegionKind::Table | RegionKind::Record | RegionKind::Scratch
        ) {
            return self.err(format!(
                "{rn}: offsets are the engine's in tables and records"
            ));
        }
        let name = format!("@{at}");
        if let Some(o) = self.d.obj(region, &name) {
            return Ok(o);
        }
        self.d.objs.push(Obj {
            region,
            name,
            at: Some(at),
            x: None,
            y: None,
            int: false,
        });
        Ok(self.d.objs.len() - 1)
    }
}

/// `key=value` and bare flag words of a declaration.
struct KeyVals<'a>(&'a [&'a str]);

impl<'a> KeyVals<'a> {
    // TRLC-LINKS: REQ-TC-780
    fn new(w: &'a [&'a str]) -> Self {
        KeyVals(w)
    }
    // TRLC-LINKS: REQ-TC-780
    fn get(&self, key: &str) -> Option<&'a str> {
        self.0
            .iter()
            .find_map(|w| w.strip_prefix(key)?.strip_prefix('='))
    }
    // TRLC-LINKS: REQ-TC-780
    fn int(&self, key: &str) -> Option<i64> {
        self.get(key)?.parse().ok()
    }
    // TRLC-LINKS: REQ-TC-780
    fn flag(&self, key: &str) -> bool {
        self.0.contains(&key)
    }
}

// TRLC-LINKS: REQ-TC-780
/// The `.ksd` text of a description (parses back to an equal description).
pub fn print(d: &Desc) -> String {
    let mut out = format!("kernel {}\nlanes {}\n", d.name, d.lanes);
    if let Some(s) = &d.setup {
        out += &format!("setup {s}\n");
    }
    for r in &d.regions {
        out += &format!("region {} {}\n", r.name, region_text(r));
    }
    for o in d.objs.iter().filter(|o| !o.name.starts_with('@')) {
        out += &obj_text(d, o);
    }
    for p in &d.pins {
        out += &format!("pin {} r{} {}\n", d.vals[p.val], p.reg, p.init);
    }
    for s in &d.once {
        out += &format!("once {}\n", stmt_text(d, s));
    }
    for s in &d.stmts {
        out += &stmt_text(d, s);
        out.push('\n');
    }
    out
}

// TRLC-LINKS: REQ-TC-780
fn region_text(r: &Region) -> String {
    let bus = match r.bus {
        Bus::Dm => "dm",
        Bus::Pm => "pm",
        Bus::Any => "any",
    };
    format!("{} bus={bus}", kind_text(r.kind))
}

// TRLC-LINKS: REQ-TC-780
/// The text of a region kind (with its step, length and `circ`).
fn kind_text(k: RegionKind) -> String {
    match k {
        RegionKind::Table => "table".to_string(),
        RegionKind::Record => "record".to_string(),
        RegionKind::Scratch => "scratch".to_string(),
        RegionKind::Fixed => "fixed".to_string(),
        RegionKind::Stream { step, circ } => {
            format!("stream step={step}{}", if circ { " circ" } else { "" })
        }
        RegionKind::Ring { len, step } => format!("ring len={len} step={step}"),
    }
}

// TRLC-LINKS: REQ-TC-780
fn obj_text(d: &Desc, o: &Obj) -> String {
    let mut s = format!("obj {}.{}", d.regions[o.region].name, o.name);
    if let Some(a) = o.at {
        s += &format!(" at={a}");
    }
    for (k, v) in [("x", &o.x), ("y", &o.y)] {
        if let Some(v) = v {
            s += &format!(" {k}={v}");
        }
    }
    if o.int {
        s += " int";
    }
    s + "\n"
}

// TRLC-LINKS: REQ-TC-780
fn obj_ref(d: &Desc, obj: usize) -> String {
    let o = &d.objs[obj];
    let r = &d.regions[o.region].name;
    match o.name.strip_prefix('@') {
        Some(k) => format!("{r}@{k}"),
        None => format!("{r}.{}", o.name),
    }
}

// TRLC-LINKS: REQ-TC-819, REQ-TC-850
/// The text of a gather or scatter.
fn indexed_text(d: &Desc, s: &Stmt) -> String {
    let v = |i: usize| d.vals[i].clone();
    match *s {
        Stmt::Gather {
            dst,
            obj,
            idx,
            span,
        } => format!(
            "{} = load {} idx {} span {span}",
            v(dst),
            obj_ref(d, obj),
            v(idx)
        ),
        Stmt::Scatter {
            src,
            obj,
            idx,
            span,
        } => format!(
            "store {} idx {} span {span} {}",
            obj_ref(d, obj),
            v(idx),
            v(src)
        ),
        _ => String::new(),
    }
}

// TRLC-LINKS: REQ-TC-780
fn stmt_text(d: &Desc, s: &Stmt) -> String {
    let v = |i: &usize| d.vals[*i].clone();
    match s {
        Stmt::Load { dst, obj, bcast } => format!(
            "{} = load {}{}",
            v(dst),
            obj_ref(d, *obj),
            if *bcast { " bcast" } else { "" }
        ),
        Stmt::Gather { .. } | Stmt::Scatter { .. } => indexed_text(d, s),
        Stmt::Store {
            src,
            obj,
            swap,
            junk_y,
            keep_x,
            lane,
        } => {
            let flags = [
                (*swap, " swap"),
                (*junk_y, " junky"),
                (*keep_x, " keepx"),
                (*lane == Some(0), " lane=x"),
                (*lane == Some(1), " lane=y"),
            ];
            let f: String = flags.iter().filter(|f| f.0).map(|f| f.1).collect();
            format!("store {} {}{f}", obj_ref(d, *obj), v(src))
        }
        Stmt::Op { opc, dsts, srcs } => {
            let dn: Vec<String> = dsts.iter().map(v).collect();
            let sn: Vec<String> = srcs.iter().map(v).collect();
            format!("{} = {} {}", dn.join(" "), opc.name(), sn.join(" "))
        }
        Stmt::Guard { .. } => guard_text(d, s),
    }
}

/// Usage string for `guard` syntax errors.
const GUARD_USAGE: &str =
    "guard call|exit SYM if le|lt|eq|ne on v [keep a,b] [writes OBJ,OBJ] [reads OBJ,OBJ] [budget OBJ | elapsed] [leave OBJ]";

/// Optional clauses parsed on a `guard` statement.
#[derive(Default)]
struct GuardOpts {
    keep: Vec<usize>,
    writes: Option<Vec<usize>>,
    reads: Option<Vec<usize>>,
    track: crate::desc::Track,
    leave: Option<usize>,
}

// TRLC-LINKS: REQ-TC-780
/// Text name of guard condition `cond`.
fn cond_text(cond: Cond) -> &'static str {
    match cond {
        Cond::Le => "le",
        Cond::Lt => "lt",
        Cond::Eq => "eq",
        Cond::Ne => "ne",
    }
}

// TRLC-LINKS: REQ-TC-939
/// Optional trailing `elapsed` or `budget OBJ` clause text of a guard.
fn track_text(d: &Desc, track: crate::desc::Track) -> String {
    match track {
        crate::desc::Track::None => String::new(),
        crate::desc::Track::Elapsed => " elapsed".into(),
        crate::desc::Track::Budget(o) => format!(" budget {}", obj_ref(d, o)),
    }
}

// TRLC-LINKS: REQ-TC-780, REQ-TC-939
fn guard_text(d: &Desc, s: &Stmt) -> String {
    let Stmt::Guard {
        sym,
        cond,
        on,
        keep,
        writes,
        reads,
        exit,
        track,
        leave,
    } = s
    else {
        return String::new();
    };
    let how = if *exit { "exit" } else { "call" };
    let mut t = format!(
        "guard {how} {sym} if {} on {}",
        cond_text(*cond),
        d.vals[*on]
    );
    if !keep.is_empty() {
        let k: Vec<&str> = keep.iter().map(|i| d.vals[*i].as_str()).collect();
        t += &format!(" keep {}", k.join(","));
    }
    t += &objs_text(d, " writes", writes.as_deref());
    t += &objs_text(d, " reads", reads.as_deref());
    t += &track_text(d, *track);
    if let Some(o) = leave {
        t += &format!(" leave {}", obj_ref(d, *o));
    }
    t
}

// TRLC-LINKS: REQ-TC-780, REQ-TC-858
/// ` KEY OBJ,OBJ` for a guard's object list (`None`: nothing).
fn objs_text(d: &Desc, key: &str, objs: Option<&[usize]>) -> String {
    objs.map_or(String::new(), |os| {
        let o: Vec<String> = os.iter().map(|o| obj_ref(d, *o)).collect();
        format!("{key} {}", o.join(","))
    })
}
