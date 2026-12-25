// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Random initializers (C11 6.7.9) against the host C compiler: objects of random structure,
//! union and array types, static and automatic, with nested braces, left-out braces,
//! designators (also ones that go back over what was given before), strings shorter than their
//! arrays, bit-fields and whole structures as initializers. Every member is read back.
//!
//! The members of a union have the same size and no padding on either machine, so each of them
//! may be read whichever was initialised.
//!
//! Left out: a designator into a structure that the same list initialised with an expression.
//! GCC zeroes the rest of the structure, which defect report 413 calls the unintended answer.

#[path = "meeting/rng.rs"]
mod rng;
mod vs_host;

use rng::Rng;
use vs_host::Kernel;

/// A type of the generated programs.
#[derive(Clone)]
enum Ty {
    /// `int`, `unsigned` or `float`.
    Plain(&'static str),
    Long,
    /// A bit-field (a member only): signedness and width.
    Bits(bool, u32),
    /// `char` or `wchar_t` array.
    Text(&'static str, usize),
    Array(Box<Ty>, usize),
    Struct(String, Vec<Ty>),
    Union(String, Vec<Ty>),
}

impl Ty {
    /// The declaration of `name` with this type.
    fn declare(&self, name: &str) -> String {
        match self {
            Ty::Plain(t) => format!("{t} {name}"),
            Ty::Long => format!("long long {name}"),
            Ty::Bits(signed, w) => {
                let kind = ["unsigned", "signed"][usize::from(*signed)];
                format!("{kind} {name} : {w}")
            }
            Ty::Text(t, n) => format!("{t} {name}[{n}]"),
            Ty::Array(of, n) => of.declare(&format!("{name}[{n}]")),
            Ty::Struct(tag, _) => format!("struct {tag} {name}"),
            Ty::Union(tag, _) => format!("union {tag} {name}"),
        }
    }

    /// A constant for a scalar of this type, made from the number `small`.
    fn number(&self, small: u64) -> String {
        match self {
            Ty::Bits(true, w) => (small as i64 % (1 << (w - 1))).to_string(),
            Ty::Bits(false, w) => (small as i64 % (1 << w)).to_string(),
            Ty::Long => format!("{}LL", small * 0x1_0000_0003),
            Ty::Plain("int") => format!("{}", small as i64 - 50),
            _ => small.to_string(),
        }
    }

    /// The sub-objects with what selects each.
    fn parts(&self) -> Vec<(String, Ty)> {
        let of = |t: &Ty, n: usize| (0..n).map(|i| (format!("[{i}]"), t.clone())).collect();
        match self {
            Ty::Text(t, n) => of(&Ty::Plain(t), *n),
            Ty::Array(t, n) => of(t, *n),
            Ty::Struct(_, m) | Ty::Union(_, m) => {
                let named = m.iter().enumerate();
                named.map(|(i, t)| (format!(".m{i}"), t.clone())).collect()
            }
            _ => Vec::new(),
        }
    }

    /// The selectors of every scalar inside; of a union all members, or the first (`one`).
    fn scalars(&self, one: bool) -> Vec<(String, Ty)> {
        let mut parts = self.parts();
        if parts.is_empty() {
            return vec![(String::new(), self.clone())];
        }
        if one && matches!(self, Ty::Union(..)) {
            parts.truncate(1);
        }
        let inside = |(p, t): (String, Ty)| {
            let deeper = t.scalars(one).into_iter();
            deeper.map(move |(q, s)| (format!("{p}{q}"), s))
        };
        parts.into_iter().flat_map(inside).collect()
    }
}

/// The program being made.
struct Gen {
    rng: Rng,
    /// The definitions of the structures and unions.
    types: String,
    tags: usize,
    /// The structures an automatic object may be initialised with: type and expression.
    whole: Vec<(Ty, String)>,
    /// How often one of them was used.
    copies: usize,
    /// Automatic objects: initializers need not be constant.
    automatic: bool,
}

impl Gen {
    fn tag(&mut self) -> String {
        self.tags += 1;
        format!("t{}", self.tags)
    }

    /// Defines the structure or union and returns its tag.
    fn define(&mut self, kind: &str, members: &[Ty]) -> String {
        let tag = self.tag();
        let list = members.iter().enumerate();
        let list: Vec<String> = list.map(|(i, t)| t.declare(&format!("m{i}"))).collect();
        self.types += &format!("{kind} {tag} {{ {}; }};\n", list.join("; "));
        tag
    }

    /// A type; `depth` levels of aggregates at most.
    fn ty(&mut self, depth: u32) -> Ty {
        let kinds = if depth == 0 { 5 } else { 12 };
        match self.rng.below(kinds) {
            k @ 0..=5 => self.simple(k),
            6 | 7 => {
                let n = self.rng.below(3) as usize + 1;
                Ty::Array(Box::new(self.ty(depth - 1)), n)
            }
            8..=10 => self.structure(depth - 1),
            _ => self.union(),
        }
    }

    /// A type without an aggregate in it, of kind `k`.
    fn simple(&mut self, k: u64) -> Ty {
        match k {
            0 | 1 => Ty::Plain("int"),
            2 => Ty::Plain(self.rng.pick(&["unsigned", "float", "int"])),
            3 => Ty::Long,
            _ => self.text(),
        }
    }

    fn text(&mut self) -> Ty {
        let t = self.rng.pick(&["char", "char", "__WCHAR_TYPE__"]);
        Ty::Text(t, self.rng.below(5) as usize + 1)
    }

    fn structure(&mut self, depth: u32) -> Ty {
        if self.automatic && !self.whole.is_empty() && self.rng.below(3) > 0 {
            let k = self.rng.below(self.whole.len() as u64) as usize;
            return self.whole[k].0.clone();
        }
        let n = self.rng.below(4) + 1;
        let members: Vec<Ty> = (0..n).map(|_| self.member(depth)).collect();
        Ty::Struct(self.define("struct", &members), members)
    }

    /// A member of a structure: one in three is a bit-field.
    fn member(&mut self, depth: u32) -> Ty {
        if self.rng.once_in(3) {
            let width = self.rng.below(32) as u32 + 1;
            return Ty::Bits(self.rng.once_in(2), width);
        }
        self.ty(depth)
    }

    /// A union of 32-bit words: every member has two or four.
    fn union(&mut self) -> Ty {
        let words = 2 * (self.rng.below(2) as usize + 1);
        let n = self.rng.below(2) + 2;
        let members: Vec<Ty> = (0..n).map(|_| self.union_member(words)).collect();
        Ty::Union(self.define("union", &members), members)
    }

    fn union_member(&mut self, words: usize) -> Ty {
        let int = || Box::new(Ty::Plain("int"));
        match self.rng.below(3) {
            0 => Ty::Array(int(), words),
            1 if words == 2 => Ty::Long,
            1 => Ty::Array(Box::new(Ty::Long), 2),
            _ => {
                let half = Ty::Array(int(), words / 2);
                let mut members = vec![Ty::Plain("int"); words / 2];
                members.insert(self.rng.below(2) as usize, half);
                Ty::Struct(self.define("struct", &members), members)
            }
        }
    }

    /// An initializer for a scalar of type `t`.
    fn value(&mut self, t: &Ty) -> String {
        let v = t.number(self.rng.below(100) + 1);
        if self.automatic && self.rng.once_in(3) {
            return format!("{v} + nought");
        }
        if self.rng.once_in(12) {
            return format!("{{{v}}}");
        }
        v
    }

    /// A string of at most `n` characters (without its zero if it has `n`).
    fn string(&mut self, t: &str, n: usize) -> String {
        let len = self.rng.below(n as u64 + 1) as usize;
        let prefix = if t == "char" { "" } else { "L" };
        let s = format!("{prefix}\"{}\"", &"qwertyu"[..len]);
        if self.rng.once_in(4) {
            return format!("{{{s}}}");
        }
        s
    }

    /// An initializer for a sub-object of type `t`, in one of the forms C has for it.
    fn part(&mut self, t: &Ty) -> String {
        if t.parts().is_empty() {
            return self.value(t);
        }
        if let (Ty::Text(c, n), true) = (t, self.rng.below(4) > 0) {
            return self.string(c, *n);
        }
        if let (Some(e), true) = (self.same_type(t), self.rng.once_in(2)) {
            self.copies += 1;
            return e;
        }
        if self.rng.once_in(3) {
            // Without braces of its own: a value for every scalar.
            let all = t.scalars(true);
            let values: Vec<String> = all.iter().map(|(_, s)| self.bare(s)).collect();
            return values.join(", ");
        }
        self.list(t)
    }

    /// An object of structure type `t` that an automatic object may be initialised with.
    fn same_type(&self, t: &Ty) -> Option<String> {
        let Ty::Struct(tag, _) = t else { return None };
        let mut known = self.whole.iter().filter(|_| self.automatic);
        let same = known.find(|(w, _)| matches!(w, Ty::Struct(other, _) if other == tag));
        same.map(|(_, e)| e.clone())
    }

    /// A scalar's value without braces.
    fn bare(&mut self, t: &Ty) -> String {
        let v = self.value(t);
        v.trim_matches(['{', '}']).to_string()
    }

    /// A brace list for an object of aggregate type `t`.
    fn list(&mut self, t: &Ty) -> String {
        let parts = t.parts();
        let union = matches!(t, Ty::Union(..));
        let mut entries = Vec::new();
        let mut at = 0;
        let copies = self.copies;
        for _ in 0..self.rng.below(parts.len() as u64 + 2) + 1 {
            let named = at >= parts.len() || (union && !entries.is_empty());
            let (entry, next) = if named || self.rng.once_in(3) {
                self.designated(t, &parts, self.copies == copies)
            } else {
                (self.part(&parts[at].1), at + 1)
            };
            entries.push(entry);
            at = next;
        }
        format!("{{{}}}", entries.join(", "))
    }

    /// An entry with a designator, and the index of the part after it: for one of `parts`, the
    /// parts of `t`, or (`deep`) for a scalar inside one.
    fn designated(&mut self, t: &Ty, parts: &[(String, Ty)], deep: bool) -> (String, usize) {
        if deep && self.rng.once_in(3) {
            return (self.deep(t), parts.len());
        }
        let at = self.rng.below(parts.len() as u64) as usize;
        let value = self.part(&parts[at].1);
        (format!("{} = {value}", parts[at].0), at + 1)
    }

    /// A designator of a scalar deep inside `t`, and values for some of the scalars after it.
    fn deep(&mut self, t: &Ty) -> String {
        let all = t.scalars(true);
        let from = self.rng.below(all.len() as u64) as usize;
        let more = self.rng.below(4) as usize;
        let run = all.iter().skip(from).take(more + 1);
        let values: Vec<String> = run.map(|(_, s)| self.bare(s)).collect();
        format!("{} = {}", all[from].0, values.join(", "))
    }
}

/// The statements that write every scalar of object `name` to `out`, and the words' names.
fn read_back(name: &str, t: &Ty) -> (String, Vec<String>) {
    let (mut code, mut words) = (String::new(), Vec::new());
    for (path, s) in t.scalars(false) {
        let e = format!("{name}{path}");
        code += &format!("    *o++ = (unsigned)({e});\n");
        words.push(e.clone());
        if matches!(s, Ty::Long) {
            code += &format!("    *o++ = (unsigned)({e} >> 32);\n");
            words.push(format!("{e} >> 32"));
        }
    }
    (code, words)
}

impl Gen {
    /// The type of an object: any aggregate.
    fn aggregate(&mut self) -> Ty {
        loop {
            let t = self.ty(3);
            if !t.parts().is_empty() {
                return t;
            }
        }
    }

    /// Object `name` with its types, its definition and the function that reads it back.
    fn object(&mut self, name: &str) -> (String, Vec<String>) {
        let t = self.aggregate();
        let init = match &t {
            Ty::Text(c, n) if self.rng.once_in(2) => self.string(c, *n),
            _ => self.list(&t),
        };
        let object = format!("{} = {init};\n", t.declare(name));
        let (code, words) = read_back(name, &t);
        let types = std::mem::take(&mut self.types);
        let head = format!("__attribute__((noinline)) unsigned *read_{name}(unsigned *o) {{\n");
        let text = if self.automatic {
            format!("{types}{head}    {object}{code}    return o;\n}}\n")
        } else {
            self.remember(name, &t);
            format!("{types}{object}{head}{code}    return o;\n}}\n")
        };
        (text, words)
    }

    /// Later automatic objects may have the structures of static object `name` in them.
    fn remember(&mut self, name: &str, t: &Ty) {
        let mut all = t.parts();
        all.push((String::new(), t.clone()));
        let structures = all.into_iter().filter(|(_, s)| matches!(s, Ty::Struct(..)));
        let named = structures.map(|(path, s)| (s, format!("{name}{path}")));
        self.whole.extend(named);
    }
}

/// The program of `seed`: four static objects and four automatic ones.
fn kernel(seed: u64) -> Kernel {
    let mut g = Gen {
        rng: Rng::new(seed),
        types: String::new(),
        tags: 0,
        whole: Vec::new(),
        copies: 0,
        automatic: false,
    };
    let (mut head, mut calls, mut words) = (String::new(), String::new(), Vec::new());
    for k in 0..8 {
        g.automatic = k >= 4;
        let name = format!("x{k}");
        let (text, w) = g.object(&name);
        head += &text;
        calls += &format!("    dirty(); o = read_{name}(o);\n");
        words.extend(w);
    }
    let src = format!(
        "unsigned out[{}];\nvolatile int nought;\n\
         __attribute__((noinline)) void dirty(void) {{\n\
         \x20   volatile int a[200]; for (int i = 0; i < 200; i++) a[i] = 0x5a5a5a5a;\n}}\n\
         {head}void bench_init(void) {{}}\n\
         void bench_run(void) {{\n    unsigned *o = out;\n{calls}}}\n",
        words.len()
    );
    Kernel { src, words }
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-071
#[test]
fn initializers_match_the_host() {
    vs_host::check(3, kernel);
}
