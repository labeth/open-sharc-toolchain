// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Random expressions against the host C compiler: integer promotions (C11 6.3.1.1), the usual
//! arithmetic conversions (6.3.1.8), bit-fields as operands, and constant folding. Every
//! expression is computed at run time from volatile objects, once more from constants in the
//! function, and as the initializer of a static object; the three and the host must agree.
//!
//! An expression whose value C leaves undefined has no oracle: the generator computes each one
//! itself and leaves those out. `char`, `short` and `long` are left out because their ranges
//! differ between the two machines.

#[path = "meeting/rng.rs"]
mod rng;
mod vs_host;

use rng::Rng;
use vs_host::Kernel;

/// The type of an expression after promotion.
#[derive(Clone, Copy, PartialEq, PartialOrd, Debug)]
enum Ty {
    Int,
    Unsigned,
    Long,
    UnsignedLong,
    Float,
}

impl Ty {
    fn name(self) -> &'static str {
        match self {
            Ty::Int => "int",
            Ty::Unsigned => "unsigned",
            Ty::Long => "long long",
            Ty::UnsignedLong => "unsigned long long",
            Ty::Float => "float",
        }
    }

    fn signed(self) -> bool {
        matches!(self, Ty::Int | Ty::Long)
    }

    fn width(self) -> u32 {
        if matches!(self, Ty::Long | Ty::UnsignedLong) {
            64
        } else {
            32
        }
    }

    /// `v` reduced to this integer type.
    fn wrap(self, v: i128) -> i128 {
        match self {
            Ty::Int => v as i32 as i128,
            Ty::Unsigned => v as u32 as i128,
            Ty::Long => v as i64 as i128,
            _ => v as u64 as i128,
        }
    }

    /// `v` as this type's result of an operation: `None` for a signed overflow.
    fn result(self, v: i128) -> Option<Val> {
        let r = self.wrap(v);
        (!self.signed() || r == v).then_some(Val::Whole(r))
    }
}

/// A value.
#[derive(Clone, Copy, Debug)]
enum Val {
    Whole(i128),
    Real(f32),
}

impl Val {
    fn truth(self) -> bool {
        match self {
            Val::Whole(v) => v != 0,
            Val::Real(x) => x != 0.0,
        }
    }

    /// Converted to `t`, or `None` where that is undefined.
    fn to(self, t: Ty) -> Option<Val> {
        match (self, t) {
            (Val::Whole(v), Ty::Float) => Some(Val::Real(v as f32)),
            (Val::Whole(v), _) => Some(Val::Whole(t.wrap(v))),
            (Val::Real(x), Ty::Float) => usual(x),
            (Val::Real(x), _) => {
                let v = x as i128;
                (t.wrap(v) == v).then_some(Val::Whole(v))
            }
        }
    }
}

/// A float that is not a subnormal, an infinity or a NaN.
fn usual(x: f32) -> Option<Val> {
    (x == 0.0 || x.is_normal()).then_some(Val::Real(x))
}

/// An expression: its text from the volatile objects and from constants, its type and value.
#[derive(Clone)]
struct Ex {
    run: String,
    fixed: String,
    ty: Ty,
    val: Val,
}

/// The program being made: its random numbers and its objects.
struct Gen {
    rng: Rng,
    objects: String,
    fields: String,
    values: String,
    count: usize,
}

/// `a / b` or `a % b` for integers of type `t`: the quotient must be representable for `%` as
/// well (6.5.5p6).
fn divided(op: &str, t: Ty, (a, b): (i128, i128)) -> Option<Val> {
    let quotient = t.result(a.checked_div(b)?)?;
    if op == "/" {
        return Some(quotient);
    }
    t.result(a % b)
}

/// `a op b` for integers of type `t`.
fn whole_arith(op: &str, t: Ty, (a, b): (i128, i128)) -> Option<Val> {
    if let "/" | "%" = op {
        return divided(op, t, (a, b));
    }
    t.result(match op {
        "+" => a + b,
        "-" => a - b,
        "*" => a.checked_mul(b)?,
        "&" => a & b,
        "|" => a | b,
        _ => a ^ b,
    })
}

/// `+`, `-`, `*` and `/` on floats.
fn real_arith(op: &str, (a, b): (f32, f32)) -> Option<Val> {
    match op {
        "+" => usual(a + b),
        "-" => usual(a - b),
        "*" => usual(a * b),
        "/" if b != 0.0 => usual(a / b),
        _ => None,
    }
}

/// A comparison of two values of the same type.
fn compared<T: PartialOrd>(op: &str, a: T, b: T) -> Val {
    Val::Whole(match op {
        "<" => a < b,
        "<=" => a <= b,
        ">" => a > b,
        ">=" => a >= b,
        "==" => a == b,
        _ => a != b,
    } as i128)
}

/// `a << b` or `a >> b` in type `t`.
fn shifted(op: &str, t: Ty, (a, b): (i128, i128)) -> Option<Val> {
    if !(0..t.width() as i128).contains(&b) {
        return None;
    }
    if op == ">>" {
        return t.result(a >> b);
    }
    if t.signed() {
        return (a >= 0).then(|| t.result(a << b))?;
    }
    Some(Val::Whole(t.wrap(a << b)))
}

const ARITH: [&str; 8] = ["+", "-", "*", "/", "%", "&", "|", "^"];
const COMPARE: [&str; 6] = ["<", "<=", ">", ">=", "==", "!="];

/// `a && b` or `a || b`.
fn joined(op: &str, a: bool, b: bool) -> Val {
    let both = if op == "&&" { a && b } else { a || b };
    Val::Whole(both as i128)
}

/// Type and value of `a op b`.
fn binary(op: &str, a: &Ex, b: &Ex) -> Option<(Ty, Val)> {
    if let ("<<" | ">>", Val::Whole(x), Val::Whole(n)) = (op, a.val, b.val) {
        return Some((a.ty, shifted(op, a.ty, (x, n))?));
    }
    if let "&&" | "||" = op {
        return Some((Ty::Int, joined(op, a.val.truth(), b.val.truth())));
    }
    let t = if a.ty > b.ty { a.ty } else { b.ty };
    let (x, y) = (a.val.to(t)?, b.val.to(t)?);
    if COMPARE.contains(&op) {
        return Some((Ty::Int, comparison(op, x, y)?));
    }
    let result = match (x, y) {
        (Val::Whole(x), Val::Whole(y)) => whole_arith(op, t, (x, y)),
        (Val::Real(x), Val::Real(y)) => real_arith(op, (x, y)),
        _ => None,
    };
    Some((t, result?))
}

/// The comparison `op` of two values, of which both or none are floats.
fn comparison(op: &str, a: Val, b: Val) -> Option<Val> {
    match (a, b) {
        (Val::Whole(x), Val::Whole(y)) => Some(compared(op, x, y)),
        (Val::Real(x), Val::Real(y)) => Some(compared(op, x, y)),
        _ => None,
    }
}

/// `v` as a constant of type `t`.
fn literal(t: Ty, v: i128) -> String {
    match t {
        Ty::Int => format!("(int){v}LL"),
        Ty::Unsigned => format!("{v}u"),
        Ty::Long if v == i64::MIN as i128 => format!("({}LL - 1)", v + 1),
        Ty::Long => format!("({v}LL)"),
        _ => format!("{v}ull"),
    }
}

impl Gen {
    /// An integer of type `t`, often one near an end of its range or a power of two.
    fn number(&mut self, t: Ty) -> i128 {
        let small = self.rng.below(17) as i128 - 8;
        let power = 1i128 << self.rng.below(t.width() as u64);
        t.wrap(match self.rng.below(6) {
            0 | 1 => small,
            2 => power + small,
            3 => -power,
            4 => (1i128 << (t.width() - 1)) + small,
            _ => (self.rng.below(1 << 40) as i128) * (self.rng.below(1 << 30) as i128),
        })
    }

    /// A volatile object or a bit-field, with the constant that has its promoted value.
    fn leaf(&mut self) -> Ex {
        let k = self.count;
        self.count += 1;
        match self.rng.below(12) {
            0..=2 => self.field(k),
            3 => {
                let v = self.rng.below(2) as i128;
                self.objects += &format!("volatile _Bool v{k} = {v};\n");
                self.object(k, (Ty::Int, Val::Whole(v)), format!("((_Bool){v})"))
            }
            4 => {
                let x = (self.rng.below(4001) as f32 - 2000.0) / 16.0;
                self.objects += &format!("volatile float v{k} = {x:?}f;\n");
                self.object(k, (Ty::Float, Val::Real(x)), format!("({x:?}f)"))
            }
            n => {
                let t = [Ty::Int, Ty::Unsigned, Ty::Long, Ty::UnsignedLong][n as usize % 4];
                let v = self.number(t);
                let c = literal(t, v);
                self.objects += &format!("volatile {} v{k} = {c};\n", t.name());
                self.object(k, (t, Val::Whole(v)), c)
            }
        }
    }

    fn object(&self, k: usize, (ty, val): (Ty, Val), fixed: String) -> Ex {
        let run = format!("v{k}");
        Ex {
            run,
            fixed,
            ty,
            val,
        }
    }

    /// A bit-field of random type and width: narrower than `int` it promotes to `int`
    /// whatever its signedness (6.3.1.1p2).
    fn field(&mut self, k: usize) -> Ex {
        let width = self.rng.below(32) as u32 + 1;
        let signed = self.rng.once_in(2);
        let raw = self.number(Ty::Unsigned) & ((1i128 << width) - 1);
        let negative = signed && raw >> (width - 1) == 1;
        let v = if negative {
            raw - (1i128 << width)
        } else {
            raw
        };
        let kind = if signed { "signed" } else { "unsigned" };
        self.fields += &format!("    {kind} b{k} : {width};\n");
        self.values += &format!("    s.b{k} = {};\n", literal(Ty::Long, v));
        let ty = if width == 32 && !signed {
            Ty::Unsigned
        } else {
            Ty::Int
        };
        Ex {
            run: format!("s.b{k}"),
            fixed: literal(ty, v),
            ty,
            val: Val::Whole(v),
        }
    }

    /// A defined expression of at most `depth` operators in a row.
    fn expr(&mut self, depth: u32) -> Ex {
        if depth == 0 || self.rng.once_in(6) {
            return self.leaf();
        }
        let made = (0..20).find_map(|_| self.operation(depth - 1));
        made.unwrap_or_else(|| self.leaf())
    }

    /// An operation on expressions of `depth`, unless the one that was tried is not defined.
    fn operation(&mut self, depth: u32) -> Option<Ex> {
        match self.rng.below(10) {
            0 => self.unary(depth),
            1 => self.cast(depth),
            2 => self.choice(depth),
            _ => self.two(depth),
        }
    }

    fn unary(&mut self, depth: u32) -> Option<Ex> {
        let a = self.expr(depth);
        let op = self.rng.pick(&["-", "~", "!", "+"]);
        let (ty, val) = match (op, a.val) {
            ("!", v) => (Ty::Int, Val::Whole(!v.truth() as i128)),
            ("+", v) => (a.ty, v),
            ("-", Val::Real(x)) => (a.ty, Val::Real(-x)),
            ("-", Val::Whole(v)) => (a.ty, a.ty.result(-v)?),
            (_, Val::Whole(v)) => (a.ty, Val::Whole(a.ty.wrap(!v))),
            _ => return None,
        };
        let text = |s: &str| format!("({op}{s})");
        let (run, fixed) = (text(&a.run), text(&a.fixed));
        Some(Ex {
            run,
            fixed,
            ty,
            val,
        })
    }

    fn cast(&mut self, depth: u32) -> Option<Ex> {
        let a = self.expr(depth);
        let all = [Ty::Int, Ty::Unsigned, Ty::Long, Ty::UnsignedLong, Ty::Float];
        let ty = all[self.rng.below(5) as usize];
        let val = a.val.to(ty)?;
        let text = |s: &str| format!("(({}){s})", ty.name());
        let (run, fixed) = (text(&a.run), text(&a.fixed));
        Some(Ex {
            run,
            fixed,
            ty,
            val,
        })
    }

    fn choice(&mut self, depth: u32) -> Option<Ex> {
        let (c, a, b) = (self.expr(depth), self.expr(depth), self.expr(depth));
        let ty = if a.ty > b.ty { a.ty } else { b.ty };
        let val = if c.val.truth() { a.val } else { b.val }.to(ty)?;
        let text = |c: &str, a: &str, b: &str| format!("({c} ? {a} : {b})");
        let run = text(&c.run, &a.run, &b.run);
        let fixed = text(&c.fixed, &a.fixed, &b.fixed);
        Some(Ex {
            run,
            fixed,
            ty,
            val,
        })
    }

    fn two(&mut self, depth: u32) -> Option<Ex> {
        let (a, b) = (self.expr(depth), self.expr(depth));
        let op = match self.rng.below(8) {
            0 => self.rng.pick(&["<<", ">>"]),
            1 | 2 => self.rng.pick(&COMPARE),
            3 => self.rng.pick(&["&&", "||"]),
            _ => self.rng.pick(&ARITH),
        };
        let (ty, val) = binary(op, &a, &b)?;
        let text = |a: &str, b: &str| format!("({a} {op} {b})");
        let run = text(&a.run, &b.run);
        let fixed = text(&a.fixed, &b.fixed);
        Some(Ex {
            run,
            fixed,
            ty,
            val,
        })
    }
}

/// The two words of a value of type `t` as the program writes them.
fn bits(t: Ty, v: Val) -> [u32; 2] {
    match v {
        Val::Real(x) => [x.to_bits(), 0],
        Val::Whole(v) if t.width() == 64 => [v as u32, (v >> 32) as u32],
        Val::Whole(v) => [v as u32, 0],
    }
}

/// The statements writing `e`, of type `t`, to two words of `out`.
fn write_words(t: Ty, e: &str) -> String {
    let name = t.name();
    format!("    {{ union {{ {name} v; unsigned w[2]; }} u = {{0}}; u.w[1] = 0; u.v = {e}; *o++ = u.w[0]; *o++ = u.w[1]; }}\n")
}

/// The program of `seed`: twelve expressions, each written five ways.
fn kernel(seed: u64) -> Kernel {
    let mut g = Gen {
        rng: Rng::new(seed),
        objects: String::new(),
        fields: String::new(),
        values: String::new(),
        count: 0,
    };
    let (mut code, mut statics, mut words) = (String::new(), String::new(), Vec::new());
    for k in 0..12 {
        let e = g.expr(4);
        let [lo, hi] = bits(e.ty, e.val);
        statics += &format!("{} c{k} = {};\n", e.ty.name(), e.fixed);
        let fixed = [e.fixed.clone(), format!("c{k}")];
        for (how, text) in [
            ("run time", &e.run),
            ("constant", &fixed[0]),
            ("static", &fixed[1]),
        ] {
            code += &write_words(e.ty, text);
            words.push(format!("{k} {how} low (expected {lo:#x})"));
            words.push(format!("{k} {how} high (expected {hi:#x})"));
        }
        code += &format!(
            "    *o++ = _Generic(+({}), int: 1, unsigned: 2, long long: 3, \
             unsigned long long: 4, float: 5, default: 6);\n",
            e.run
        );
        words.push(format!("{k} type of {}", e.run));
        code += &format!("    if ({}) *o++ = 1; else *o++ = 2;\n", e.run);
        words.push(format!("{k} as a condition"));
    }
    let src = format!(
        "unsigned out[{}];\n{}volatile struct {{\n    int first : 3;\n{}}} s;\n{statics}\
         void bench_init(void) {{\n{}}}\n\
         void bench_run(void) {{\n    unsigned *o = out;\n{code}}}\n",
        words.len(),
        g.objects,
        g.fields,
        g.values,
    );
    Kernel { src, words }
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-071
#[test]
fn expressions_match_the_host() {
    vs_host::check(3, kernel);
}
