// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Bit-field assignment values against the host C compiler: for `int`, `unsigned`, `long long`
//! and `unsigned long long` bit-fields of widths 1, 3, 5, 31 and 32, every compound assignment
//! operator and the four increments and decrements, the value of the expression, the field
//! afterwards and the signedness of the expression's promoted type, compiled by sharc-cc and run
//! in the simulator, must equal the x86 build's (`cc`, crates/sharc-bench/src/host.rs) word for
//! word.
//!
//! C11 6.5.16p3: the value of an assignment expression is that of the left operand after the
//! assignment, so a bit-field's value is reduced to the field's width (and sign-extended for a
//! signed field). `long long` bit-fields (implementation-defined, 6.7.2.1p5) promote like
//! `int`/`unsigned int` ones of their width, as GCC takes them. Combinations whose arithmetic
//! is undefined in C (signed overflow of the promoted `int`, negative or too large shifts) are
//! left out: they have no oracle.

use sharc_cc::driver::Opts;

/// Widths every field type is tried with.
const WIDTHS: [u32; 5] = [1, 3, 5, 31, 32];

/// The field types: name and signedness.
const TYPES: [(&str, bool); 4] = [
    ("int", true),
    ("unsigned", false),
    ("long long", true),
    ("unsigned long long", false),
];

/// An operator's result in the promoted `int` before the range check; `None`: undefined.
type Eval = fn(i64, i64) -> Option<i64>;

/// The compound assignment operators with their `int` arithmetic (the bitwise ones and `>>`
/// cannot overflow; the operands are never 0 or -1, so `/` and `%` cannot either).
const OPS: [(&str, Eval); 10] = [
    ("+", |a, k| Some(a + k)),
    ("-", |a, k| Some(a - k)),
    ("*", |a, k| Some(a * k)),
    ("/", |a, k| Some(a / k)),
    ("%", |a, k| Some(a % k)),
    ("<<", |a, k| (a >= 0).then_some(a << k)),
    (">>", |_, _| Some(0)),
    ("&", |_, _| Some(0)),
    ("|", |_, _| Some(0)),
    ("^", |_, _| Some(0)),
];

/// The increments and decrements: operator and arithmetic.
const STEPS: [(&str, Eval); 2] = [("++", |a, _| Some(a + 1)), ("--", |a, _| Some(a - 1))];

/// One field: its declared type, width and whether it is signed.
struct Field {
    ty: &'static str,
    width: u32,
    signed: bool,
}

impl Field {
    /// Its value range.
    fn range(&self) -> (i64, i64) {
        let w = self.width;
        if self.signed {
            (-(1 << (w - 1)), (1 << (w - 1)) - 1)
        } else {
            (0, (1 << w) - 1)
        }
    }

    /// Initial values: the ends of the range, -1 or 1, and a value a third of the way.
    fn inits(&self) -> Vec<i64> {
        let (lo, hi) = self.range();
        let mut v = vec![lo, hi, if self.signed { -1 } else { 1 }, hi / 3];
        v.sort_unstable();
        v.dedup();
        v
    }

    /// Whether `a op k` is defined in the field's promoted type (`unsigned int` only for an
    /// unsigned 32-bit field, else `int`).
    fn defined(&self, eval: Eval, (a, k): (i64, i64)) -> bool {
        let int = i32::MIN as i64..=i32::MAX as i64;
        let unsigned = !self.signed && self.width == 32;
        unsigned || eval(a, k).is_some_and(|r| int.contains(&r))
    }
}

/// One expression on the field `g.f`, which holds `init` before it.
struct Case {
    init: i64,
    expr: String,
}

/// The right operands of `op=`: shift counts, else values of both signs.
fn operands(op: &str) -> &'static [i64] {
    match op {
        "<<" | ">>" => &[1, 3, 31],
        _ => &[3, 9, -9],
    }
}

/// The defined compound assignments to `f` holding `a`; the operand `k` is `v[k + 9]`.
fn compound_cases(f: &Field, a: i64) -> Vec<Case> {
    let mut v = Vec::new();
    for (op, eval) in OPS {
        let ks = operands(op).iter().filter(|&&k| f.defined(eval, (a, k)));
        v.extend(ks.map(|k| Case {
            init: a,
            expr: format!("(g.f {op}= v[{}])", k + 9),
        }));
    }
    v
}

/// The defined increments and decrements of `f` holding `a`, prefix and postfix.
fn step_cases(f: &Field, a: i64) -> Vec<Case> {
    let ok = STEPS.iter().filter(|(_, eval)| f.defined(*eval, (a, 1)));
    ok.flat_map(|(op, _)| [format!("{op}g.f"), format!("g.f{op}")])
        .map(|expr| Case { init: a, expr })
        .collect()
}

/// The statements of one case and the descriptions of the four words it writes: the value
/// (both halves of a 64-bit one), the field after, and whether the value is above -1 (0 for
/// an unsigned promoted type).
fn case_code(c: &Case) -> (String, [String; 4]) {
    let (pre, e) = (format!("g.f = {}LL;", c.init), &c.expr);
    let code = format!(
        "    {pre} r = {e}; out[n++] = (unsigned)r; out[n++] = (unsigned)(r >> 32);\n\
         \x20   out[n++] = (unsigned)g.f;\n\
         \x20   {pre} out[n++] = ({e}) > -1;\n"
    );
    let what = |k: &str| format!("f = {}; {e}: {k}", c.init);
    let words = ["value lo", "value hi", "field after", "value > -1"].map(what);
    (code, words)
}

/// A kernel exercising field `f`: its source and a description of every `out` word.
fn kernel(f: &Field) -> (String, Vec<String>) {
    let cases = f.inits().into_iter().flat_map(|a| {
        let mut v = compound_cases(f, a);
        v.extend(step_cases(f, a));
        v
    });
    let (mut body, mut words) = (String::new(), Vec::new());
    for (code, w) in cases.map(|c| case_code(&c)) {
        body.push_str(&code);
        words.extend(w);
    }
    // The neighbours of the field are untouched; the promoted type's size.
    body.push_str(
        "    out[n++] = g.lo; out[n++] = g.hi; out[n++] = sizeof(g.f + 0) == sizeof(int);\n",
    );
    words.extend(["neighbour lo", "neighbour hi", "sizeof(f + 0) == 1 int"].map(String::from));
    let src = format!(
        "unsigned out[{n}];\n\
         struct S {{ unsigned lo : 2; {ty} f : {w}; unsigned hi : 7; }};\n\
         struct S g;\n\
         /* operands -9..=31 by index k + 9, volatile: not folded */\n\
         volatile int v[41];\n\
         void bench_init(void) {{ for (int k = 0; k < 41; k++) v[k] = k - 9; }}\n\
         void bench_run(void) {{\n\
         \x20   int n = 0; long long r;\n\
         \x20   g.lo = 2; g.hi = 0x55;\n\
         {body}}}\n",
        n = words.len(),
        ty = f.ty,
        w = f.width,
    );
    (src, words)
}

/// The words of field `f`'s kernel where the simulator (options `o`) and x86 differ.
fn differences(f: &Field, o: &Opts) -> Vec<String> {
    let (src, words) = kernel(f);
    let (name, n) = ("bitfield.c", words.len() as u32);
    let host = sharc_bench::host::run(&src, name, n).unwrap();
    let sim = sharc_bench::sim::run((&src, name), (n, 0), o)
        .unwrap_or_else(|e| panic!("{} : {}: {e}\n{src}", f.ty, f.width))
        .out;
    let diff = words.iter().zip(host.iter().zip(&sim));
    diff.filter(|(_, (h, s))| h != s)
        .map(|(w, (h, s))| {
            format!(
                "{} f : {}, {w}: x86 {h:#x}, simulator {s:#x}",
                f.ty, f.width
            )
        })
        .collect()
}

/// Every field type and width, run with `o`, against the host build.
fn check_all(o: &Opts) {
    let fields = TYPES
        .iter()
        .flat_map(|&(ty, signed)| WIDTHS.map(|width| Field { ty, width, signed }));
    let failures: Vec<String> = fields.flat_map(|f| differences(&f, o)).collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// -O2 (the default).
// TRLC-LINKS: REQ-TC-051, REQ-TC-071
#[test]
fn bitfield_assignment_values_match_host_o2() {
    check_all(&Opts::default());
}

/// -Os: other code paths (no unrolling, size-first selection).
// TRLC-LINKS: REQ-TC-051, REQ-TC-071
#[test]
fn bitfield_assignment_values_match_host_os() {
    check_all(&Opts {
        opt_size: true,
        ..Default::default()
    });
}
