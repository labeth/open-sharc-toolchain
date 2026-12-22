// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! The `long double` names of `<math.h>` (`sinl`, `expl`, ...) follow `long double`'s format:
//! the float functions at 32 bits, the 40-bit functions `__sharc_<name>40` at 40 bits, and
//! the plain names, declared only, at 64 bits.

use cfront::ast::*;
use cfront::{parse, preprocess, FloatFormat, Options};

fn opts(d: FloatFormat, ld: Option<FloatFormat>) -> Options {
    Options {
        double: d,
        long_double: ld,
        ..Default::default()
    }
}

/// The last `n` tokens of `src` preprocessed.
fn tail(src: &str, o: &Options, n: usize) -> String {
    let t = preprocess(src, "t.c", o).unwrap();
    let all: Vec<&str> = t.iter().map(|t| t.text.as_str()).collect();
    all[all.len() - n..].join(" ")
}

/// The symbol whose address initialises the object `name`.
fn target_of(src: &str, o: &Options, name: &str) -> String {
    let t = parse(src, "t.c", o).unwrap_or_else(|e| {
        panic!(
            "{}",
            e.iter()
                .map(|d| d.to_string())
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    let p = t.symbols.iter().find(|s| s.name == name).unwrap();
    let init = p.init.as_ref().unwrap();
    init.items
        .iter()
        .find_map(|i| match i.value {
            StaticValue::Addr {
                target: AddrTarget::Symbol(id),
                ..
            } => Some(t.symbols[id as usize].name.clone()),
            _ => None,
        })
        .unwrap()
}

/// A unit that calls long double functions of every signature, and takes one's address.
const USES: &str = "#include <math.h>\n\
    long double f(long double x, long double y, long double *p, int *e)\n\
    {\n    long double s, c;\n    sincosl(x, &s, &c);\n\
        return modfl(x, p) + frexpl(y, e) + ldexpl(x, 3) + scalblnl(y, 2L) + s + c + atan2l(x, y)\n\
            + (long double)lrintl(x) + (long double)ilogbl(y) + fminl(x, y) + floorl(x) + hypotl(x, y);\n}\n\
    long double (*q)(long double) = cosl;\n";

// TRLC-LINKS: REQ-TC-1513
#[test]
fn math_h_names_the_long_double_functions() {
    let src = "#include <math.h>\nsinl(x) sqrtl(x) powl(x, y) fabsl(x) sin(x)";
    let f32names = "sinf ( x ) __builtin_sqrtf ( x ) powf ( x , y ) __builtin_fabsf ( x )";
    let f40names =
        "__sharc_sin40 ( x ) __builtin_sqrtf40 ( x ) __sharc_pow40 ( x , y ) __builtin_fabsf40 ( x )";
    // (double, long double), the long double names, sin, and what &cosl names
    let cases = [
        (FloatFormat::F32, None, f32names, "sinf", "cosf"),
        (
            FloatFormat::F32,
            Some(FloatFormat::F40),
            f40names,
            "sinf",
            "__sharc_cos40",
        ),
        (
            FloatFormat::F40,
            None,
            f40names,
            "__sharc_sin40",
            "__sharc_cos40",
        ),
        (
            FloatFormat::F64,
            None,
            "sinl ( x ) sqrtl ( x ) powl ( x , y ) fabsl ( x )",
            "sin",
            "cosl",
        ),
    ];
    for (d, ld, names, sin, cos) in cases {
        let o = opts(d, ld);
        assert_eq!(
            tail(src, &o, 22),
            format!("{names} {sin} ( x )"),
            "{d:?} {ld:?}"
        );
        assert_eq!(target_of(USES, &o, "q"), cos, "{d:?} {ld:?}");
    }
}

/// asinh, acosh, atanh and their long double names: the function of the type's format.
// TRLC-LINKS: REQ-TC-1513, REQ-TC-1587
#[test]
fn math_h_names_the_inverse_hyperbolic_functions() {
    let inv = "#include <math.h>\nasinhl(x) acosh(x)";
    assert_eq!(
        tail(inv, &opts(FloatFormat::F40, None), 8),
        "__sharc_asinh40 ( x ) __sharc_acosh40 ( x )"
    );
    assert_eq!(
        tail(inv, &opts(FloatFormat::F32, Some(FloatFormat::F40)), 8),
        "__sharc_asinh40 ( x ) acoshf ( x )"
    );
    assert_eq!(
        tail(inv, &opts(FloatFormat::F32, None), 8),
        "asinhf ( x ) acoshf ( x )"
    );
}
