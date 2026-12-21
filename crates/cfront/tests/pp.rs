// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Preprocessor tests, including the examples of C11 6.10.3.5.

use cfront::{preprocess, Options, TokenKind};

fn pp(src: &str) -> String {
    let toks = preprocess(src, "t.c", &Options::default()).unwrap_or_else(|e| panic!("{e:?}"));
    toks.iter()
        .map(|t| {
            if t.kind == TokenKind::Pragma {
                format!("#pragma[{}]", t.text)
            } else {
                t.text.clone()
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// Normalises expected output by lexing it.
fn norm(src: &str) -> String {
    pp(src)
}

fn errs(src: &str) -> Vec<String> {
    match preprocess(src, "t.c", &Options::default()) {
        Ok(_) => vec![],
        Err(e) => e
            .into_iter()
            .filter(|d| d.is_error())
            .map(|d| d.msg)
            .collect(),
    }
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn std_example_3() {
    let src = r#"
#define x 3
#define f(a) f(x * (a))
#undef x
#define x 2
#define g f
#define z z[0]
#define h g(~
#define m(a) a(w)
#define w 0,1
#define t(a) a
#define p() int
#define q(x) x
#define r(x,y) x ## y
#define str(x) # x
f(y+1) + f(f(z)) % t(t(g)(0) + t)(1);
g(x+(3,4)-w) | h 5) & m
(f)^m(m);
p() i[q()] = { q(1), r(2,3), r(4,), r(,5), r(,) };
char c[2][6] = { str(hello), str() };
"#;
    let want = r#"
f(2 * (y+1)) + f(2 * (f(2 * (z[0])))) % f(2 * (0)) + t(1);
f(2 * (2+(3,4)-0,1)) | f(2 * (~ 5)) & f(2 * (0,1))^m(0,1);
int i[] = { 1, 23, 4, 5, };
char c[2][6] = { "hello", "" };
"#;
    assert_eq!(pp(src), norm(want));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn std_example_4() {
    let src = r#"
#define str(s) # s
#define xstr(s) str(s)
#define debug(s, t) printf("x" # s "= %d, x" # t "= %s", \
 x ## s, x ## t)
#define INCFILE(n) vers ## n
#define glue(a, b) a ## b
#define xglue(a, b) glue(a, b)
#define HIGHLOW "hello"
#define LOW LOW ", world"
debug(1, 2);
fputs(str(strncmp("abc\0d", "abc", '\4') // this goes away
 == 0) str(: @\n), s);
xstr(INCFILE(2).h)
glue(HIGH, LOW);
xglue(HIGH, LOW)
"#;
    let want = r#"
printf("x" "1" "= %d, x" "2" "= %s", x1, x2);
fputs("strncmp(\"abc\\0d\", \"abc\", '\\4') == 0" ": @\n", s);
"vers2.h"
"hello";
"hello" ", world"
"#;
    assert_eq!(pp(src), norm(want));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn std_example_5_placemarkers() {
    let src = "#define t(x,y,z) x ## y ## z\nint j[] = { t(1,2,3), t(,4,5), t(6,,7), t(8,9,),\n t(10,,), t(,11,), t(,,12), t(,,) };";
    assert_eq!(pp(src), norm("int j[] = { 123, 45, 67, 89, 10, 11, 12, };"));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn std_example_6_redefinition() {
    let ok = "#define OBJ_LIKE (1-1)\n#define OBJ_LIKE /* white space */ (1-1) /* other */\n#define FUNC_LIKE(a) ( a )\n#define FUNC_LIKE( a )( /* note the white space */ \\\n a /* other stuff on this line\n */ )\n";
    let d = preprocess(ok, "t.c", &Options::default()).unwrap();
    assert!(d.is_empty());
    // Invalid redefinitions are diagnosed (as warnings).
    let o = Options::default();
    let mut p = cfront::pp::Preprocessor::new(&o);
    p.run(
        "#define OBJ_LIKE (0)\n#define OBJ_LIKE (1 - 1)\n#define F(a) a\n#define F(b) b\n",
        "t.c",
    );
    assert_eq!(p.diags.list.len(), 2);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn std_example_7_variadic() {
    let src = r#"
#define debug(...) fprintf(stderr, __VA_ARGS__)
#define showlist(...) puts(#__VA_ARGS__)
#define report(test, ...) ((test)?puts(#test):\
 printf(__VA_ARGS__))
debug("Flag");
debug("X = %d\n", x);
showlist(The first, second, and third items.);
report(x>y, "x is %d but y is %d", x, y);
"#;
    let want = r#"
fprintf(stderr, "Flag" );
fprintf(stderr, "X = %d\n", x );
puts( "The first, second, and third items." );
((x>y)?puts("x>y"): printf("x is %d but y is %d", x, y));
"#;
    assert_eq!(pp(src), norm(want));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn std_hash_hash_example() {
    let src = "#define hash_hash # ## #\n#define mkstr(a) # a\n#define in_between(a) mkstr(a)\n#define join(c, d) in_between(c hash_hash d)\nchar p[] = join(x, y);";
    assert_eq!(pp(src), r#"char p [ ] = "x ## y" ;"#);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn nested_rescan() {
    // 6.10.3.4p4 example: either result is allowed; we produce 2*9*g.
    let src = "#define f(a) a*g\n#define g(a) f(a)\nf(2)(9)";
    assert_eq!(pp(src), "2 * 9 * g");
    // Self-reference is not re-expanded.
    assert_eq!(pp("#define foo foo + 1\nfoo"), "foo + 1");
    assert_eq!(pp("#define a b\n#define b a\na b"), "a b");
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn conditionals() {
    let src = r#"
#define A 3
#if A > 2 && defined(A) && !defined B
yes1
#else
no1
#endif
#ifdef B
no2
#elif A == 3
yes2
#elif 1/0
no3
#endif
#if 0
#if garbage (
#endif
#error not reached
#else
yes3
#endif
#if -1 < 0u
no4
#endif
#if (2 || 1/0) && 0x10 == 16 && '\n' == 10 && (1 ? 2 : (1/0))
yes4
#endif
#if UNDEFINED_THING == 0 && (18446744073709551615u == -1)
yes5
#endif
"#;
    assert_eq!(pp(src), "yes1 yes2 yes3 yes4 yes5");
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn line_and_file() {
    let toks = preprocess(
        "a __LINE__\n#line 100 \"foo.c\"\n__LINE__ __FILE__\nb",
        "t.c",
        &Options::default(),
    )
    .unwrap();
    assert_eq!(toks[1].text, "1");
    assert_eq!(toks[2].text, "100");
    assert_eq!(toks[3].text, "\"foo.c\"");
    assert_eq!(toks[4].loc.line, 101);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn expansion_locations() {
    let toks = preprocess("#define M 1 + \\\n 2\nx\n  M", "t.c", &Options::default()).unwrap();
    assert_eq!(toks.len(), 4);
    for t in &toks[1..] {
        assert_eq!((t.loc.line, t.loc.col), (4, 3));
    }
    assert_eq!(toks[3].spelling.line, 2);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn pragmas() {
    let s = pp("#pragma interrupt\nvoid f(void);\n_Pragma(\"loop_count(4, 64, 4)\") x\n#define P _Pragma(\"once_more\")\nP y");
    assert_eq!(s, "#pragma[interrupt] void f ( void ) ; #pragma[loop_count ( 4 , 64 , 4 )] x #pragma[once_more] y");
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn gnu_comma_paste() {
    let s = pp("#define e(fmt, ...) p(fmt, ## __VA_ARGS__)\ne(\"a\") e(\"b\", 1, 2)");
    assert_eq!(s, "p ( \"a\" ) p ( \"b\" , 1 , 2 )");
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn predefined_and_cmdline() {
    let mut o = Options::default();
    o.defines.push(("FOO".into(), Some("42".into())));
    o.defines.push(("BAR".into(), None));
    o.defines.push(("__SHARC__".into(), None));
    o.undefines.push("__SHARC__".into());
    let t = preprocess(
        "FOO BAR __STDC_VERSION__ __CHAR_BIT__ __SHARC__ __DATE__ __DOUBLES_ARE_FLOATS__",
        "t.c",
        &o,
    )
    .unwrap();
    let v: Vec<&str> = t.iter().map(|t| t.text.as_str()).collect();
    assert_eq!(
        v,
        [
            "42",
            "1",
            "201112L",
            "32",
            "__SHARC__",
            "\"Jan  1 1970\"",
            "1"
        ]
    );
    o.double = cfront::FloatFormat::F64;
    let t = preprocess("__DOUBLES_ARE_FLOATS__ __SIZEOF_DOUBLE__", "t.c", &o).unwrap();
    assert_eq!(t[0].text, "__DOUBLES_ARE_FLOATS__");
    assert_eq!(t[1].text, "2");
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn builtin_headers() {
    let s = pp("#include <limits.h>\n#include <stdint.h>\n#include <stdint.h>\nCHAR_BIT UINT32_MAX INT64_C(5)");
    assert!(s.starts_with("typedef int int32_t ;"));
    assert!(s.ends_with("32 4294967295U ( 5LL )"));
    for h in cfront::headers::BUILTIN_HEADERS {
        let r = preprocess(&format!("#include <{h}>\n"), "t.c", &Options::default());
        assert!(r.is_ok(), "{h}: {r:?}");
    }
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn include_files() {
    let dir = std::env::temp_dir().join(format!("cfront_pp_inc_{}", std::process::id()));
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    std::fs::write(
        dir.join("a.h"),
        "#pragma once\nint a;\n#include \"sub/b.h\"\n",
    )
    .unwrap();
    std::fs::write(dir.join("sub/b.h"), "#include \"c.h\"\n").unwrap();
    std::fs::write(dir.join("sub/c.h"), "int c = __LINE__;\n").unwrap();
    let main = dir.join("m.c");
    let src = "#include \"a.h\"\n#include \"a.h\"\n#define H <sub/c.h>\n#include H\n";
    let o = Options {
        include_dirs: vec![dir.clone()],
        ..Default::default()
    };
    let t = preprocess(src, main.to_str().unwrap(), &o).unwrap();
    let s: Vec<&str> = t.iter().map(|t| t.text.as_str()).collect();
    assert_eq!(s.join(" "), "int a ; int c = 1 ; int c = 1 ;");
    std::fs::remove_dir_all(&dir).ok();
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn errors() {
    assert_eq!(errs("#error hello world"), ["#error hello world"]);
    let bad = [
        "#if 1\n",
        "#endif\n",
        "#define f(x) #y\n",
        "#define f(x) x\nf(1,2)",
        "#define f(x) x\nf(1",
        "#include <nonexistent_header.h>\n",
        "#if 1/0\n#endif\n",
        "#define a(x) x ## \n",
        "#bogus\n",
        "#define c(a,b) a##b\nc(+,/)",
    ];
    for src in bad {
        assert!(!errs(src).is_empty(), "{src:?}");
    }
    assert!(errs("#if 0\n#bogus\n#endif\n").is_empty());
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn to_string_output() {
    let s = cfront::preprocess_to_string(
        "#define X 1\nint a = X;\nint b;",
        "t.c",
        &Options::default(),
    )
    .unwrap();
    assert_eq!(s, "int a = 1;\nint b;\n");
}

/// `_Pragma` with its string from macro expansion (C11 6.10.9), as a loop-bound macro would
/// use it: `#define LOOP_COUNT(n) _Pragma(STR(loop_count(n)))`.
// TRLC-LINKS: REQ-TC-051
#[test]
fn pragma_operator_with_expanded_string() {
    let src = "#define STR(x) #x\n#define LOOP_COUNT(n) _Pragma(STR(loop_count(n)))\nvoid f(float *x, int n) {\n    LOOP_COUNT(16)\n    for (int i = 0; i < n; i++) x[i] = 0;\n}\n";
    let tu = cfront::parse(src, "p.c", &Options::default()).unwrap_or_else(|e| panic!("{:?}", e));
    let m = cfront::lower::lower_with(&tu, false).unwrap();
    let f = m.func("_f").unwrap();
    assert!(
        f.blocks.iter().any(|b| b.loop_count == Some((16, 0))),
        "{}",
        m
    );
}

/// A UTF-8 byte order mark in front of a file (as CMSIS-DSP's sources have) is skipped, in the
/// main file and in an included one.
// TRLC-LINKS: REQ-TC-051
#[test]
fn leading_byte_order_mark_is_skipped() {
    assert_eq!(pp("\u{feff}int x;"), "int x ;");
    let dir = std::env::temp_dir().join(format!("cfront-bom-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("bom.h"), "\u{feff}#define Y 2\n").unwrap();
    let o = Options {
        include_dirs: vec![dir.clone()],
        ..Default::default()
    };
    let toks = preprocess("#include \"bom.h\"\nint y = Y;", "t.c", &o).unwrap();
    let text: Vec<String> = toks.iter().map(|t| t.text.clone()).collect();
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(text.join(" "), "int y = 2 ;");
}
