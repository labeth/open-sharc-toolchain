// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Parser and semantic analysis tests under CHAR_BIT 32.

use cfront::ast::*;
use cfront::types::*;
use cfront::{parse, Options};

fn tu(src: &str) -> TranslationUnit {
    match parse(src, "t.c", &Options::default()) {
        Ok(t) => t,
        Err(e) => panic!(
            "unexpected errors:\n{}",
            e.iter()
                .map(|d| d.to_string())
                .collect::<Vec<_>>()
                .join("\n")
        ),
    }
}

fn errors(src: &str) -> Vec<String> {
    match parse(src, "t.c", &Options::default()) {
        Ok(_) => vec![],
        Err(e) => e
            .into_iter()
            .filter(|d| d.is_error())
            .map(|d| d.msg)
            .collect(),
    }
}

fn sym<'a>(t: &'a TranslationUnit, name: &str) -> &'a Symbol {
    t.symbols
        .iter()
        .find(|s| s.name == name)
        .unwrap_or_else(|| panic!("no symbol {name}"))
}

fn words(t: &TranslationUnit, name: &str) -> Vec<(u64, u32)> {
    sym(t, name)
        .init
        .as_ref()
        .unwrap()
        .items
        .iter()
        .map(|i| match i.value {
            StaticValue::Word(w) => (i.offset, w),
            _ => panic!("address item"),
        })
        .collect()
}

/// The static words of each named object.
fn assert_words(t: &TranslationUnit, want: &[(&str, &[(u64, u32)])]) {
    for (name, w) in want {
        assert_eq!(words(t, name), *w, "{name}");
    }
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn sizeof_char_bit_32() {
    let t = tu(r#"
        _Static_assert(sizeof(char) == 1, "char");
        _Static_assert(sizeof(short) == 1 && sizeof(int) == 1 && sizeof(long) == 1, "ints");
        _Static_assert(sizeof(long long) == 2, "ll");
        _Static_assert(sizeof(float) == 1 && sizeof(double) == 1 && sizeof(long double) == 1, "fp");
        _Static_assert(sizeof(void *) == 1 && sizeof(int (*)(void)) == 1, "ptr");
        _Static_assert(sizeof(_Bool) == 1, "bool");
        _Static_assert(sizeof("ab") == 3, "string");
        _Static_assert(sizeof(struct { char a; int b; }) == 2, "struct");
        _Static_assert(sizeof(union { char a; long long b; }) == 2, "union");
        _Static_assert(sizeof(int[3][4]) == 12, "array");
        _Static_assert(sizeof(_Fract) == 1 && sizeof(long _Fract) == 1 && sizeof(_Accum) == 3, "fixed");
        _Static_assert(_Alignof(long long) == 1, "align");
        _Static_assert((char)-1 < 0, "plain char is signed");
        _Static_assert((unsigned char)-1 == 4294967295u, "uchar is 32 bits");
        _Static_assert(-1 < (unsigned char)0 == 0, "uchar promotes to unsigned int");
        _Static_assert('\xff' == 255 && 'ab' == 0x6162, "char constants");
        int x;
    "#);
    assert_eq!(t.size_of(&sym(&t, "x").ty), 1);
    let o = Options {
        double: FloatFormat::F64,
        ..Default::default()
    };
    let t = parse("_Static_assert(sizeof(double) == 2 && sizeof(long double) == 2 && sizeof(float) == 1, \"d\"); double d = 1.5;", "t.c", &o).unwrap();
    let w: Vec<u32> = sym(&t, "d")
        .init
        .as_ref()
        .unwrap()
        .items
        .iter()
        .map(|i| match i.value {
            StaticValue::Word(w) => w,
            _ => 0,
        })
        .collect();
    let b = 1.5f64.to_bits();
    assert_eq!(w, [(b >> 32) as u32]); // low word is zero and omitted
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn struct_layout_and_bitfields() {
    let t = tu(r#"
        struct S { char a; int b; long long c; struct { int x, y; } in; int arr[3]; };
        struct B { unsigned a : 3; unsigned b : 30; int c : 2; unsigned : 0; unsigned d : 1; int e; unsigned f : 32; };
        union U { int i; float f; struct { unsigned lo : 16, hi : 16; } h; };
        struct F { int n; int data[]; };
        struct A { int k; union { int u1; float u2; }; struct { int s1; }; };
        struct S s; struct B b; union U u; struct F f; struct A an;
        int off = __builtin_offsetof(struct S, in.y);
        int offa = __builtin_offsetof(struct A, s1);
    "#);
    let r = |n: &str| match sym(&t, n).ty.kind {
        TypeKind::Record(id) => t.record(id).clone(),
        _ => panic!(),
    };
    let s = r("s");
    let offs: Vec<u64> = s.fields.iter().map(|f| f.offset).collect();
    assert_eq!(offs, [0, 1, 2, 4, 6]);
    assert_eq!(s.size, 9);
    let b = r("b");
    let bf: Vec<(u64, u32, u32)> = b
        .fields
        .iter()
        .map(|f| {
            (
                f.offset,
                f.bitfield.map_or(99, |x| x.bit),
                f.bitfield.map_or(0, |x| x.width),
            )
        })
        .collect();
    assert_eq!(
        bf,
        [
            (0, 0, 3),
            (1, 0, 30),
            (1, 30, 2),
            (2, 0, 1),
            (3, 99, 0),
            (4, 0, 32)
        ]
    );
    let sizes = ["b", "u", "f", "an"].map(|n| r(n).size);
    assert_eq!(sizes, [5, 1, 1, 3]);
    assert!(r("f").flexible);
    assert_words(&t, &[("off", &[(0, 5)]), ("offa", &[(0, 2)])]);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn declarators() {
    let t = tu(r#"
        int *a[3];
        int (*b)[3];
        int (*fp)(int, char *);
        int (*(*fpa[2])(void))[4];
        void (*signal(int sig, void (*func)(int)))(int);
        typedef int T;
        T (t1);
        int f(T);         /* parameter of type T, not a parameter named T */
        int g(int (T));   /* function taking function returning int taking T */
        const int *pc; int *const cp = 0; int __pm *pmp; __pm int table[8];
        char **argv;
        int knr(a, b) int a; char *b; { return a; }
    "#);
    let ty = |n: &str| sym(&t, n).ty.clone();
    assert_array_pointer_declarators(&ty);
    assert_function_declarators(&ty);
    assert_qualified_declarators(&ty);
    assert!(!ty("knr").func().unwrap().prototype);
    assert_eq!(t.functions.len(), 1);
    assert_eq!(t.functions[0].params.len(), 2);
}

/// `a`, `b` and `fpa` of [`declarators`].
fn assert_array_pointer_declarators(ty: &dyn Fn(&str) -> Type) {
    match &ty("a").kind {
        TypeKind::Array(e, Some(3)) => assert!(e.is_pointer()),
        k => panic!("{k:?}"),
    }
    match &ty("b").kind {
        TypeKind::Pointer(p) => assert!(matches!(p.kind, TypeKind::Array(_, Some(3)))),
        k => panic!("{k:?}"),
    }
    match &ty("fpa").kind {
        TypeKind::Array(e, Some(2)) => {
            let f = e.pointee().unwrap().func().unwrap();
            assert!(f.params.is_empty() && f.prototype);
            assert!(matches!(
                f.ret.pointee().unwrap().kind,
                TypeKind::Array(_, Some(4))
            ));
        }
        k => panic!("{k:?}"),
    }
}

/// `fp`, `signal`, `t1`, `f` and `g` of [`declarators`].
fn assert_function_declarators(ty: &dyn Fn(&str) -> Type) {
    let fp = ty("fp");
    let ft = fp.pointee().unwrap().func().unwrap();
    assert_eq!(ft.params.len(), 2);
    assert!(ft.prototype && !ft.variadic);
    let sig = ty("signal");
    let sf = sig.func().unwrap();
    assert_eq!(sf.params.len(), 2);
    assert!(sf.ret.pointee().unwrap().is_function());
    assert!(ty("t1").is_integer());
    assert_eq!(ty("f").func().unwrap().params[0], Type::int_());
    let gp = ty("g").func().unwrap().params[0].clone();
    assert!(gp.pointee().unwrap().is_function());
}

/// The qualified declarators of [`declarators`].
fn assert_qualified_declarators(ty: &dyn Fn(&str) -> Type) {
    assert!(ty("pc").pointee().unwrap().quals.is_const);
    assert!(ty("cp").quals.is_const);
    let spaces = [
        ty("pmp").pointee().unwrap().quals.space,
        ty("table").elem().unwrap().quals.space,
    ];
    assert_eq!(spaces, [AddrSpace::Pm, AddrSpace::Pm]);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn static_initializers() {
    let t = tu(r#"
        int a[5] = { 1, 2, [4] = 5 };
        int b[] = { 1, 2, 3 };
        char s[] = "hi";
        char s2[5] = "hi";
        struct P { int x, y; } p = { .y = 7, .x = 3 };
        struct Q { struct P p; int z[2]; } q = { 1, 2, 3, 4 };
        struct Q q2 = { .z[1] = 9, .p = { 5 } };
        int m[2][3] = { { 1 }, { 4, 5 } };
        int m2[2][3] = { 1, 2, 3, 4 };
        struct BF { unsigned a : 4, b : 4; int c : 8; } bf = { 1, 2, -1 };
        long long ll = -2;
        float fl = 1.0f;
        _Fract fr = 0.5r;
        _Accum ac = -1.0k;
        int x;
        int *px = &x;
        int *pa = &a[2];
        char *ps = "str";
        int (*pf)(void) = 0;
        union { float f; int i; } un = { 2.0f };
        int tent;
        int tent;
        static int arr_unknown[];
    "#);
    assert_words(
        &t,
        &[
            ("a", &[(0, 1), (1, 2), (4, 5)]),
            ("s", &[(0, 'h' as u32), (1, 'i' as u32)]),
            ("p", &[(0, 3), (1, 7)]),
            ("q", &[(0, 1), (1, 2), (2, 3), (3, 4)]),
            ("q2", &[(0, 5), (3, 9)]),
            ("m", &[(0, 1), (3, 4), (4, 5)]),
            ("m2", &[(0, 1), (1, 2), (2, 3), (3, 4)]),
            ("bf", &[(0, 1 | (2 << 4) | (0xff << 8))]),
            ("ll", &[(0, 0xffff_fffe), (1, 0xffff_ffff)]),
            ("fl", &[(0, 1.0f32.to_bits())]),
            ("fr", &[(0, 0x4000_0000)]),
            ("ac", &[(1, 0x8000_0000), (2, 0xffff_ffff)]),
            ("un", &[(0, 2.0f32.to_bits())]),
        ],
    );
    assert_eq!(sym(&t, "b").ty, Type::array(Type::int_(), Some(3)));
    let size = |n: &str| sym(&t, n).init.as_ref().unwrap().size;
    assert_eq!([size("s"), size("s2")], [3, 5]);
    assert_address_initializers(&t);
    assert_tentative_definitions(&t);
}

/// The address constants of [`static_initializers`].
fn assert_address_initializers(t: &TranslationUnit) {
    let x = sym(t, "x").id;
    let item = |n: &str| sym(t, n).init.as_ref().unwrap().items[0].value.clone();
    assert_eq!(
        item("px"),
        StaticValue::Addr {
            target: AddrTarget::Symbol(x),
            offset: 0
        }
    );
    assert_eq!(
        item("pa"),
        StaticValue::Addr {
            target: AddrTarget::Symbol(sym(t, "a").id),
            offset: 2
        }
    );
    assert!(matches!(
        item("ps"),
        StaticValue::Addr {
            target: AddrTarget::String(_),
            offset: 0
        }
    ));
    assert!(sym(t, "pf").init.as_ref().unwrap().items.is_empty());
}

/// The tentative definitions of [`static_initializers`].
fn assert_tentative_definitions(t: &TranslationUnit) {
    let tent: Vec<_> = t.symbols.iter().filter(|s| s.name == "tent").collect();
    assert_eq!(tent.len(), 1);
    assert!(tent[0].defined && tent[0].init.is_some());
    assert_eq!(t.globals.iter().filter(|&&g| g == tent[0].id).count(), 1);
    assert_eq!(sym(t, "arr_unknown").ty, Type::array(Type::int_(), Some(1)));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn expression_typing() {
    let t = tu(r#"
        unsigned u; int i; long long ll; float f; char c; _Fract fr; unsigned char uc;
        int *p, *q;
        void g(void) {
            u + i;      /* unsigned */
            ll + u;     /* long long */
            c + c;      /* int */
            uc + 1;     /* unsigned int */
            f * i;      /* float */
            fr * fr;    /* fract */
            fr * i;     /* fract, int kept */
            fr + f;     /* float */
            p - q;      /* ptrdiff */
            p + 1;
            i < u;
            i ? p : 0;
        }
    "#);
    let f = &t.functions[0];
    let StmtKind::Compound(items) = &f.body.kind else {
        panic!()
    };
    assert_statement_types(items);
    assert_operand_conversions(items);
}

/// The types of the expression statements of [`expression_typing`].
fn assert_statement_types(items: &[Stmt]) {
    let tys: Vec<String> = items
        .iter()
        .map(|s| match &s.kind {
            StmtKind::Expr(e) => format!("{:?}", e.ty.kind),
            _ => String::new(),
        })
        .collect();
    // (type, whole: the Debug text is exactly it, else it starts with it)
    let want = [
        ("Int(UInt)", true),
        ("Int(LongLong)", true),
        ("Int(Int)", true),
        ("Int(UInt)", true),
        ("Float(Float)", true),
        ("Fixed(FixedKind { accum: false", false),
        ("Fixed(", false),
        ("Float(Float)", true),
        ("Int(Int)", true),
        ("Pointer", false),
        ("Int(Int)", true),
        ("Pointer", false),
    ];
    for (i, (w, whole)) in want.iter().enumerate() {
        let ok = if *whole {
            tys[i] == *w
        } else {
            tys[i].starts_with(w)
        };
        assert!(ok, "statement {i}: {} is not {w}", tys[i]);
    }
}

/// The operand conversions of [`expression_typing`].
fn assert_operand_conversions(items: &[Stmt]) {
    // fr * i keeps i as int.
    let StmtKind::Expr(e) = &items[6].kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Mul, _, r) = &e.kind else {
        panic!("{:?}", e.kind)
    };
    assert!(r.ty.is_integer());
    // Reading a variable is an explicit lvalue conversion.
    let StmtKind::Expr(e) = &items[0].kind else {
        panic!()
    };
    let ExprKind::Binary(_, l, r) = &e.kind else {
        panic!()
    };
    assert!(matches!(
        l.kind,
        ExprKind::Cast(CastKind::LValueToRValue, _)
    ));
    assert!(matches!(
        r.kind,
        ExprKind::Cast(CastKind::NoOp | CastKind::IntCast, _)
    ));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn statements_and_locals() {
    let t = tu(r#"
        #pragma interrupt
        void isr(void) { }
        void __attribute__((interrupt, section("seg_x"))) isr2(void);
        int sum(int n, ...) {
            __builtin_va_list ap;
            __builtin_va_start(ap, n);
            int s = 0, i;
            for (i = 0; i < n; i++) s += __builtin_va_arg(ap, int);
            __builtin_va_end(ap);
            switch (n) { case 1: s++; break; case 'a': default: s--; }
            static int calls;
            calls++;
            #pragma loop_count(4, 64, 4)
            while (s > 100) { if (s & 1) goto out; s >>= 1; }
        out:
            do { s--; } while (0);
            asm("nop;");
            return s;
        }
        int circ(int *buf, int idx) { int *p = __builtin_circptr(buf, 1, buf, 8); return __builtin_circindex(idx, 2, 8) + *p + __builtin_sysreg_read(3); }
    "#);
    assert!(sym(&t, "isr").interrupt);
    let i2 = sym(&t, "isr2");
    assert!(i2.interrupt);
    assert_eq!(i2.section.as_deref(), Some("seg_x"));
    assert_sum_function(&t);
}

/// The function `sum` of [`statements_and_locals`].
fn assert_sum_function(t: &TranslationUnit) {
    let f = &t.functions[1];
    assert_eq!(f.labels, ["out"]);
    assert_eq!(f.locals.len(), 3); // ap, s, i
    let calls = sym(t, "calls");
    assert_eq!(calls.storage, Storage::Static);
    assert!(t.globals.contains(&calls.id));
    let StmtKind::Compound(items) = &f.body.kind else {
        panic!()
    };
    let w = items
        .iter()
        .find(|s| matches!(s.kind, StmtKind::While { .. }))
        .unwrap();
    assert_eq!(w.pragmas[0].name, "loop_count");
    assert_eq!(w.pragmas[0].int_args(), Some(vec![4, 64, 4]));
    let sw = items.iter().find_map(|s| match &s.kind {
        StmtKind::Switch { cases, default, .. } => Some((cases.clone(), *default)),
        _ => None,
    });
    let (cases, def) = sw.unwrap();
    assert_eq!(cases.iter().map(|c| c.0).collect::<Vec<_>>(), [1, 97]);
    assert!(def.is_some());
    assert!(items
        .iter()
        .any(|s| matches!(&s.kind, StmtKind::Asm(a) if a.template == "nop;")));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn headers_and_stdfix() {
    let t = tu(r#"
        #include <stddef.h>
        #include <stdint.h>
        #include <stdbool.h>
        #include <limits.h>
        #include <float.h>
        #include <stdarg.h>
        #include <iso646.h>
        #include <stdalign.h>
        #include <stdnoreturn.h>
        #include <stdfix.h>
        #include <sharc.h>
        _Static_assert(CHAR_BIT == 32 && UINT_MAX == 0xffffffff && sizeof(size_t) == 1, "limits");
        _Static_assert(sizeof(int64_t) == 2 && sizeof(uint32_t) == 1 && sizeof(intptr_t) == sizeof(void *), "stdint");
        _Static_assert(FLT_HAS_SUBNORM == 0 && DBL_MANT_DIG == 24, "float");
        _Static_assert(offsetof(struct { int a; int b; }, b) == 1, "offsetof");
        fract half = 0.5r;
        sat accum acc;
        pm int coeffs[4] = { 1, 2, 3, 4 };
        bool flag = true;
        alignas(4) int aligned_var;
        noreturn void die(void);
        int vsum(int n, ...) { va_list ap; va_start(ap, n); int r = va_arg(ap, int); va_end(ap); return r; }
        unsigned m1(void) { return __builtin_sysreg_read(SYSREG_MODE1); }
        void h(void) { __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 3); __builtin_nop(); }
        void inst(void) { sharc_install_isr(5, h); }
    "#);
    assert_eq!(
        sym(&t, "coeffs").ty.elem().unwrap().quals.space,
        AddrSpace::Pm
    );
    assert!(sym(&t, "acc").ty.fixed_kind().unwrap().sat);
    assert!(sym(&t, "die").noreturn);
    assert_eq!(sym(&t, "aligned_var").align, Some(4));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn generic_and_compound_literals() {
    let t = tu(r#"
        #define type_id(x) _Generic((x), int: 1, float: 2, char *: 3, default: 0)
        _Static_assert(type_id(1) == 1 && type_id(1.0f) == 2 && type_id("s") == 3 && type_id(1LL) == 0, "generic");
        int *gp = (int[]){ 1, 2, 3 };
        int f(void) { struct P { int x, y; } *p = &(struct P){ .y = 2 }; return p->y + ((int[2]){ 4, 5 })[1]; }
    "#);
    assert_eq!(t.globals.len(), 2); // the compound literal and gp
    assert_eq!(t.functions[0].locals.len(), 3); // p and two compound literals
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn error_cases() {
    let cases = [
        ("int x; int x = 1; int x = 2;", "redefinition"),
        ("void f(void) { undeclared_var = 1; }", "undeclared"),
        ("struct S; struct S s;", "storage size"),
        ("int a[-1];", "negative"),
        ("void f(void) { int x; x(); }", "not a function"),
        ("void f(void) { break; }", "break"),
        ("void f(void) { goto nowhere; }", "nowhere"),
        ("int f(int); int f(char*);", "conflicting"),
        ("const int c = 1; void f(void) { c = 2; }", "read-only"),
        ("void f(void) { 1 = 2; }", "lvalue"),
        (
            "struct S { int a; }; int g(struct S s) { return s.b; }",
            "no member",
        ),
        ("int x = 1 +;", "expected expression"),
        ("_Static_assert(0, \"boom\");", "boom"),
        ("int a; int *p = &a + ;", "expected"),
        (
            "void f(void) { switch (1) { case 1: case 1: ; } }",
            "duplicate case",
        ),
        ("int g; int h = g;", "not constant"),
        ("struct S { int x : 40; };", "bit-field"),
        (
            "int f(void) { return 1; } int f(void) { return 2; }",
            "redefinition",
        ),
        ("void f(int n) { int a[n]; }", "variable length"),
        ("int x = sizeof(void (void));", "function type"),
        ("int y = 1 / 0;", "not constant"),
        ("struct A { int a; } a = { .b = 1 };", "unknown field"),
        ("void f(void) { __builtin_sysreg_read(f); }", "constant"),
        ("int x = 08;", "invalid digit"),
        ("char c = 'ab", "missing terminating"),
        ("@", "stray"),
    ];
    for (src, want) in cases {
        let e = errors(src);
        assert!(
            e.iter().any(|m| m.contains(want)),
            "{src}: expected '{want}', got {e:?}"
        );
    }
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn no_panic_on_garbage() {
    let junk = [
        "int (((((((((",
        "struct { int",
        "}}}}",
        "int f( { ",
        "a b c d e f",
        "int x = { { { {",
        "typedef;",
        ")(*&^%",
        "int a[] = { [3] = }",
        "enum { A = }",
        "void f(void) { for(;;",
        "int f(int a, ...",
        "_Generic(",
        "case 1:",
        "int x = (int){",
        "#if\n#endif",
        "__attribute__((",
        "char *s = \"abc",
    ];
    for j in junk {
        let _ = parse(j, "t.c", &Options::default());
    }
    let deep = "int x = ".to_string() + &"(".repeat(5000) + "1" + &")".repeat(5000) + ";";
    let _ = parse(&deep, "t.c", &Options::default());
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn linkage_merging() {
    let t = tu(r#"
        void f(void) { extern int g; g = 1; int h(int); h(2); }
        int g = 5;
        int h(int x) { return x; }
        void k(struct later *p);
        struct later { int a; };
        void k(struct later *p) { p->a = 1; }
        static int s1; static int s1 = 2;
        static int sf(void); int sf(void) { return 0; }
    "#);
    let count = |n: &str| t.symbols.iter().filter(|s| s.name == n).count();
    assert_eq!([count("g"), count("h")], [1, 1]);
    assert_words(&t, &[("g", &[(0, 5)]), ("s1", &[(0, 2)])]);
    assert_eq!(sym(&t, "sf").linkage, Linkage::Internal);
    assert_eq!(t.externs().count(), 0);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn initializer_corners() {
    let t = tu(r#"
        int a[5] = { [1] = 1, 2, 3 };
        struct { int a[2]; int b; } x = { .a[1] = 5, 6 };
        union { int i; struct { int p, q; } s; } u = { .s.q = 4 };
        char s1[] = { "abc" };
        struct { char n[4]; int v; } t2 = { "on", 1 };
        int y = { 5 };
        int arr[3];
        int *pa = arr + 2;
        unsigned addr = (unsigned)&arr[1];
        struct { int a, b; } pairs[2] = { 1, 2, 3, 4 };
        int over[3] = { 1, [0] = 9 };
        wchar_t_unused;
    "#
    .replace("wchar_t_unused;", "")
    .as_str());
    assert_words(
        &t,
        &[
            ("a", &[(1, 1), (2, 2), (3, 3)]),
            ("x", &[(1, 5), (2, 6)]),
            ("u", &[(1, 4)]),
            ("t2", &[(0, 'o' as u32), (1, 'n' as u32), (4, 1)]),
            ("y", &[(0, 5)]),
            ("pairs", &[(0, 1), (1, 2), (2, 3), (3, 4)]),
            ("over", &[(0, 9)]),
        ],
    );
    assert_eq!(
        sym(&t, "s1").ty,
        Type::array(Type::int(IntKind::Char), Some(4))
    );
    let arr = sym(&t, "arr").id;
    let item = |n: &str| sym(&t, n).init.as_ref().unwrap().items[0].value.clone();
    let addr = |offset| StaticValue::Addr {
        target: AddrTarget::Symbol(arr),
        offset,
    };
    assert_eq!([item("pa"), item("addr")], [addr(2), addr(1)]);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn automatic_init_items() {
    let t = tu("void f(int k) { int a[4] = { k, [2] = k + 1 }; struct { int x : 4, y : 4; } b = { 1, k }; int s = k; char c[] = \"hi\"; }");
    let StmtKind::Compound(items) = &t.functions[0].body.kind else {
        panic!()
    };
    let decls: Vec<&LocalDecl> = items
        .iter()
        .flat_map(|s| match &s.kind {
            StmtKind::Decl(d) => d.iter().collect::<Vec<_>>(),
            _ => vec![],
        })
        .collect();
    let a = decls[0].init.as_ref().unwrap();
    assert!(a.zero_fill);
    assert_eq!(a.items.iter().map(|i| i.offset).collect::<Vec<_>>(), [0, 2]);
    let b = decls[1].init.as_ref().unwrap();
    assert_eq!(b.items[1].bitfield, Some(BitField { bit: 4, width: 4 }));
    assert!(!decls[2].init.as_ref().unwrap().zero_fill);
    assert_eq!(decls[3].init.as_ref().unwrap().items.len(), 3);
    assert_eq!(t.size_of(&t.sym(decls[3].sym).ty), 3);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn pragma_placement() {
    let t = tu(r#"
        #define UNROLL _Pragma("unroll")
        int f(int n)
        #pragma body_start
        {
            int s = 0;
            for (int i = 0; i < n; i++)
            #pragma loop_count(1, 8, 1)
                s += i;
            s = s + (1
        #pragma junk
                );
            #pragma trailing
        }
        #pragma at_end
    "#);
    let f = &t.functions[0];
    let StmtKind::Compound(items) = &f.body.kind else {
        panic!()
    };
    assert_eq!(f.pragmas[0].name, "body_start");
    let StmtKind::For { body, .. } = &items[1].kind else {
        panic!()
    };
    assert_eq!(body.pragmas[0].name, "loop_count");
    assert_eq!(items.last().unwrap().pragmas[0].name, "trailing");
    assert_eq!(t.pragmas[0].name, "at_end");
    assert!(t.warnings.iter().any(|w| w.msg.contains("pragma ignored")));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn multiplier_builtins() {
    let t = tu(r#"
        _Accum f(_Accum a, _Fract x, _Fract y) { return __builtin_msub(__builtin_mac(a, x, y), x, 0.5r); }
        _Fract g(_Accum a, _Fract x) { return __builtin_mul_fract_rnd(__builtin_acc_sat_fract(a), x); }
        _Accum z = 0;
    "#);
    let StmtKind::Compound(items) = &t.functions[1].body.kind else {
        panic!()
    };
    let StmtKind::Return(Some(e)) = &items[0].kind else {
        panic!()
    };
    let ExprKind::Builtin(Builtin::MulFractRnd, args, _) = &e.kind else {
        panic!("{:?}", e.kind)
    };
    assert!(matches!(
        args[0].kind,
        ExprKind::Builtin(Builtin::AccSatFract, ..)
    ));
    assert!(!e.ty.fixed_kind().unwrap().accum);
    assert!(args[0].ty.fixed_kind().is_some_and(|k| !k.accum));
    assert!(errors("int h(void) { return __builtin_nonexistent(1); }")
        .iter()
        .any(|m| m.contains("unknown builtin")));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn designator_then_elision() {
    let t = tu(r#"
        int a[2][2] = { [1] = 5, 6 };
        struct P { int x, y; }; struct Q { struct P p; int z; } q = { .p = 1, 2, 3 };
        struct { int a[2]; int b; } s = { .a = 1, 2, 3 };
    "#);
    assert_eq!(words(&t, "a"), [(2, 5), (3, 6)]);
    assert_eq!(words(&t, "q"), [(0, 1), (1, 2), (2, 3)]);
    assert_eq!(words(&t, "s"), [(0, 1), (1, 2), (2, 3)]);
    let _ = errors("int a[2][2] = { [0] = ; };");
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn review_regressions() {
    // _Static_assert in for-init and after labels.
    tu("int f(int x) { for (_Static_assert(1, \"\"); ;) break; L: _Static_assert(1, \"\"); switch (x) { case 1: _Static_assert(1, \"\"); } return 0; }");
    // Fixed-point folding without overflow.
    let t = tu("#include <stdfix.h>\naccum a = 2k * 2k; accum d = 2k / 1k; accum e = 1000k / 0.5k; accum m = 300k * 300k;");
    assert_eq!(words(&t, "a"), [(2, 2)]); // 4.0 = 4 << 63 -> word 2 holds bit 65..
    assert_eq!(words(&t, "d"), [(2, 1)]);
    assert_eq!(words(&t, "e"), [(2, 1000)]); // 2000.0
    assert_eq!(
        words(&t, "m"),
        [(0, 0xffff_ffff), (1, 0xffff_ffff), (2, 0x7fff)]
    );
    // Signed overflow is diagnosed.
    let t = tu("int o = 2147483647 + 1; int s = 1 << 31;");
    assert_eq!(
        t.warnings
            .iter()
            .filter(|w| w.msg.contains("overflow"))
            .count(),
        1
    );
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn deep_inputs_are_bounded() {
    let stars = format!("int {}p;", "*".repeat(100_000));
    assert!(errors(&stars).iter().any(|m| m.contains("pointers")));
    let commas = format!("int f(void) {{ return {}1; }}", "1,".repeat(100_000));
    assert!(errors(&commas).iter().any(|m| m.contains("too long")));
    let sums = format!("int x; int f(void) {{ return {}x; }}", "x+".repeat(3000));
    let start = std::time::Instant::now();
    tu(&sums);
    assert!(start.elapsed().as_secs() < 5);
    let dims = format!("int p{};", "[1]".repeat(100_000));
    assert!(!errors(&dims).is_empty());
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn review_regressions_2() {
    assert!(
        errors("char *p; int i; char *q = 0; void f(void) { q = i - p; }")
            .iter()
            .any(|m| m.contains("integer minus pointer"))
    );
    assert!(errors("int big[0x100000000];")
        .iter()
        .any(|m| m.contains("too large")));
    tu("int f(int n, int (*a)[sizeof(n) + 1]);");
    assert!(!errors("typedef int T; void f(int T, T x);").is_empty());
    tu("typedef int T; int f(void) { int (T); T = 1; return T; } int g(void) { T(T); T = 2; int *(U); return T; }");
    assert!(errors("int f(int a, int b, int a);")
        .iter()
        .any(|m| m.contains("redefinition of parameter")));
    assert!(errors("int f(int) { return 0; }")
        .iter()
        .any(|m| m.contains("omitted")));
    assert!(errors("struct S { int n; int a[]; }; struct S arr[2];")
        .iter()
        .any(|m| m.contains("flexible")));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn review_regressions_3() {
    let bad = [
        ("void h(char); void h();", "conflicting"),
        ("void h(float); void h();", "conflicting"),
        ("void h(a) char a; {} void h(char);", "conflicting"),
        (
            "int f(void) { int q; extern int q; return q; }",
            "no linkage",
        ),
        ("typedef int A[]; typedef int A[2];", "redefinition"),
        ("typedef int F(void); F f { return 0; }", "typedef"),
        ("_Noreturn int x;", "function specifier"),
        ("inline int y;", "function specifier"),
        ("int g = _Generic(1, int[]: 1, default: 0);", "incomplete"),
        ("restrict int q;", "restrict"),
        ("char c[] = L\"x\";", "initializer"),
        ("#define __VA_ARGS__ 1\n", "macro name"),
        ("int s = 'abc", "missing terminating"),
    ];
    for (src, want) in bad {
        let e = errors(src);
        assert!(
            e.iter().any(|m| m.contains(want)),
            "{src}: expected '{want}', got {e:?}"
        );
    }
    tu("void h(int); void h(); void k(a) int a; {} void k(int); int u(double); int u();");
    tu("#if 0\nit's fine here\n#endif\nint x;");
    let s = cfront::preprocess_to_string(
        "#define m -\n#define e\n#define id(x) x\n-m +e+ x/id(*)y id(1)id(.)",
        "t.c",
        &Options::default(),
    )
    .unwrap();
    assert_eq!(s, "- - + + x/ *y 1 .\n");
    let t = cfront::preprocess("#define S(x) #x\nS(a\nb)", "t.c", &Options::default()).unwrap();
    assert_eq!(t[0].text, "\"a b\"");
    let t = tu("enum { A = 2147483647, B };");
    assert!(t.warnings.iter().any(|w| w.msg.contains("range of int")));
}

const MATH_USE: &str = r#"
    #include <math.h>
    #include <sharc_math.h>
    float inf = INFINITY;
    float h = HUGE_VALF;
    float (*pf)(float) = sinf;
    int c(float x, double d)
    {
        return isnan(x) + isinf(d) + isfinite(x) + isnormal(d) + signbit(x) + fpclassify(d)
            + isgreater(x, 1.0f) + isunordered(x, d) + islessgreater(x, d) + (math_errhandling == 0);
    }
    float f(float x)
    {
        float s, co;
        sincosf(x, &s, &co);
        return fabsf(x) + sqrtf(x) + expf(x) + logf(x) + powf(x, 2.0f) + atan2f(x, 1.0f) + s + co
            + floorf(x) + fmodf(x, 3.0f) + exp2f_fast(x) + log2f_fast(x) + sin2pif_fast(x)
            + tanhf_fast(x) + softclipf_fast(x) + db_to_gainf(x) + mtof_fast(x);
    }
"#;

// TRLC-LINKS: REQ-TC-062
#[test]
fn math_headers() {
    let t = tu(&format!(
        "{MATH_USE}\ndouble (*pd)(double) = sin;\n\
         double g(double x) {{ return exp(x) + pow(x, 2.0) + floor(x) + M_PI; }}\n"
    ));
    assert!(sym(&t, "pd").ty.is_pointer());
    // -fdouble64: the float functions only, the double names declared (link errors name them)
    let o = Options {
        double: FloatFormat::F64,
        ..Default::default()
    };
    let r = parse(
        &format!("{MATH_USE}\ndouble g(double x) {{ return sin(x); }}\n"),
        "t.c",
        &o,
    );
    assert!(r.is_ok(), "{:?}", r.err());
}
