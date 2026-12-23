//! End-to-end checks on small C programs: each pattern the firmware uses, proven and broken.

use std::path::Path;

use sir_bounds::analyze::{Access, AccessKind, Verdict};
use sir_bounds::config::Config;

fn analyse(c: &str, cfg: &str) -> Vec<Access> {
    let o = sharc_cc::driver::Opts {
        debug: true,
        ..Default::default()
    };
    let m = sharc_cc::c_to_sir(c, "t.c", &o).expect("compiles");
    let m = sir_bounds::link::merge(vec![("t.c".into(), m)]).unwrap();
    let cfg = Config::parse(cfg, Path::new(".")).unwrap();
    sir_bounds::analyze_module(&m, &cfg).unwrap().results
}

fn verdicts(r: &[Access], func: &str) -> Vec<Verdict> {
    r.iter()
        .filter(|a| a.func == func && matches!(a.kind, AccessKind::Load | AccessKind::Store))
        .map(|a| a.verdict.clone())
        .collect()
}

fn all_proven(r: &[Access], func: &str) -> bool {
    let v = verdicts(r, func);
    !v.is_empty() && v.iter().all(|v| *v == Verdict::Proven)
}

fn any_oob(r: &[Access], func: &str) -> bool {
    verdicts(r, func)
        .iter()
        .any(|v| matches!(v, Verdict::Oob(..)))
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn counted_loop_in_bounds_and_off_by_one() {
    let c = "float a[32];\n\
             void ok(void) { unsigned i; for (i = 0; i < 32; i++) a[i] = 0.0f; }\n\
             void bad(void) { unsigned i; for (i = 0; i <= 32; i++) a[i] = 0.0f; }\n";
    let r = analyse(c, "entry ok\nentry bad\n");
    assert!(all_proven(&r, "ok"), "{:#?}", r);
    assert!(any_oob(&r, "bad"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn constant_argument_flows_into_callee() {
    let c = "float buf[32];\n\
             static void fill(float *p, unsigned n) { unsigned i; for (i = 0; i < n; i++) p[i] = 1.0f; }\n\
             void top(void) { fill(buf, 32); }\n\
             void top_bad(void) { fill(buf + 1, 32); }\n";
    // fill is inlined into its callers (and then dead)
    let r = analyse(c, "entry top\n");
    assert!(all_proven(&r, "top"), "{:#?}", r);
    let r = analyse(c, "entry top_bad\n");
    assert!(any_oob(&r, "top_bad"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn masked_delay_line_from_allocator() {
    let c = "void *mem_alloc(unsigned sz, unsigned region);\n\
             typedef struct { float *buf; unsigned mask, pos; } dl;\n\
             static dl d;\n\
             int init(unsigned samples) { unsigned n = 2; while (n < samples + 4u) n <<= 1;\n\
               d.buf = (float *)mem_alloc(n, 0); if (!d.buf) return 0; d.mask = n - 1u; return 1; }\n\
             void setup(void) { init(1000); }\n\
             void run(float x) { d.buf[d.pos] = x; d.pos = (d.pos + 1u) & d.mask; }\n";
    let r = analyse(c, "entry setup\nentry run\nalloc mem_alloc 0 zeroed\n");
    let v = verdicts(&r, "run");
    // the write through d.buf: in bounds once the pointer is set (the zero-initialised
    // word is null before setup runs)
    assert!(
        v.iter()
            .any(|v| matches!(v, Verdict::Needs(s) if s.iter().all(|x| x.starts_with("A-NULL")))),
        "{:#?}",
        r
    );
    assert!(!any_oob(&r, "run"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn symbolic_length_relation() {
    // an object of n words (n unknown) indexed below n: needs no number for n
    let c = "unsigned sum(const unsigned *a, unsigned n) { unsigned i, s = 0;\n\
               for (i = 0; i < n; i++) s += a[i]; return s; }\n";
    let r = analyse(c, "entry-any sum\n");
    let v = verdicts(&r, "sum");
    assert!(v.iter().all(|v| matches!(v, Verdict::Needs(_))), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn unchecked_count_wraps() {
    // na < 1 + 3 * cnt wraps for large cnt: the loop then reads past the message
    let c = "unsigned f(const unsigned *msg, unsigned na) { unsigned i, s = 0, cnt = msg[0];\n\
               if (na > 63u || na < 1u + 3u * cnt) return 0;\n\
               for (i = 0; i < cnt; i++) s += msg[1 + 3 * i]; return s; }\n";
    let r = analyse(c, "entry-with f max=63 a0=a1\n");
    assert!(any_oob(&r, "f"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn circular_buffer_stays_inside() {
    let c = "float ring[16];\n\
             void walk(void) { unsigned i, p = 0; for (i = 0; i < 100; i++) { ring[p] = 0.0f; p = (p + 1u) % 16u; } }\n";
    let r = analyse(c, "entry walk\n");
    assert!(all_proven(&r, "walk"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn absolute_addresses_against_owned_ranges() {
    let c = "void io(void) { *(volatile unsigned *)0x2400u = 1u; *(volatile unsigned *)0x90000u = 1u; }\n";
    let r = analyse(c, "entry io\nowned dm 0x0 0x3ffff IOP registers\n");
    let v = verdicts(&r, "io");
    assert_eq!(v.len(), 2);
    assert_eq!(v.iter().filter(|v| **v == Verdict::Proven).count(), 1);
    assert!(any_oob(&r, "io"));
}

// TRLC-LINKS: REQ-TC-121
#[test]
fn asm_contract_checked_at_the_call() {
    let c = "void mem_zero(unsigned *p, unsigned n);\nunsigned st[8];\n\
             void ok(void) { mem_zero(st, 8); }\nvoid bad(void) { mem_zero(st + 4, 8); }\n";
    let r = analyse(c, "entry ok\nentry bad\nasm mem_zero writes 0 0 a1-1\n");
    let call = |f: &str| {
        r.iter()
            .find(|a| a.func == f && a.kind == AccessKind::AsmCall)
            .map(|a| a.verdict.clone())
    };
    assert_eq!(call("ok"), Some(Verdict::Proven));
    assert!(matches!(call("bad"), Some(Verdict::Oob(..))));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn reverse_index_against_a_loop_bound() {
    // h[taps - 1 - k] for k < taps: never below 0 (relational fact k <= taps - 1)
    let c = "float h[64], w[64];\n\
             void rev(int taps) { int k; if (taps < 1 || taps > 64) return;\n\
               for (k = 0; k < taps; k++) w[k] = h[taps - 1 - k]; }\n";
    let r = analyse(c, "entry-any rev\n");
    assert!(all_proven(&r, "rev"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn reloaded_count_keeps_its_test() {
    // n is tested, then re-loaded for the decrement: the test still holds (no store between)
    let c = "struct { unsigned n; unsigned v[8]; } g;\n\
             void add(unsigned x) { if (g.n >= 8u) return; g.v[g.n] = x; g.n++; }\n\
             void del(void) { if (g.n > 0u) g.n--; }\n\
             unsigned last(void) { return g.n ? g.v[g.n - 1u] : 0u; }\n\
             void clobber(unsigned x) { if (g.n < 8u) { g.n = x; g.v[g.n] = 0u; } }\n";
    let r = analyse(c, "entry-any add\nentry del\nentry last\n");
    assert!(all_proven(&r, "add") && all_proven(&r, "last"), "{:#?}", r);
    // the store of x into n kills the test: x is any value
    let r = analyse(c, "entry-any clobber\n");
    assert!(any_oob(&r, "clobber"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn calls_kill_only_what_they_write() {
    let c = "struct { unsigned n; unsigned v[8]; } g;\nunsigned other;\n\
             static void touch(void) { other++; }\nstatic void reset(void) { g.n = 100u; }\n\
             void ok(unsigned x) { if (g.n >= 8u) return; touch(); g.v[g.n] = x; g.n++; }\n\
             void bad(unsigned x) { if (g.n >= 8u) return; reset(); g.v[g.n] = x; }\n";
    let r = analyse(c, "entry-any ok\n");
    assert!(all_proven(&r, "ok"), "{:#?}", r);
    let r = analyse(c, "entry-any bad\n");
    assert!(any_oob(&r, "bad"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn count_test_guards_symbolic_object() {
    // a has n words (n unknown): reading a[2] after checking n >= 3 is in bounds
    let c = "unsigned ev(const unsigned *a, unsigned n) { if (n < 3u) return 0u; return a[0] + a[2]; }\n\
             unsigned ev_bad(const unsigned *a, unsigned n) { if (n < 2u) return 0u; return a[2]; }\n";
    let r = analyse(
        c,
        "entry-with ev max=64 a0=a1\nentry-with ev_bad max=64 a0=a1\n",
    );
    assert!(all_proven(&r, "ev"), "{:#?}", r);
    assert!(any_oob(&r, "ev_bad"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn wrapping_length_check_is_flagged() {
    let c = "unsigned f(const unsigned *a, unsigned na) { unsigned cnt = a[0];\n\
               if (na < 1u + 3u * cnt) return 0u; return cnt; }\n\
             unsigned g(const unsigned *a, unsigned na) { unsigned cnt = a[0];\n\
               if (na < 1u || cnt > (na - 1u) / 3u) return 0u; return cnt; }\n";
    let r = analyse(c, "entry-with f max=64 a0=a1\nentry-with g max=64 a0=a1\n");
    let wc = |f: &str| {
        r.iter()
            .any(|a| a.func == f && a.kind == AccessKind::WrapCompare)
    };
    assert!(wc("f"), "{:#?}", r);
    assert!(!wc("g"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn node_table_count_stays_bounded() {
    // the engine's node table: a count guarded by its maximum, kept in memory across calls
    // (an indirect call between the test and the increment), and removal by shifting
    let c = "typedef struct { unsigned slot; unsigned pad[178]; } node;\n\
struct { unsigned a, b, c, d; node nodes[48]; unsigned n; unsigned zl[192]; unsigned nz; } g;\n\
unsigned other[8];\n\
static void m1(unsigned *p) { other[0] = *p; }\n\
static void m2(unsigned *p) { other[1] = *p; }\n\
void (*const tab[2])(unsigned *) = { m1, m2 };\n\
unsigned add(unsigned slot, unsigned k)\n\
{\n\
    node *nd;\n\
    if (slot >= 64u || g.n >= 48u)\n\
        return 1;\n\
    nd = &g.nodes[g.n];\n\
    nd->slot = slot;\n\
    tab[k & 1u](&nd->slot);\n\
    g.n++;\n\
    return 0;\n\
}\n\
unsigned del(unsigned slot)\n\
{\n\
    unsigned i, k;\n\
    for (i = 0; i < g.n; i++)\n\
        if (g.nodes[i].slot == slot) {\n\
            for (k = i + 1; k < g.n; k++)\n\
                g.nodes[k - 1] = g.nodes[k];\n\
            g.n--;\n\
            return 0;\n\
        }\n\
    return 1;\n\
}\n\
";
    let r = analyse(c, "entry-any add\nentry-any del\n");
    assert!(all_proven(&r, "add") && all_proven(&r, "del"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn null_test_through_a_cast() {
    // `if (!c)` compiles to a compare of the pointer cast to an integer: it excludes null
    let c = "typedef struct { unsigned type, n_in; void (*init)(unsigned *); } cls;\n\
static void i1(unsigned *p) { *p = 1; }\n\
static void i2(unsigned *p) { *p = 2; }\n\
const cls ca = {1, 1, i1}, cb = {2, 2, i2};\n\
static const cls *const classes[] = {&ca, &cb};\n\
const cls *find(unsigned t) { unsigned i; for (i = 0; i < 2u; i++) if (classes[i]->type == t) return classes[i]; return 0; }\n\
unsigned st[4];\n\
unsigned add(unsigned t) { const cls *c = find(t); if (!c) return 1; c->init(st); return c->n_in; }\n\
";
    let r = analyse(c, "entry-any add\n");
    assert!(all_proven(&r, "add"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn copied_pointer_keeps_its_null_test() {
    // struct copies move pointer words as integers; a null-tested pointer field re-loaded
    // through a recomputed address keeps the test
    let c = "typedef struct { unsigned *p; unsigned n; } item;\n\
unsigned buf[8];\n\
item tab[4];\n\
void put(unsigned k) { if (k < 4u) { tab[k].p = buf; tab[k].n = 8; } }\n\
void shift(void) { unsigned k; for (k = 1; k < 4u; k++) tab[k - 1] = tab[k]; }\n\
unsigned get(unsigned k) { if (k < 4u && tab[k].p) return tab[k].p[7]; return 0; }\n\
";
    let r = analyse(c, "entry-any put\nentry shift\nentry-any get\n");
    assert!(all_proven(&r, "get") && all_proven(&r, "shift"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn postcondition_of_a_receive_function() {
    // link_recv returns 1 only after writing *n <= MSG_MAX: the caller's test of the
    // result carries that bound into the reused local
    let c = "#define MSG_MAX 512u\n\
unsigned ring[2048], dropped;\n\
unsigned pend[MSG_MAX], pend_n;\n\
static int recv(unsigned *type, unsigned *buf, unsigned cap, unsigned *n)\n\
{\n\
    unsigned h = ring[0], len = h & 0xFFFFu, i;\n\
    if (len == 0) return 0;\n\
    for (i = 0; i < len && i < cap; i++) buf[i] = ring[1 + i];\n\
    *type = h >> 16; *n = len; return 1;\n\
}\n\
int link_recv(unsigned *buf, unsigned *n)\n\
{\n\
    unsigned type, len;\n\
    while (recv(&type, buf, MSG_MAX, &len)) {\n\
        if (type != 1u || len == 0u) continue;\n\
        if (len > MSG_MAX) { dropped++; continue; }\n\
        *n = len;\n\
        return 1;\n\
    }\n\
    return 0;\n\
}\n\
unsigned use(const unsigned *m, unsigned n) { return n ? m[n - 1u] : 0u; }\n\
void service(void)\n\
{\n\
    unsigned n;\n\
    for (;;) {\n\
        if (!pend_n) {\n\
            if (!link_recv(pend, &n)) break;\n\
            pend_n = n;\n\
        }\n\
        if (!use(pend, pend_n)) break;\n\
        pend_n = 0;\n\
    }\n\
    n = ring[5];       /* the same local reused for another purpose */\n\
    dropped += n;\n\
}\n\
";
    let r = analyse(c, "entry service\nhavoc ring\n");
    assert!(!any_oob(&r, "use") && !any_oob(&r, "service"), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn node_fields_keep_apart_across_struct_copies() {
    // shifting an array of structs reads field f of every element: a strided access, which
    // must not mix the pointer field with the integer and float fields
    let c = "typedef struct { const unsigned *cls; unsigned slot; float pcur[5]; } node;\n\
const unsigned ca[4] = {1, 2, 3, 4}, cb[4] = {5, 6, 7, 8};\n\
struct { node nodes[8]; unsigned n; } g;\n\
unsigned add(unsigned which, unsigned slot)\n\
{\n\
    node *nd;\n\
    if (g.n >= 8u) return 1;\n\
    nd = &g.nodes[g.n];\n\
    nd->cls = which ? ca : cb;\n\
    nd->slot = slot;\n\
    nd->pcur[0] = 1.0f;\n\
    g.n++;\n\
    return 0;\n\
}\n\
unsigned del(unsigned slot)\n\
{\n\
    unsigned i, k;\n\
    for (i = 0; i < g.n; i++)\n\
        if (g.nodes[i].slot == slot) {\n\
            for (k = i + 1; k < g.n; k++) g.nodes[k - 1] = g.nodes[k];\n\
            g.n--;\n\
            return 0;\n\
        }\n\
    return 1;\n\
}\n\
unsigned run(void) { unsigned i, s = 0; for (i = 0; i < g.n; i++) s += g.nodes[i].cls[3]; return s; }\n\
";
    let r = analyse(c, "entry-any add\nentry-any del\nentry run\n");
    assert!(
        !any_oob(&r, "run") && !any_oob(&r, "del") && !any_oob(&r, "add"),
        "{:#?}",
        r
    );
}

/// Structures of several words moved down by one place while `test` holds: the compiler counts `k`
/// for the addresses and `k + 1` for the test.
fn moved_down(test: &str) -> String {
    format!(
        "typedef struct {{ unsigned w[3]; }} node;\n\
         struct {{ node nodes[32]; unsigned n, after; }} g;\n\
         extern unsigned any_word(void);\n\
         void add(void) {{ unsigned n = g.n; if (n >= 32u) return; g.nodes[n].w[0] = 1u; g.n = n + 1u; }}\n\
         void del(void)\n\
         {{\n\
             unsigned k = any_word(), n = g.n;\n\
             if (k >= n) return;\n\
             for (; {test}; k++) g.nodes[k] = g.nodes[k + 1u];\n\
             g.n = n - 1u;\n\
         }}\n"
    )
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_test_of_one_counter_limits_the_one_beside_it() {
    let cfg = "entry add\nentry del\nasm-pure any_word\n";
    let r = analyse(&moved_down("k + 1u < n"), cfg);
    assert!(all_proven(&r, "del") && all_proven(&r, "add"), "{r:#?}");
    // one place further reads behind the last structure
    for faulty in ["k + 1u <= n", "k < n"] {
        assert!(
            any_oob(&analyse(&moved_down(faulty), cfg), "del"),
            "{faulty}"
        );
    }
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_test_of_one_counter_says_nothing_of_one_that_started_elsewhere() {
    let two = |start: &str| {
        format!(
            "volatile unsigned g_a, g_b; int g[16], h[32];\n\
             void run(void) {{ unsigned a = g_a, b = g_b, k = a, p = {start};\n\
             if (a > 15u) return; do {{ h[k] = h[p & 31u]; g[p] = 1; k++; p++; }} while (k < 16u); }}\n"
        )
    };
    assert!(all_proven(&analyse(&two("a"), "entry run\n"), "run"));
    assert!(!all_proven(&analyse(&two("b"), "entry run\n"), "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_volatile_word_has_any_value() {
    let c = |place: &str| {
        format!(
            "static volatile unsigned told; int g[16];\n\
             void run(void) {{ unsigned k = told; g[{place}] = 1; if (told) g[{place}] = 2; }}\n"
        )
    };
    assert!(any_oob(&analyse(&c("k"), "entry run\n"), "run"));
    assert!(all_proven(&analyse(&c("k & 15u"), "entry run\n"), "run"));
}
