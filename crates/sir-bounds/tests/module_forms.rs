//! The forms a sound module's generated code has: arrays requested through a slot, one function
//! for all of them, tables of records, a list of held notes.

use std::path::Path;

use sir_bounds::analyze::{AccessKind, Verdict};
use sir_bounds::config::Config;

/// The analysis of a C text with the array marks, as soundc does it.
fn analyze(c: &str, cfg: &str) -> sir_bounds::Analysis {
    let o = sharc_cc::driver::Opts {
        debug: true,
        array_marks: true,
        ..Default::default()
    };
    let m = sharc_cc::c_to_sir(c, "t.c", &o).expect("compiles");
    let m = sir_bounds::link::merge(vec![("t.c".into(), m)]).unwrap();
    let cfg = Config::parse(cfg, Path::new(".")).unwrap();
    sir_bounds::analyze_module(&m, &cfg).unwrap()
}

/// Whether every access of a function (and the calls it hands pointers to) is proven.
fn proven(c: &str, cfg: &str, func: &str) -> bool {
    let r = analyze(c, cfg).results;
    let mut v = r
        .iter()
        // (a copy made for some arguments has a suffix)
        .filter(|a| a.func.split('.').next() == Some(func) && a.kind != AccessKind::WrapCompare)
        .peekable();
    assert!(v.peek().is_some(), "{func} accesses memory: {r:#?}");
    v.all(|a| a.verdict == Verdict::Proven)
}

const SLOTS: &str = "entry init\nentry run\nalloc hot 0 zeroed slot=1\n";

/// Two arrays of a state behind pointers; `run` reaches `last` of the longer one.
fn two_arrays(test: &str, last: &str) -> String {
    format!(
        "int hot(unsigned words, float **slot);\n\
         static struct {{ float *a, *b; unsigned at; }} s;\n\
         int init(void) {{ return hot(64u, &s.a) && hot(128u, &s.b); }}\n\
         void run(void) {{ float *b = s.b; {test}\n\
           b[s.at & {last}] = 1.0f; s.at++; }}\n"
    )
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn an_array_from_a_slot_has_its_own_size() {
    let tested = |last| two_arrays("if (!b) return;", last);
    assert!(proven(&tested("127u"), SLOTS, "run"));
    // one bit more in the mask passes the end
    assert!(!proven(&tested("255u"), SLOTS, "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn an_array_whose_request_may_fail_needs_a_test() {
    assert!(!proven(&two_arrays("", "127u"), SLOTS, "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_slot_outside_its_object_is_no_proof() {
    let c = |k: u32| {
        format!(
            "int hot(unsigned words, float **slot);\nstatic float *p[2];\n\
             int init(void) {{ return hot(64u, &p[{k}]); }}\n"
        )
    };
    let cfg = "entry init\nalloc hot 0 zeroed slot=1\n";
    assert!(proven(&c(1), cfg, "init"));
    assert!(!proven(&c(2), cfg, "init"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn calls_beyond_the_kept_contexts_are_never_proven_by_the_others() {
    // each call is right for its own array; merged, the longest length meets every array
    let mut c = String::from(
        "__attribute__((noinline)) static void fill(float *p, unsigned n)\n\
         { unsigned i; for (i = 0; i < n; i++) p[i] = 1.0f; }\n",
    );
    let mut run = String::from("void run(void) {");
    for k in 1..=6u32 {
        c += &format!("static float a{k}[{}];\n", 10 * k);
        run += &format!(" fill(a{k}, {}u);", 10 * k);
    }
    let c = format!("{c}{run} }}\n");
    assert!(proven(&c, "entry run\n", "fill"));
    assert!(proven(&c, "entry run\ncontexts 6\n", "fill"));
    for few in 1..6 {
        let cfg = format!("entry run\ncontexts {few}\n");
        assert!(!proven(&c, &cfg, "fill"), "{few} contexts");
    }
}

/// 30 records (more than an exact set holds), whose second field is an index.
fn records(largest: u32) -> String {
    let rows: Vec<String> = (0..30)
        .map(|k| {
            format!(
                "{{{}u, {}u}}",
                1000 + k,
                if k == 29 { largest } else { k % 8 }
            )
        })
        .collect();
    format!(
        "typedef struct {{ unsigned note, key; }} rec;\n\
         static const rec map[30] = {{ {} }};\nstatic float keys[8];\n\
         void run(unsigned note) {{ unsigned k; for (k = 0; k < 30u; k++)\n\
           if (map[k].note == note) keys[map[k].key] = 1.0f; }}\n",
        rows.join(", ")
    )
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn one_field_of_a_table_is_read_without_the_others() {
    assert!(proven(&records(7), "entry-any run\n", "run"));
    assert!(!proven(&records(8), "entry-any run\n", "run"));
}

/// Takes a note out of a list of at most 16; `count` words are kept in the list.
fn unhold(count: u32) -> String {
    format!(
        "static struct {{ unsigned n, held[{count}]; }} a;\n\
         void hold(unsigned x) {{ unsigned n = a.n; if (n < 16u) {{ a.held[n] = x; a.n = n + 1u; }} }}\n\
         void run(unsigned x) {{ unsigned i = 0, n = a.n;\n\
           while (i < n && a.held[i] != x) i++;\n\
           if (i >= n) return;\n\
           for (; i + 1u < n; i++) a.held[i] = a.held[i + 1u];\n\
           a.n = n - 1u; }}\n"
    )
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_loop_that_goes_on_from_another_settles() {
    let cfg = "entry-any hold\nentry-any run\n";
    assert!(proven(&unhold(16), cfg, "run"));
    assert!(!proven(&unhold(15), cfg, "run"));
}

/// Clears three arrays of each of six records (18 ranges of one object); the last, of 20 words, is
/// before the pointer of the next record, and `words` of it are cleared.
fn cleared_records(words: u32) -> String {
    format!(
        "void *alloc(unsigned words);\nvoid zero(void *p, unsigned words);\n\
         typedef struct {{ float *line; float x[9], gap, y[9], more, z[20]; }} rec;\nstatic rec v[6];\n\
         __attribute__((noinline)) static void clear(rec *r) {{ zero(r->x, 9u); zero(r->y, 9u); zero(r->z, {words}u); }}\n\
         void init(void) {{ unsigned k; for (k = 0; k < 6u; k++) {{\n\
           v[k].line = alloc(16u); clear(&v[k]); }} }}\n\
         void run(unsigned k) {{ float *p = v[k % 6u].line; if (p) p[15] = 1.0f; }}\n"
    )
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_contract_write_into_each_record_spares_the_words_between() {
    let cfg = "entry init\nentry-any run\nalloc alloc 0 zeroed\nasm zero writes 0 0 a1-1\n";
    assert!(proven(&cleared_records(20), cfg, "run"));
    // the word after a record's array is the next record's pointer
    assert!(!proven(&cleared_records(21), cfg, "run"));
}

/// Blocks of 32 words into a ring of `ring` words that has another array behind it in its object,
/// as an accelerator's input is kept.
fn ring_of_blocks(ring: u32) -> String {
    format!(
        "static struct {{ float ring[{ring}], late[2][32]; unsigned pos; }} f;\n\
         void run(const float *x) {{ unsigned i;\n\
           for (i = 0; i < 32u; i++) f.ring[f.pos + i] = x[i & 31u];\n\
           f.pos = f.pos + 32u < {ring}u ? f.pos + 32u : 0u; }}\n"
    )
}

const BLOCK: &str = "entry-with run a0=32\n";

// TRLC-LINKS: REQ-TC-120
#[test]
fn an_array_inside_an_object_has_its_own_end() {
    assert!(proven(&ring_of_blocks(1056), BLOCK, "run"));
    // the last block starts at word 1024 and ends 10 words into the next array
    assert!(!proven(&ring_of_blocks(1046), BLOCK, "run"));
}

/// `words` words cleared by a function that gets the first of two arrays of a structure.
fn cleared_through_a_pointer(words: u32) -> String {
    format!(
        "static struct {{ float a[8], b[8]; }} s;\n\
         __attribute__((noinline)) static void clear(float *p, unsigned n) {{\n\
           unsigned i; for (i = 0; i < n; i++) p[i] = 0.0f; }}\n\
         void run(void) {{ clear(s.a, {words}u); }}\n"
    )
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn an_array_keeps_its_end_when_a_function_gets_it() {
    assert!(proven(
        &cleared_through_a_pointer(8),
        "entry run\n",
        "clear"
    ));
    assert!(!proven(
        &cleared_through_a_pointer(9),
        "entry run\n",
        "clear"
    ));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_contract_may_not_leave_an_array_inside_an_object() {
    let c = |words: u32| {
        format!(
            "void zero(void *p, unsigned words);\nstatic struct {{ float a[8], b[8]; }} s;\n\
             void run(void) {{ zero(s.a, {words}u); }}\n"
        )
    };
    let cfg = "entry run\nasm zero writes 0 0 a1-1\n";
    assert!(proven(&c(8), cfg, "run"));
    assert!(!proven(&c(9), cfg, "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_row_of_a_table_has_its_own_end() {
    let c = |last: u32| {
        format!(
            "static struct {{ float t[4][8]; float more[8]; }} s;\n\
             void run(unsigned k, unsigned i) {{ s.t[k & 3u][i & {last}u] = 1.0f; }}\n"
        )
    };
    assert!(proven(&c(7), "entry-any run\n", "run"));
    assert!(!proven(&c(15), "entry-any run\n", "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn either_of_two_arrays_keeps_its_end() {
    let c = |last: u32| {
        format!(
            "static struct {{ float a[8], b[16], c[16]; }} s;\n\
             void run(unsigned k, unsigned i) {{ float *p = k & 1u ? s.a : s.b; p[i & {last}u] = 1.0f; }}\n"
        )
    };
    assert!(proven(&c(7), "entry-any run\n", "run"));
    assert!(!proven(&c(15), "entry-any run\n", "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_loop_up_to_an_end_pointer_keeps_the_array() {
    let c = |words: u32| {
        format!(
            "static struct {{ float a[8], b[8]; }} s;\n\
             __attribute__((noinline)) static void fill(float *p, float *end) {{\n\
               while (p < end) *p++ = 1.0f; }}\n\
             void run(void) {{ fill(s.a, s.a + {words}); }}\n"
        )
    };
    assert!(proven(&c(8), "entry run\n", "fill"));
    assert!(!proven(&c(9), "entry run\n", "fill"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_remainder_is_below_its_divisor() {
    // (6: a multiply and a shift; 7: the long form; 88: a shift of the dividend's factor of 8)
    for d in [6u32, 7, 88] {
        let c = |words: u32| {
            format!("static float a[{words}];\nvoid run(unsigned k) {{ a[k % {d}u] = 1.0f; }}\n")
        };
        assert!(proven(&c(d), "entry-any run\n", "run"), "% {d}");
        assert!(!proven(&c(d - 1), "entry-any run\n", "run"), "% {d}");
    }
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn only_an_exact_division_gives_a_remainder() {
    // what the compiler writes for `k % 6`, and the same with a multiplier that is off by one
    let c = |magic: u32| {
        format!(
            "static float a[6];\nvoid run(unsigned k) {{\n\
               unsigned q = (unsigned)((unsigned long long)k * {magic}ull >> 34);\n\
               a[k - q * 6u] = 1.0f; }}\n"
        )
    };
    assert!(proven(&c(2_863_311_531), "entry-any run\n", "run"));
    assert!(!proven(&c(2_863_311_530), "entry-any run\n", "run"));
}

/// A block written to `ring` at a place that goes on by a block.
fn long_ring(words: u32) -> String {
    format!(
        "static struct {{ float ring[{words}], late[32]; unsigned pos; }} f;
         void run(const float *x) {{ unsigned i;
           for (i = 0; i < 32u; i++) f.ring[f.pos + i] = x[i & 31u];
           f.pos = f.pos + 32u < {words}u ? f.pos + 32u : 0u; }}"
    )
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_place_that_moves_by_blocks_stays_on_their_borders() {
    assert!(proven(&long_ring(48_000), BLOCK, "run"));
    for words in [48_001, 48_031] {
        assert!(!proven(&long_ring(words), BLOCK, "run"), "{words}");
    }
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_row_past_the_table_is_found() {
    let c = |rows: u32| {
        format!(
            "static struct {{ float t[2][8], more[40]; }} f;
             void run(unsigned k) {{ unsigned i; float *r = f.t[k % {rows}u]; for (i = 0; i < 8u; i++) r[i] = 1.0f; }}"
        )
    };
    assert!(proven(&c(2), "entry-any run\n", "run"));
    assert!(!proven(&c(3), "entry-any run\n", "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_loop_down_to_the_first_word_is_proven() {
    let c = |first: i32| {
        format!(
            "int hot(unsigned words, float **slot);
             static struct {{ float *m; }} s;
             int init(void) {{ return hot(8u, &s.m); }}
             void run(void) {{ int k; if (s.m) for (k = 7; k >= {first}; k--) s.m[k] = 1.0f; }}"
        )
    };
    assert!(proven(&c(0), SLOTS, "run"));
    assert!(!proven(&c(-1), SLOTS, "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_place_that_goes_down_starts_again_at_the_end() {
    let c = |start: u32, test: &str| {
        format!(
            "static struct {{ float a[8], b[8]; unsigned at; }} s;
             void run(void) {{ s.a[s.at] = 1.0f; s.at = {test} ? s.at - 1u : {start}u; }}"
        )
    };
    assert!(proven(&c(7, "s.at > 0u"), "entry run\n", "run"));
    assert!(!proven(&c(8, "s.at > 0u"), "entry run\n", "run"));
    assert!(!proven(&c(7, "s.at < 9u"), "entry run\n", "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_structure_holds_what_its_initialiser_says() {
    let c = |between: &str| {
        format!(
            "typedef struct {{ float *p; unsigned n; }} span; static float a[8];
             __attribute__((noinline)) static void fill(span *s) {{ unsigned i; for (i = 0; i < s->n; i++) s->p[i] = 1.0f; }}
             void run(void) {{ span s; s.n = 9u; {between} s.n = 8u; s.p = a; fill(&s); }}"
        )
    };
    assert!(proven(&c(""), "entry run\n", "fill"));
    assert!(!proven(&c("s.p = a; fill(&s);"), "entry run\n", "fill"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_count_that_goes_down_ends_a_pointer_that_goes_up() {
    let c = |words: u32| {
        format!(
            "static struct {{ float a[8], b[40]; }} s;
             __attribute__((noinline)) static void fill(float *q, unsigned k) {{ while (k--) *q++ = 1.0f; }}
             void run(void) {{ fill(s.b, 40u); fill(s.a, {words}u); }}"
        )
    };
    assert!(proven(&c(8), "entry run\n", "fill"));
    assert!(!proven(&c(9), "entry run\n", "fill"));
}

/// An object of a size that differs from call to call, and the use of a word of it.
fn an_item(size: &str, test: &str) -> String {
    format!(
        "float *raw(unsigned words); unsigned any(void);
         static struct {{ float *old, y; unsigned n; }} s;
         void run(unsigned i) {{ unsigned n = any() & 4095u; float *p = raw(n);
           if (p && {test}) s.y = {size}; s.old = p; s.n = n; }}"
    )
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn an_object_has_the_words_this_call_asked_for() {
    let cfg = "entry-any run\nalloc raw 0 raw\nasm-pure any\n";
    let ok = |size, test| proven(&an_item(size, test), cfg, "run");
    let cases = [
        ("p[i]", "i < n", true),
        ("p[n - 1u]", "n > 0u", true),
        ("p[i]", "i <= n", false),
        ("p[n]", "n > 0u", false),
        // the object or the number of an earlier call
        ("s.old[i]", "s.old && i < n", false),
        ("p[i]", "i < s.n", false),
    ];
    for (word, test, right) in cases {
        assert_eq!(ok(word, test), right, "{word} if {test}");
    }
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn an_array_filled_from_its_end_in_slices_is_proven() {
    let c = |first: &str, last: &str| {
        format!(
            "static struct {{ float before[4], tail[56]; unsigned at; }} s;
             void run(float *h) {{
               unsigned end = s.at + 16u < 64u ? s.at + 16u : 64u;
               for (unsigned i = s.at; i < end; i++) if (i >= {first}) s.tail[{last} - i] = (float)(i * i);
               s.at = end == 64u ? 0u : end;
             }}"
        )
    };
    let ok = |first, last| proven(&c(first, last), "entry-any run\n", "run");
    assert!(ok("8u", "63u"));
    assert!(!ok("7u", "63u"));
    assert!(!ok("8u", "62u"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn an_address_in_a_structure_keeps_the_end_of_its_array() {
    let c = |words: u32| {
        format!(
            "typedef struct {{ float *h; unsigned n; }} part;
             static struct {{ float a[8], b[8]; }} s;
             static __attribute__((noinline)) void fill(part *p) {{
               for (unsigned i = 0; i < p->n; i++) p->h[i] = 1.0f;
             }}
             void run(void) {{ part p; p.h = s.a; p.n = {words}u; fill(&p); }}"
        )
    };
    assert!(proven(&c(8), "entry run\n", "fill"));
    assert!(!proven(&c(9), "entry run\n", "fill"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_size_kept_in_memory_is_still_the_size_asked_for() {
    let c = |index: &str| {
        format!(
            "float *raw(unsigned words); unsigned any(void);
             static struct {{ float y; }} s;
             static __attribute__((always_inline)) inline float *item(unsigned *words) {{
               unsigned n = any() & 4095u; *words = n; return raw(n); }}
             void run(unsigned i) {{ unsigned w; float *p = item(&w); if (p && i < w) s.y = p[{index}]; }}"
        )
    };
    let cfg = "entry-any run\nalloc raw 0 raw\nasm-pure any\n";
    let ok = |index| proven(&c(index), cfg, "run");
    assert!(ok("i"));
    assert!(!ok("i + 1u"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_word_between_two_tables_of_pairs_keeps_its_value() {
    let c = |last: u32| {
        format!(
            "typedef struct {{ unsigned a, b; }} pair;
             static struct {{ pair low[40]; float x[8]; unsigned at; pair high[40]; }} s;
             void run(unsigned v) {{
               for (unsigned i = 0; i < 40u; i++) {{ s.low[i].a = v; s.high[i].a = v; s.low[i].b = v; s.high[i].b = v; }}
               s.x[s.at] = 1.0f;
               s.at = s.at < {last}u ? s.at + 1u : 0u;
             }}"
        )
    };
    assert!(proven(&c(7), "entry-any run\n", "run"));
    assert!(!proven(&c(8), "entry-any run\n", "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn places_in_a_list_are_compared_and_used_through_the_list() {
    let c = |test: &str| {
        format!(
            "static const unsigned first[2] = {{ 0u, 743u }}, end[2] = {{ 743u, 1630u }};
             static struct {{ float line[1630], after[8]; unsigned at[2]; }} s;
             void run(float *y) {{
               for (unsigned i = 0; i < 2u; i++) s.line[s.at[i]] = 1.0f;
               for (unsigned i = 0; i < 2u; i++) s.at[i] = {test} end[i] ? s.at[i] + 1u : first[i];
             }}"
        )
    };
    assert!(proven(&c("s.at[i] + 1u <"), "entry-any run\n", "run"));
    assert!(!proven(&c("s.at[i] <"), "entry-any run\n", "run"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_place_that_moves_by_blocks_without_a_known_end_settles() {
    let c = "static float s[128];
             int run(const float *x, int n) {
               int done, i;
               for (done = 0; done < n; done += 128)
                 for (i = 0; i < (n - done < 128 ? n - done : 128); i++) s[i] = x[done + i];
               return 0;
             }";
    let r = analyze(c, "entry-any run\n");
    assert!(r.notes.is_empty(), "{:?}", r.notes);
}

/// Hands a structure on the stack to `use`; its initialiser first writes zeros everywhere, and
/// `between` is read before the second value.
fn initialised_structure(between: &str) -> String {
    format!(
        "typedef struct {{ float *a, *b; }} pair;
         static float x[4], y[4];
         static float *p = x, *q = y;
         __attribute__((noinline)) static void use(const pair *f) {{ f->a[3] = 1.0f; f->b[3] = 1.0f; }}
         void run(float **from) {{ pair f = {{ p, 0 }}; f.b = {between}; use(&f); }}"
    )
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn the_zeros_of_an_initialised_structure_are_not_its_values() {
    let cfg = "entry-any run\n";
    assert!(proven(&initialised_structure("q"), cfg, "use"));
    assert!(!proven(&initialised_structure("f.b"), cfg, "use"));
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_place_in_a_ring_stays_on_the_borders_of_its_blocks() {
    // (12 words a block do not divide 64: the last one crosses the end)
    let c = |block: u32, round: &str| {
        format!(
            "static struct {{ unsigned at; float ring[64], after[16]; }} s;
             void run(const float *x) {{
               for (unsigned i = 0; i < {block}u; i++) s.ring[s.at + i] = x[i];
               s.at = (s.at + {block}u) {round};
             }}"
        )
    };
    for (block, round, right) in [
        (16, "& 63u", true),
        (12, "& 63u", false),
        (16, "% 64u", true),
        (12, "% 64u", false),
    ] {
        let got = proven(&c(block, round), "entry-with run a0=16\n", "run");
        assert_eq!(got, right, "{block} {round}");
    }
}

/// A block class whose method `process` does this, and whose method `event` does that.
fn block(process: &str, event: &str) -> bool {
    let c = format!(
        "typedef unsigned u32; typedef struct {{ float a[4]; }} st;
         extern u32 tempo[4]; void clear(float *x, u32 words);
         static int init(void *p) {{ (void)p; return 1; }}
         static void param(void *p, u32 k, float v) {{ st *s = p; (void)k; s->a[1] = v; }}
         static void process(void *p, float *const *in, float *const *out, u32 n) {{
           st *s = p; (void)n; s->a[0] = in[0][0]; {process} }}
         static void event(void *p, u32 kind, const u32 *w, u32 words) {{
           st *s = p; (void)kind; (void)words; s->a[2] = (float)w[0]; {event} }}
         typedef struct {{ u32 in, out, params, spare, state; int (*init)(void *);
           void (*param)(void *, u32, float);
           void (*process)(void *, float *const *, float *const *, u32);
           void (*event)(void *, u32, const u32 *, u32); int (*reset)(void *); int (*idle)(void *);
         }} cls;
         const cls the_class = {{ 1, 1, 2, 0, sizeof(st), init, param, process, event, 0, 0 }};"
    );
    let cfg = "blockclass n_in=0 n_out=1 n_params=2 state=4 init=5 param=6 process=7 event=8 reset=9 idle=10 words=11 buf=32 n=32 event_max=8 event_kinds=1:2
extern-data tempo 4
asm clear writes 0 0 a1-1
read-only tempo inputs\n";
    let r = analyze(&c, cfg);
    let mut all = r
        .results
        .iter()
        .filter(|a| a.kind != AccessKind::WrapCompare);
    all.all(|a| a.verdict == Verdict::Proven)
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn what_is_only_read_is_not_written() {
    let reads = "out[0][1] = in[0][1] + (float)tempo[3]; clear(out[0], 32u);";
    assert!(block(reads, "s->a[3] = (float)w[1];"));
    for wrong in [
        "((float *)in[0])[1] = 0.0f;",
        "((float **)in)[0] = s->a;",
        "((float **)out)[0] = s->a;",
        "tempo[3] = 1u;",
        "clear((float *)in[0], 32u);",
    ] {
        assert!(!block(wrong, ""), "{wrong}");
    }
    assert!(!block(reads, "((u32 *)w)[1] = 0u;"));
}

/// A loop with three tests that copies from place `at` on.
fn copies(words: u32) -> bool {
    let c = format!(
        "static float x[64], y[8]; unsigned any(void);
         void run(void) {{ unsigned at = any(), end = any();
           for (unsigned i = 0; i < {words}u && at < end && at < 64u; i++) y[i] = x[at++]; }}"
    );
    proven(&c, "entry run\nasm-pure any\n", "run")
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_pointer_goes_with_the_counter_that_starts_with_it() {
    assert!(copies(8));
    assert!(!copies(9));
}

/// A structure whose array of 9 words moves by one word, as Faust writes a short delay.
fn shifts(from: u32, to: i32) -> bool {
    let c = format!(
        "static struct {{ float before, v[9]; }} s; static float x[32];
         void run(void) {{ for (unsigned i = 0; i < 32u; i++) {{ int j; s.v[0] = x[i];
           for (j = {from}; j > {to}; j = j - 1) s.v[j] = s.v[j - 1]; }} }}"
    );
    proven(&c, "entry run\n", "run")
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn an_array_that_moves_by_a_word_stays_in_its_place() {
    assert!(shifts(8, 0));
    assert!(!shifts(9, 0));
    assert!(!shifts(8, -1));
}

/// A table of 48 words read at a place that goes round after `words`, as Faust fills a waveform.
fn goes_round(words: i32) -> bool {
    let c = format!(
        "static int w[48] = {{1}}, t[8]; static struct {{ int at; }} s;
         void run(void) {{ int i; for (i = 0; i < 8; i = i + 1) {{
           t[i] = w[s.at]; s.at = (1 + s.at) % {words}; }} }}"
    );
    proven(&c, "entry run\n", "run")
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_signed_place_that_goes_round_stays_in_its_table() {
    assert!(goes_round(48));
    assert!(!goes_round(49));
}

/// A table written at the place of the last call, which a function of the engine has cleared.
fn cleared(kind: &str, memory: &str) -> bool {
    let c = "typedef struct { float t[32]; int at[2]; } st; void zero(void *p, unsigned words);
         float *get(unsigned words); static st *s;
         void init(void) { s = (st *)(void *)get(34u); if (s) zero(s, 34u); }
         void run(void) { if (!s) return; s->t[s->at[1]] = 1.0f;
           s->at[0] = (s->at[0] + 1) & 31; s->at[1] = s->at[0]; }";
    let cfg = format!("entry init\nentry run\nalloc get 0 {memory}\nasm zero {kind} 0 0 a1-1\n");
    proven(c, &cfg, "run")
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_function_that_clears_leaves_zeros() {
    assert!(cleared("clears", "zeroed"));
    assert!(!cleared("writes", "zeroed"));
    // what the memory held before is not known, and no order of the stores is kept
    assert!(!cleared("clears", "raw"));
}

/// A control written in `voices` voices of 15 words (20 words of state), at the place a table
/// gives: the address of the voice steps with the loop, the place is another value.
fn control_in_each_voice(voices: u32, last: u32) -> bool {
    let c = format!(
        "typedef struct {{ unsigned dirty; float a[4]; float v[{voices}][15]; }} st; static st s;
         static const unsigned at[3] = {{3u, 0xffffffffu, {last}u}};
         __attribute__((cold)) void run(unsigned c, float x) {{ unsigned k, p; st *q = &s;
           if (c >= 3u) return;
           p = at[c];
           if (p != 0xffffffffu) {{
             for (k = 0; k < {voices}u; k++) ((float *)&q->v[k])[p] = x; q->dirty = 1u; }} }}"
    );
    proven(&c, "entry run\n", "run")
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_place_of_a_table_in_each_row_of_a_loop() {
    for voices in [1, 2, 8] {
        assert!(control_in_each_voice(voices, 14), "{voices} voices");
        assert!(!control_in_each_voice(voices, 15), "{voices} voices");
    }
}

/// Filters in rows of `per` in an array of `rows` rows, all set in one loop over the rows; the
/// helper has branches, so its code is in many blocks of the loop.
fn filters_in_rows(rows: u32, turns: u32) -> bool {
    let c = format!(
        "typedef struct {{ float g, h, a, m0, m1, m2, s1, s2; }} filt;
         typedef struct {{ int kind; float hz, q; }} spec;
         typedef struct {{ float v[4]; filt row[{rows}][2]; float end; }} tank; static tank s;
         static inline void mix(filt *f, float a, float b, float c) {{
           f->m0 = a; f->m1 = b; f->m2 = c; }}
         static inline void set(filt *f, const spec *p) {{
           float g = p->hz * 3.0f, k = 1.0f / p->q;
           switch (p->kind) {{
           case 0: mix(f, 0.0f, 0.0f, 1.0f); break;
           case 1: mix(f, 1.0f, -k, -1.0f); break;
           default: g *= k; mix(f, k, g, 2.0f); }}
           f->g = g; f->h = g + k; f->a = 1.0f / (1.0f + g * f->h); }}
         static void tune(tank *t) {{ spec low = {{0, 1000.0f * t->v[1], 0.5f}};
           for (unsigned k = 0; k < {turns}u; k++) {{
             low.q = 0.54f; set(&t->row[k][0], &low); low.q = 1.3f; set(&t->row[k][1], &low); }} }}
         void run(void) {{ tune(&s); }}"
    );
    proven(&c, "entry run\n", "run")
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn filters_set_in_a_loop_over_their_rows() {
    for rows in [2, 3, 8] {
        assert!(filters_in_rows(rows, rows), "{rows} rows");
        assert!(!filters_in_rows(rows, rows + 1), "{rows} rows");
    }
}

/// A table of 8 records, each with a list of 4 numbers and a pointer behind it; `put` changes `n`
/// numbers of a record, and `get` reads through its pointer.
fn lists_in_records(n: u32) -> String {
    format!(
        "static float room[16];\n\
         static struct {{ unsigned on, list[4]; float *to; }} t[8];\n\
         void init(void) {{ unsigned i; for (i = 0; i < 8u; i++) t[i].to = room; }}\n\
         void put(unsigned i, unsigned v) {{ unsigned k;\n\
           if (i >= 8u) return;\n\
           for (k = 0; k < {n}u; k++) t[i].list[k] = v + (k ^ i); }}\n\
         float get(unsigned i) {{ float *p = i < 8u ? t[i].to : 0; return p ? p[15] : 0.0f; }}\n"
    )
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_list_in_a_record_leaves_the_field_behind_it() {
    let cfg = "entry init\nentry-any put\nentry-any get\n";
    assert!(proven(&lists_in_records(4), cfg, "put"));
    assert!(proven(&lists_in_records(4), cfg, "get"));
    // one number more lies on the pointer
    assert!(!proven(&lists_in_records(5), cfg, "put"));
    assert!(!proven(&lists_in_records(5), cfg, "get"));
}

/// A ring of 64 words out of which `n` go in two straight runs: to its end, and on from its start.
/// `end` is what the program takes for the end of the ring.
fn two_runs(end: u32, second: &str) -> bool {
    let text = format!(
        "static unsigned ring[64], out[64];\n\
         void take(unsigned at, unsigned n) {{ unsigned i, first;\n\
           at &= 63u; if (n > 64u) n = 64u;\n\
           first = {end}u - at; if (first > n) first = n;\n\
           for (i = 0; i < first; i++) out[i] = ring[at + i];\n\
           for (; i < n; i++) out[i] = ring[{second}]; }}\n"
    );
    proven(&text, "entry-any take\n", "take")
}

// TRLC-LINKS: REQ-TC-120
#[test]
fn a_ring_read_in_two_runs() {
    assert!(two_runs(64, "i - first"));
    // the first run one word too long, the second one word too early
    assert!(!two_runs(65, "i - first"));
    assert!(!two_runs(64, "i - first - 1u"));
}
