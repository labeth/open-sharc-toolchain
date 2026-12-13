// SPDX-License-Identifier: GPL-3.0-or-later
//! Versioning guards from the compiler (sharc-cc crate::wcet, sir `guard`): loops that sharc-cc
//! versions get a `.wcet.guards` section that changes no code; with it the analyser drops the
//! fallback of an alias guard between distinct objects by itself, and of a ring guard under a
//! `guard` assumption. Every bound must still cover the simulator's cycles (fallback runs
//! included when no assumption is made).

mod common;

use sharc_cc::driver::{assemble, link, to_asm, Opts};
use sharc_wcet::Config;

/// `version_loop_bounds`: the inner bound `s->nsec` may be overwritten by the stores through
/// `z`, so the copy with a counted inner loop runs only after an address test.
const BIQUAD: &str = r#"
typedef struct { int nsec; const float *coef; float *st; } biquad_state;
__attribute__((noinline)) void biquad_process(biquad_state *s, const float *in, float *out, int n)
{
    for (int i = 0; i < n; i++) {
        float x = in[i];
        const float *c = s->coef;
        float *z = s->st;
        for (int k = 0; k < s->nsec; k++) {
            float y = c[0] * x + z[0];
            z[0] = c[1] * x - c[3] * y + z[1];
            z[1] = c[2] * x - c[4] * y;
            x = y;
            c += 5;
            z += 2;
        }
        out[i] = x;
    }
}
static float coef[40], st[16], in[32], out[32];
static biquad_state bq;
int main(void)
{
    for (int k = 0; k < 40; k++) coef[k] = 0.01f * (float)(k % 7);
    for (int k = 0; k < 32; k++) in[k] = (float)(k & 3) - 1.5f;
    bq.nsec = 8; bq.coef = coef; bq.st = st;
    biquad_process(&bq, in, out, 32);
    return 0;
}
"#;

const BIQUAD_ANN: &str = "entry _biquad_process
  arg 0 = obj internal
  arg 1 = obj internal
  arg 2 = obj internal
  arg 3 = 32
  mem arg0+0 = 8
  mem arg0+1 = obj internal
  mem arg0+2 = obj internal
end
";

/// `-fcircbuf` ring versioning (an application's `dl_write_block`): the circular copy runs when
/// the mask is 2^k - 1 and the position below it; `MASK` is substituted.
const RING: &str = r#"
#include <stdint.h>
typedef struct { float *buf; uint32_t mask; uint32_t pos; } delayline;
__attribute__((noinline)) void dl_write_block(delayline *d, const float *src, uint32_t n)
{
    float *b = d->buf;
    uint32_t i, mask = d->mask, pos = d->pos;
    for (i = 0; i < n; i++) {
        b[pos] = src[i];
        pos = (pos + 1u) & mask;
    }
    d->pos = pos;
}
static float buf[1024], src[32];
static delayline dl;
int main(void)
{
    dl.buf = buf; dl.mask = MASK; dl.pos = 1000;
    for (int k = 0; k < 32; k++) src[k] = (float)k;
    dl_write_block(&dl, src, 32);
    dl_write_block(&dl, src, 32);
    return 0;
}
"#;

const RING_ANN: &str = "entry _dl_write_block
  arg 0 = obj internal
  arg 1 = obj internal
  arg 2 = 32
  mem arg0+0 = obj internal
end
";

/// Field versioning (sir fieldver) of a biquad whose output may overwrite its coefficients;
/// the caller filters into a local array, so the entry test (at the callee's first
/// instruction) compares the state object's fields with the caller's frame.
const FRAME: &str = r#"
typedef struct { float b0, b1, b2, a1, a2, z1, z2; } biquad;
__attribute__((noinline)) void bq_run(biquad *f, const float *x, float *y, unsigned n)
{
    float z1 = f->z1, z2 = f->z2, in, out;
    for (unsigned i = 0; i < n; i++) {
        in = x[i];
        out = f->b0 * in + z1;
        z1 = f->b1 * in - f->a1 * out + z2;
        z2 = f->b2 * in - f->a2 * out;
        y[i] = out;
    }
    f->z1 = z1;
    f->z2 = z2;
}
__attribute__((noinline)) void proc(biquad *f, const float *in, float *out)
{
    float a[32];
    bq_run(f, in, a, 32);
    for (int i = 0; i < 32; i++)
        out[i] = a[i] * 0.5f;
}
static biquad bq;
static float in[32], out[32];
int main(void)
{
    bq.b0 = 0.5f; bq.b1 = 0.25f; bq.b2 = 0.125f; bq.a1 = -0.5f; bq.a2 = 0.25f;
    for (int k = 0; k < 32; k++) in[k] = (float)(k & 3) - 1.5f;
    proc(&bq, in, out);
    return 0;
}
"#;

const FRAME_ANN: &str = "entry _proc
  arg 0 = obj internal
  arg 1 = obj internal
  arg 2 = obj internal
end
";

// TRLC-LINKS: REQ-TC-110, REQ-TC-696
/// The assembly of `src`, compiled without call-site specialisation (`SIR_NO_SPECIALIZE`):
/// these programs call the measured function with the same globals from one caller, so the
/// specialised copy would take every call, leave the original uncalled and drop the guards
/// under test.
fn compile(src: &str, name: &str, o: &Opts) -> String {
    std::env::set_var("SIR_NO_SPECIALIZE", "1");
    to_asm(src, name, o).unwrap()
}

/// The assembly of `src` and the same without its `.wcet.guards` section (emitted last).
fn with_and_without(src: &str, o: &Opts) -> (String, String) {
    let asm = compile(src, "g.c", o);
    let k = asm
        .find("    .section .wcet.guards")
        .unwrap_or_else(|| panic!("no .wcet.guards section:\n{asm}"));
    let rest = &asm[k..];
    let end = rest[1..]
        .find("    .section ")
        .map_or(asm.len(), |e| k + 1 + e);
    let without = format!("{}{}", &asm[..k], &asm[end..]);
    (asm, without)
}

/// The linked program of `asm`.
fn image(asm: &str, o: &Opts) -> sharc_obj::Object {
    let obj = assemble(asm, "g.c", o).unwrap();
    link(vec![("g.o".into(), obj)], o).unwrap().exe
}

/// The program's loaded sections (code and data).
fn code(exe: &sharc_obj::Object) -> Vec<(String, Vec<u64>)> {
    exe.sections
        .iter()
        .filter(|s| s.flags.alloc && !s.flags.nobits)
        .map(|s| (s.name.clone(), s.data.clone()))
        .collect()
}

/// Bound of `func` (checked against every simulated call) and the guard report lines.
fn bound(name: &str, exe: &sharc_obj::Object, (func, ann): (&str, &str)) -> (u64, Vec<String>) {
    let mut s = common::load(exe);
    let calls = common::measure_calls(
        &mut s,
        (common::sym(exe, "_start"), common::sym(exe, func)),
        20_000_000,
    );
    let r = common::bound(exe, (func, ann), &Config::default());
    (common::check(name, &r, &calls).0, r.guards)
}

// TRLC-LINKS: REQ-TC-160, REQ-TC-114
#[test]
fn alias_guard_between_distinct_objects_drops_the_fallback() {
    let o = Opts::default();
    let (asm, without) = with_and_without(BIQUAD, &o);
    let (exe, plain) = (image(&asm, &o), image(&without, &o));
    assert_eq!(code(&exe), code(&plain), "the section changes the code");
    let (fast, g) = bound("biquad, guards", &exe, ("_biquad_process", BIQUAD_ANN));
    assert!(
        g.iter()
            .any(|x| x.contains("disjoint") && x.contains("distinct objects")),
        "{g:?}"
    );
    let (both, g) = bound("biquad, no guards", &plain, ("_biquad_process", BIQUAD_ANN));
    assert!(g.is_empty(), "{g:?}");
    // the fallback re-reads s->nsec and the pointers every section of every sample
    assert!(fast + 500 < both, "fallback dropped: {fast} vs {both}");
}

// TRLC-LINKS: REQ-TC-160, REQ-TC-114
#[test]
fn ring_guard_drops_the_fallback_under_its_assumption() {
    let o = Opts {
        circbuf: true,
        ..Opts::default()
    };
    let src = RING.replace("MASK", "1023");
    let (asm, without) = with_and_without(&src, &o);
    let (exe, plain) = (image(&asm, &o), image(&without, &o));
    assert_eq!(code(&exe), code(&plain), "the section changes the code");
    let (kept, g) = bound("ring, no assumption", &exe, ("_dl_write_block", RING_ANN));
    assert!(
        g.iter().any(|x| x.contains("ring") && x.contains("kept")),
        "{g:?}"
    );
    let ann = format!("{RING_ANN}guard _dl_write_block#*\n");
    let (assumed, g) = bound("ring, assumed", &exe, ("_dl_write_block", &ann));
    assert!(g.iter().any(|x| x.contains("assumed")), "{g:?}");
    assert!(assumed < kept, "{assumed} vs {kept}");
}

// TRLC-LINKS: REQ-TC-160, REQ-TC-114
#[test]
fn kept_ring_guard_covers_the_fallback_run() {
    // mask 1000 is no 2^k - 1: the tests send both calls to the fallback
    let o = Opts {
        circbuf: true,
        ..Opts::default()
    };
    let src = RING.replace("MASK", "1000");
    let exe = image(&compile(&src, "g.c", &o), &o);
    let (_, g) = bound("ring, fallback run", &exe, ("_dl_write_block", RING_ANN));
    assert!(g.iter().any(|x| x.contains("kept")), "{g:?}");
}

/// SIMD pairing (sharc-cc simd.rs) of a copy: the paired loop runs after a pointer check
/// (`dst - src == 1` sends the call to the original loop). `CALLS` is substituted.
const SIMD_COPY: &str = r#"
#include <stdint.h>
__attribute__((noinline)) void fx_copy(float *dst, const float *src, uint32_t n)
{
    uint32_t i;
    for (i = 0; i < n; i++)
        dst[i] = src[i];
}
static float a[64], b[64];
int main(void)
{
    for (int k = 0; k < 64; k++) b[k] = (float)k;
    CALLS
    return 0;
}
"#;

/// The copy's annotation: two distinct objects, `n` words.
fn simd_ann(n: &str) -> String {
    format!("entry _fx_copy\n  arg 0 = obj internal\n  arg 1 = obj internal\n  arg 2 = {n}\nend\n")
}

// TRLC-LINKS: REQ-TC-160, REQ-TC-114
#[test]
fn simd_pointer_check_between_distinct_objects_drops_the_fallback() {
    let o = Opts::default();
    let src = SIMD_COPY.replace("CALLS", "fx_copy(a, b, 32); fx_copy(a + 1, b, 31);");
    let (asm, without) = with_and_without(&src, &o);
    let (exe, plain) = (image(&asm, &o), image(&without, &o));
    assert_eq!(code(&exe), code(&plain), "the section changes the code");
    let ann = simd_ann("31..32");
    let (fast, g) = bound("SIMD copy, guards", &exe, ("_fx_copy", &ann));
    assert!(
        g.iter()
            .any(|x| x.contains("disjoint") && x.contains("distinct objects")),
        "{g:?}"
    );
    let (both, g) = bound("SIMD copy, no guards", &plain, ("_fx_copy", &ann));
    assert!(g.is_empty(), "{g:?}");
    // the original loop takes a word an iteration, the paired one two
    assert!(fast < both, "fallback dropped: {fast} vs {both}");
}

// TRLC-LINKS: REQ-TC-160, REQ-TC-114
#[test]
fn simd_fallback_of_adjacent_objects_stays_covered() {
    // one word from b[0] to b[1]: two distinct one-word objects next to each other, so the
    // pointer check holds and the original loop runs; the bound without it still covers it
    // (no pairs: the paired path's single SISD word costs at least the original loop's one)
    let o = Opts::default();
    let src = SIMD_COPY.replace("CALLS", "fx_copy(b + 1, b, 1);");
    let exe = image(&compile(&src, "g.c", &o), &o);
    let (_, g) = bound("SIMD copy, adjacent", &exe, ("_fx_copy", &simd_ann("1")));
    assert!(g.iter().any(|x| x.contains("distinct objects")), "{g:?}");
}

/// A reverb's low cut (an application kernel): the modulo scheduler's alias
/// tests between x and a, x and b (and the trip-count test) start at the function's entry.
const LOWCUT: &str = r#"
#include <stdint.h>
__attribute__((noinline)) void rv_lowcut(const float *a, const float *b, float *x, uint32_t n,
                                         float *hp)
{
    float h = hp[0], c = hp[1], t;
    uint32_t i;
    for (i = 0; i < n; i++) {
        t = 0.5f * (a[i] + b[i]);
        h += c * (t - h);
        x[i] = t - h;
    }
    hp[0] = h;
}
static float a[32], b[32], x[32], hp[2];
int main(void)
{
    for (int k = 0; k < 32; k++) { a[k] = (float)k; b[k] = (float)(k & 3); }
    hp[1] = 0.01f;
    rv_lowcut(a, b, x, 32, hp);
    rv_lowcut(b, a, x + 1, 31, hp);
    return 0;
}
"#;

const LOWCUT_ANN: &str = "entry _rv_lowcut
  arg 0 = obj internal
  arg 1 = obj internal
  arg 2 = obj internal
  arg 3 = 31..32
  arg 4 = obj internal
end
";

// TRLC-LINKS: REQ-TC-160, REQ-TC-114
#[test]
fn alias_guard_tested_from_the_function_entry() {
    let o = Opts::default();
    let (asm, without) = with_and_without(LOWCUT, &o);
    let (exe, plain) = (image(&asm, &o), image(&without, &o));
    let (fast, g) = bound("low cut, guards", &exe, ("_rv_lowcut", LOWCUT_ANN));
    assert!(
        g.iter()
            .any(|x| x.contains("distinct objects") && !x.contains("kept")),
        "{g:?}"
    );
    let (both, _) = bound("low cut, no guards", &plain, ("_rv_lowcut", LOWCUT_ANN));
    assert!(fast + 50 < both, "fallback dropped: {fast} vs {both}");
}
// TRLC-LINKS: REQ-TC-114, REQ-TC-390
#[test]
fn guard_between_an_object_and_the_callers_frame_drops_the_fallback() {
    let o = Opts::default();
    let (asm, without) = with_and_without(FRAME, &o);
    let (exe, plain) = (image(&asm, &o), image(&without, &o));
    assert_eq!(code(&exe), code(&plain), "the section changes the code");
    let (fast, g) = bound("frame, guards", &exe, ("_proc", FRAME_ANN));
    let bq: Vec<&String> = g.iter().filter(|x| x.contains("_bq_run")).collect();
    assert!(!bq.is_empty(), "{g:?}");
    assert!(
        bq.iter()
            .all(|x| x.contains("distinct objects") && !x.contains("kept")),
        "{g:?}"
    );
    let (both, _) = bound("frame, no guards", &plain, ("_proc", FRAME_ANN));
    assert!(fast < both, "fallback dropped: {fast} vs {both}");
}
