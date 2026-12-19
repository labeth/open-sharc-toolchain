// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The three-band program of the kernel tests for clocked loops (clockk_sim.rs,
//! clockk_pipeline.rs) and its runs in the interpreter and the simulator.
#![allow(dead_code)]

use crate::simrun;
use sir::interp::Val;

/// One band: `@k` is the band's value `k`, `#w` its word `w`, `SUM` the sum of the latches
/// so far (the band's is `@32`). A one-pole filter of the input (coefficient word 0, state
/// word 1), an envelope of the input (word 2), a 0/1 mode word (word 3) with hysteresis,
/// set when `z < 0.5 * e` and cleared when `z > CLR` (zero, or the function's last
/// parameter), each latching into word 4 (the set latches `LAT`: the filter's new state,
/// or its state before the sample).
const BAND: &str = "  @0: i32 = const #0
  @1: ptr.dm = ptradd %0, @0
  @2: f32 = load @1
  @3: i32 = const #1
  @4: ptr.dm = ptradd %0, @3
  @5: f32 = load @4
  @6: f32 = mul @2, @5
  @7: f32 = add @6, %8
  store @4, @7
  @8: i32 = const #2
  @9: ptr.dm = ptradd %0, @8
  @10: f32 = load @9
  @11: f32 = const 1065185444
  @12: f32 = mul @11, @10
  @13: f32 = max %12, @12
ENV0  @14: i32 = const #3
  @15: ptr.dm = ptradd %0, @14
  @16: i32 = load @15
  @17: i1 = cmp.ne @16, %10
  @18: i1 = cmp.eq @16, %10
  @19: f32 = const 1056964608
  @20: f32 = mul @19, @13
  @21: i1 = cmp.lt @7, @20
  @22: i1 = cmp.gt @7, CLR
  @23: i1 = and @18, @21
CROSSENV1  @25: i32 = select @23, %9, @16
  @26: i32 = select @24, %10, @25
  store @15, @26
  @27: i32 = const #4
  @28: ptr.dm = ptradd %0, @27
  @29: f32 = load @28
  @30: f32 = select @23, LAT, @29
  @31: f32 = select @24, @13, @30
  store @28, @31
  @32: f32 = add SUM, @31
";

/// Bands of the program (two are a lane pair, the third a single unit).
pub const BANDS: usize = 3;
/// Samples per input pattern, and the sample of each pattern's event (`None`: no event).
pub const BLOCK: usize = 64;
pub const EVENTS: [Option<usize>; 6] = [None, Some(0), Some(1), Some(2), Some(32), Some(63)];

// TRLC-LINKS: REQ-TC-833
/// [`BAND`] for band `b`: values from `20 + 40 * b`; word `w` of the band is word
/// `w * BANDS + b` of the instance (interleaved, so paired bands have neighbouring words).
fn band(b: usize, (clr, lat, cross): (&str, &str, bool), reset: bool) -> String {
    let sum = match b {
        0 => "%11".to_string(),
        _ => format!("%{}", 40 * b + 12),
    };
    let mut t = BAND.replace("SUM", &sum).replace("CLR", clr);
    t = t.replace("LAT", lat);
    // The clear event: the filter above the threshold, or (`cross`) that and the filter's
    // state of the sample before not above zero: a word the hot path overwrites, which
    // the guard's test has to read as the iteration found it.
    let clear = match cross {
        false => "  @24: i1 = and @17, @22\n",
        true => "  @34: i1 = cmp.le @5, %11\n  @35: i1 = and @22, @34\n  @24: i1 = and @17, @35\n",
    };
    t = t.replace("CROSS", clear);
    // The envelope's store: its new value, or zero at a set event (the hot path then
    // stores a value that is not the exact one, which the rest has to take back).
    let (first, then) = match reset {
        false => ("  store @9, @13\n", ""),
        true => ("", "  @33: f32 = select @23, %11, @13\n  store @9, @33\n"),
    };
    t = t.replace("ENV0", first).replace("ENV1", then);
    for k in (0..=35).rev() {
        t = t.replace(&format!("@{k}"), &format!("%{}", 20 + 40 * b + k));
    }
    for w in 0..5 {
        t = t.replace(&format!("#{w}"), &(w * BANDS + b).to_string());
    }
    t
}

// TRLC-LINKS: REQ-TC-833
/// The program: the sample loop over the bands, its instance (coefficients 0.5, 0.25,
/// -0.5, the rest zero), the input patterns of [`EVENTS`] in program memory (1.0, with -8.0
/// at the event's sample: the filters fall below half the envelope there and rise above
/// zero after it) in memory space `space` (`pm` or `dm`) and an output block.
pub fn module(space: &str) -> sir::Module {
    sir::parse_module(&text(space, false)).unwrap_or_else(|e| panic!("{e}"))
}

/// The driver of [`pair_module`]: two instances, a block of each in turn.
const PAIR: &str = "global @d2: dm WORDS = [INIT]\nglobal @y2: dm BLOCK\n\
func @g(i32, ptr.pm, ptr.pm, f32, f32) export {
bb0(%0: i32, %1: ptr.pm, %2: ptr.pm, %3: f32, %4: f32):
  %5: ptr.dm = addr @d
  %6: ptr.dm = addr @d2
  %7: ptr.dm = addr @y
  %8: ptr.dm = addr @y2
  call @f(%5, %0, %1, %7, %3)
  call @f(%6, %0, %2, %8, %4)
  %9: ptr.pm = ptradd %1, %0
  %10: ptr.pm = ptradd %2, %0
  %11: ptr.dm = ptradd %7, %0
  %12: ptr.dm = ptradd %8, %0
  call @f(%5, %0, %9, %11, %3)
  call @f(%6, %0, %10, %12, %4)
  ret
}
";

// TRLC-LINKS: REQ-TC-837
/// The program with the clear threshold as `f`'s last parameter (a value from outside the
/// loop that the exact iteration needs) and envelopes that a set event clears, a second
/// instance `d2` (coefficients 0.25, -0.5,
/// 0.5) with its output `y2`, and `g(n, x, x2, t, t2)`: `n` samples of instance `d` on
/// input `x` with threshold `t`, `n` of `d2` on `x2` with `t2`, then the next `n` of each.
pub fn pair_module() -> sir::Module {
    let mut st = vec![0u32; 5 * BANDS];
    for (b, c) in [0.25f32, -0.5, 0.5].iter().enumerate() {
        st[b] = c.to_bits();
    }
    let pair = PAIR
        .replace("WORDS", &(5 * BANDS).to_string())
        .replace("INIT", &hex(st))
        .replace("BLOCK", &BLOCK.to_string());
    sir::parse_module(&(text("pm", true) + &pair)).unwrap_or_else(|e| panic!("{e}"))
}

// TRLC-LINKS: REQ-TC-833
fn hex(v: Vec<u32>) -> String {
    let w: Vec<String> = v.iter().map(|w| format!("{w:#x}")).collect();
    w.join(", ")
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-837
/// The text of [`module`]; with `thr` the clear threshold is a last parameter of `f`.
fn text(space: &str, thr: bool) -> String {
    text_of(space, thr, false)
}

// TRLC-LINKS: REQ-TC-838
/// The program with the threshold parameter and a second output block `w` (the last
/// parameter of `f`), which gets the third band's filter value of every sample: a kernel
/// of four pointers. Its set events latch the filter's state before the sample, which the
/// rest of the iteration gets from the registers the guard keeps.
pub fn wide_module() -> sir::Module {
    sir::parse_module(&text_of("pm", true, true)).unwrap_or_else(|e| panic!("{e}"))
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-837, REQ-TC-838
/// [`text`]; with `wide` a second output block follows the threshold.
fn text_of(space: &str, thr: bool, wide: bool) -> String {
    text_how(space, (thr, wide, false))
}

// TRLC-LINKS: REQ-TC-865
/// The band program whose clear event is a rising crossing: the filter above zero and its
/// state of the sample before not above zero. The test of that row reads a word the hot
/// iteration stores, as the iteration found it.
pub fn cross_module() -> sir::Module {
    sir::parse_module(&text_how("pm", (false, false, true))).unwrap_or_else(|e| panic!("{e}"))
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-837, REQ-TC-838, REQ-TC-865
/// [`text_of`]; with `cross` the clear event is a crossing ([`cross_module`]).
fn text_how(space: &str, (thr, wide, cross): (bool, bool, bool)) -> String {
    let (ty, param, clr) = match (thr, wide) {
        (true, false) => (", f32", ", %15: f32", "%15"),
        (true, true) => (", f32, ptr.dm", ", %15: f32, %16: ptr.dm", "%15"),
        _ => ("", "", "%11"),
    };
    let (block, second) = match wide {
        true => (
            format!("global @w: dm {BLOCK}\n"),
            "  %17: ptr.dm = ptradd %16, %5\n  store %17, %107\n",
        ),
        false => (String::new(), ""),
    };
    let mut st = vec![0u32; 5 * BANDS];
    for (b, c) in [0.5f32, 0.25, -0.5].iter().enumerate() {
        st[b] = c.to_bits();
    }
    let sample = |e: Option<usize>, k: usize| if e == Some(k) { -8.0f32 } else { 1.0 };
    let pats = EVENTS
        .iter()
        .flat_map(|e| (0..BLOCK).map(move |k| sample(*e, k).to_bits()));
    let ranges: String = (0..BANDS)
        .map(|b| format!(" range %0 {} 1 0 1", 3 * BANDS + b))
        .collect();
    let head = format!(
        "global @d: dm {0} = [{1}]\nglobal @x: {space} {2} = [{3}]\nglobal @y: dm {BLOCK}\n{block}\
         func @f(ptr.dm noalias {0}, i32, ptr.{space}, ptr.dm{ty}) export{ranges} {{\n\
         bb0(%0: ptr.dm, %1: i32, %2: ptr.{space}, %3: ptr.dm{param}):\n  %4: i32 = const 0\n  br bb1(%4)\n\
         bb1(%5: i32):\n  %6: i1 = cmp.lt %5, %1\n  cbr %6, bb2(), bb3()\nbb2():\n\
         \x20 %7: ptr.{space} = ptradd %2, %5\n  %8: f32 = load %7\n  %9: i32 = const 1\n\
         \x20 %10: i32 = const 0\n  %11: f32 = const 0\n  %12: f32 = abs %8\n",
        5 * BANDS,
        hex(st),
        BLOCK * EVENTS.len(),
        hex(pats.collect()),
    );
    // The wide program latches the filter's state of the sample before (the word as the
    // iteration found it, which the hot path overwrites), the others the new state.
    let lat = if wide { "@5" } else { "@7" };
    let body: String = (0..BANDS)
        .map(|b| band(b, (clr, lat, cross), thr && !wide))
        .collect();
    let tail = format!(
        "  %13: ptr.dm = ptradd %3, %5\n  store %13, %{}\n{second}  %14: i32 = add %5, %9\n\
         \x20 br bb1(%14)\nbb3():\n  ret\n}}\n",
        40 * BANDS + 12
    );
    head + &body + &tail
}

// TRLC-LINKS: REQ-TC-833
/// The instance words, then the output block, after `f(n)` on input pattern `p` in the
/// interpreter.
pub fn want(space: &str, n: usize, p: usize) -> Vec<u32> {
    want_of(&module(space), n, p)
}

// TRLC-LINKS: REQ-TC-833
/// [`want`] for program `m` (the band program in one of its forms with `f(d, n, x, y)`).
pub fn want_of(m: &sir::Module, n: usize, p: usize) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    let addr = |it: &sir::Interp, s: &str| it.addr_of(s).unwrap();
    let (d, x, y) = (addr(&it, "d"), addr(&it, "x"), addr(&it, "y"));
    let x = x + (p * BLOCK) as u32;
    it.call("f", &[Val::W(d), Val::i32(n as i32), Val::W(x), Val::W(y)])
        .unwrap();
    let mut w = it.read_global("d", 5 * BANDS as u32).unwrap();
    w.extend(it.read_global("y", BLOCK as u32).unwrap());
    w
}

// TRLC-LINKS: REQ-TC-833
/// The same words after the compiled `f(n)` on pattern `p` in the simulator.
pub fn got(l: &simrun::Linked, n: usize, p: usize) -> Vec<u32> {
    let (d, x, y) = (l.sym("d"), l.sym("x") + (p * BLOCK) as u32, l.sym("y"));
    let m = module("dm");
    let tys = m.func("f").unwrap().sig.params.clone();
    let args = [Val::W(d), Val::i32(n as i32), Val::W(x), Val::W(y)];
    let (words, nstack) = simrun::layout(&args, &tys, 4);
    let (_, _, _, s) = simrun::run(l, &words, nstack).unwrap();
    let mut w: Vec<u32> = (0..5 * BANDS as u32)
        .map(|k| s.read_dm32(d + k).unwrap())
        .collect();
    w.extend((0..BLOCK as u32).map(|k| s.read_dm32(y + k).unwrap()));
    w
}

/// The patterns and thresholds of the two instances of [`pair_module`]: events at samples
/// 2 and 32, cleared above 0.25 and above 0.75.
const PAIR_RUN: ((usize, f32), (usize, f32)) = ((3, 0.25), (4, 0.75));

// TRLC-LINKS: REQ-TC-837
/// The arguments of `g(n, ..)` of [`pair_module`] with the input block at `x`.
fn pair_args(n: usize, x: u32) -> [Val; 5] {
    let ((p, t), (p2, t2)) = PAIR_RUN;
    let at = |p: usize| Val::W(x + (p * BLOCK) as u32);
    let thr = |t: f32| Val::W(t.to_bits());
    [Val::i32(n as i32), at(p), at(p2), thr(t), thr(t2)]
}

// TRLC-LINKS: REQ-TC-837
/// The words of both instances and both outputs after `g(n, ..)` in the interpreter.
pub fn pair_want(n: usize) -> Vec<u32> {
    let m = pair_module();
    let mut it = sir::Interp::new(&m);
    let x = it.addr_of("x").unwrap();
    it.call("g", &pair_args(n, x)).unwrap();
    let sizes = [
        ("d", 5 * BANDS),
        ("d2", 5 * BANDS),
        ("y", BLOCK),
        ("y2", BLOCK),
    ];
    let read = |(g, n): &(&str, usize)| it.read_global(g, *n as u32).unwrap();
    sizes.iter().flat_map(read).collect()
}

// TRLC-LINKS: REQ-TC-837
/// The same words after the compiled `g(n, ..)` in the simulator.
pub fn pair_got(l: &simrun::Linked, n: usize) -> Vec<u32> {
    let m = pair_module();
    let tys = m.func("g").unwrap().sig.params.clone();
    let (words, nstack) = simrun::layout(&pair_args(n, l.sym("x")), &tys, 5);
    let (_, _, _, s) = simrun::run(l, &words, nstack).unwrap();
    let sizes = [
        ("d", 5 * BANDS),
        ("d2", 5 * BANDS),
        ("y", BLOCK),
        ("y2", BLOCK),
    ];
    let words = sizes
        .iter()
        .flat_map(|(g, n)| (0..*n as u32).map(|k| l.sym(g) + k));
    words.map(|a| s.read_dm32(a).unwrap()).collect()
}

/// The clear threshold of the runs of [`wide_module`].
const WIDE_CLEAR: f32 = 0.25;

// TRLC-LINKS: REQ-TC-838
/// The instance words and both output blocks after `f(n)` of [`wide_module`] on pattern
/// `p` in the interpreter.
pub fn wide_want(n: usize, p: usize) -> Vec<u32> {
    let m = wide_module();
    let mut it = sir::Interp::new(&m);
    let at = |s: &str| Val::W(it.addr_of(s).unwrap());
    let x = Val::W(it.addr_of("x").unwrap() + (p * BLOCK) as u32);
    let clear = Val::W(WIDE_CLEAR.to_bits());
    let args = [at("d"), Val::i32(n as i32), x, at("y"), clear, at("w")];
    it.call("f", &args).unwrap();
    let sizes = [("d", 5 * BANDS), ("y", BLOCK), ("w", BLOCK)];
    let read = |(g, n): &(&str, usize)| it.read_global(g, *n as u32).unwrap();
    sizes.iter().flat_map(read).collect()
}

// TRLC-LINKS: REQ-TC-838
/// The same words after the compiled `f(n)` in the simulator.
pub fn wide_got(l: &simrun::Linked, n: usize, p: usize) -> Vec<u32> {
    let m = wide_module();
    let tys = m.func("f").unwrap().sig.params.clone();
    let at = |s: &str| Val::W(l.sym(s));
    let x = Val::W(l.sym("x") + (p * BLOCK) as u32);
    let clear = Val::W(WIDE_CLEAR.to_bits());
    let args = [at("d"), Val::i32(n as i32), x, at("y"), clear, at("w")];
    let (words, nstack) = simrun::layout(&args, &tys, 6);
    let (_, _, _, s) = simrun::run(l, &words, nstack).unwrap();
    let sizes = [("d", 5 * BANDS), ("y", BLOCK), ("w", BLOCK)];
    let words = sizes
        .iter()
        .flat_map(|(g, n)| (0..*n as u32).map(|k| l.sym(g) + k));
    words.map(|a| s.read_dm32(a).unwrap()).collect()
}

/// Words of the reserve of [`resident_module`]'s instances.
pub const RESERVE: usize = 96;

/// The driver of [`resident_module`]: `h(n, x, x2, t, t2, c)`.
const RESIDENT: &str = "func @i(ptr.dm noalias ALL, f32) export init reserve %0 WORDS RESERVE {
bb0(%0: ptr.dm, %1: f32):
  %2: i32 = const 0
  %3: ptr.dm = ptradd %0, %2
  store %3, %1
  %4: i32 = const 1
  %5: ptr.dm = ptradd %0, %4
  store %5, %1
  ret
}
func @h(i32, ptr.pm, ptr.pm, f32, f32, f32) export {
bb0(%0: i32, %1: ptr.pm, %2: ptr.pm, %3: f32, %4: f32, %5: f32):
  %6: ptr.dm = addr @d
  %7: ptr.dm = addr @d2
  %8: ptr.dm = addr @y
  %9: ptr.dm = addr @y2
  call @f(%6, %0, %1, %8, %3)
  call @f(%7, %0, %2, %9, %4)
  call @i(%6, %5)
  %10: ptr.pm = ptradd %1, %0
  %11: ptr.dm = ptradd %8, %0
  %12: i32 = const 1
  call @f(%6, %12, %10, %11, %3)
  %13: i32 = add %0, %12
  %14: ptr.pm = ptradd %1, %13
  %15: ptr.dm = ptradd %8, %13
  call @f(%6, %0, %14, %15, %3)
  %16: ptr.pm = ptradd %2, %0
  %17: ptr.dm = ptradd %9, %0
  call @f(%7, %0, %16, %17, %4)
  call @s(%6)
  call @s(%7)
  ret
}
func @s(ptr.dm noalias ALL) export init reserve %0 WORDS RESERVE {
bb0(%0: ptr.dm):
  ret
}
";

// TRLC-LINKS: REQ-TC-869
/// The pair program with a reserve of [`RESERVE`] words after each instance's
/// `5 * BANDS` (`f` states it), an `init` function `i(d, c)` that sets the first two
/// bands' coefficients to `c`, and `h(n, x, x2, t, t2, c)`: `n` samples of `d` and of
/// `d2`, then `i(d, c)`, one sample of `d` (a call the kernel does not take), `n` more of
/// `d` and `n` more of `d2`, then `s(d)` and `s(d2)`: an `init` function that does nothing
/// as written, through which the words are read as the reserve fact says (a kernel that
/// keeps words gives them back there, docs/design/clocking.md 4.31). A kernel whose
/// instance stays in the reserve keeps table
/// words from call to call: it has to see the new coefficients and the modes the one
/// sample changed.
pub fn resident_module() -> sir::Module {
    resident_module_with(0)
}

/// Words of the part in program memory of [`pm_module`]'s instances.
pub const RESERVE_PM: usize = 64;

// TRLC-LINKS: REQ-TC-930
/// [`resident_module`] whose reserve has a part of [`RESERVE_PM`] words in program memory
/// (`pm AT WORDS`, docs/design/clocking.md 4.18): each instance has one word more after its
/// reserve, which `h` sets to the address of the instance's own block in program memory
/// (`dp`, `d2p`) before any other call.
pub fn pm_module() -> sir::Module {
    resident_module_with(RESERVE_PM)
}

// TRLC-LINKS: REQ-TC-1008
/// [`resident_module`] whose `i` is not an `init` function: the coefficients it sets are
/// words other code changes, so the table words that read them are watched
/// (`SIR_CLOCK_WATCH`) or refilled on every call.
pub fn watched_module() -> sir::Module {
    let t = resident_text(0).replacen(" export init reserve", " export reserve", 1);
    sir::parse_module(&t).unwrap_or_else(|e| panic!("{e}"))
}

// TRLC-LINKS: REQ-TC-1170
/// [`resident_module`] whose `s` is not an `init` function: the words are read after the
/// calls with no `init` function first, as a program that does not follow the reserve
/// fact's contract of docs/design/clocking.md 4.31 reads them. A kernel that writes its
/// record through (4.40) leaves them current.
pub fn open_module() -> sir::Module {
    let t = resident_text(0);
    let at = t.rfind(" export init reserve").expect("s");
    let t = format!(
        "{} export reserve{}",
        &t[..at],
        &t[at + " export init reserve".len()..]
    );
    sir::parse_module(&t).unwrap_or_else(|e| panic!("{e}"))
}

// TRLC-LINKS: REQ-TC-1170
/// [`watched_module`] whose `i` (not an `init` function) also sets each band's words
/// `BANDS..3 * BANDS` (the filters' states) to its coefficient: another function than the
/// loop and the `init` functions changes words of the hot path, so a kernel copies its
/// record in on every call (docs/design/clocking.md 4.40).
pub fn writer_module() -> sir::Module {
    let t = resident_text(0).replacen(" export init reserve", " export reserve", 1);
    let stores: String = (BANDS..3 * BANDS)
        .map(|w| {
            format!(
                "  %{0}: i32 = const {w}\n  %{1}: ptr.dm = ptradd %0, %{0}\n  store %{1}, %1\n",
                100 + 2 * w,
                101 + 2 * w
            )
        })
        .collect();
    let at = "  store %5, %1\n  ret\n";
    assert!(t.contains(at), "i's last store");
    let t = t.replacen(at, &format!("  store %5, %1\n{stores}  ret\n"), 1);
    sir::parse_module(&t).unwrap_or_else(|e| panic!("{e}"))
}

// TRLC-LINKS: REQ-TC-869, REQ-TC-930
/// [`resident_module`], with a part of `pm` words in program memory when `pm > 0`.
fn resident_module_with(pm: usize) -> sir::Module {
    sir::parse_module(&resident_text(pm)).unwrap_or_else(|e| panic!("{e}"))
}

// TRLC-LINKS: REQ-TC-869, REQ-TC-930
/// The text of [`resident_module_with`].
fn resident_text(pm: usize) -> String {
    let words = 5 * BANDS;
    let at = words + RESERVE;
    let all = at + usize::from(pm > 0);
    let zeros = ", 0x0".repeat(all - words);
    let mut t = text("pm", true).replacen(
        &format!("func @f(ptr.dm noalias {words},"),
        &format!("func @f(ptr.dm noalias {all},"),
        1,
    );
    let part = match pm {
        0 => String::new(),
        n => format!(" pm {at} {n}"),
    };
    t = t.replacen(
        ") export range",
        &format!(") export reserve %0 {words} {RESERVE}{part} range"),
        1,
    );
    let pos = t.find("global @d: dm ").expect("the instance");
    let end = pos + t[pos..].find("]\n").expect("its words");
    t = format!("{}{zeros}{}", &t[..end], &t[end..]);
    t = t.replacen(
        &format!("global @d: dm {words} "),
        &format!("global @d: dm {all} "),
        1,
    );
    let mut st = vec![0u32; all];
    for (b, c) in [0.25f32, -0.5, 0.5].iter().enumerate() {
        st[b] = c.to_bits();
    }
    let second = format!(
        "global @d2: dm {all} = [{}]\nglobal @y2: dm {BLOCK}\n",
        hex(st)
    );
    let driver = RESIDENT
        .replace("ALL", &all.to_string())
        .replace("WORDS", &words.to_string())
        .replace("RESERVE", &format!("{RESERVE}{part}"));
    let (parts, driver) = pm_parts(driver, (at, pm));
    t + &second + &parts + &driver
}

// TRLC-LINKS: REQ-TC-930
/// The blocks in program memory of [`pm_module`]'s two instances (`pm` words each, none
/// when 0) and `driver` with `h` storing their addresses in word `at` of the instances.
fn pm_parts(driver: String, (at, pm): (usize, usize)) -> (String, String) {
    if pm == 0 {
        return (String::new(), driver);
    }
    let link = format!(
        "  %7: ptr.dm = addr @d2\n\
         \x20 %90: i32 = const {at}\n  %91: ptr.pm = addr @dp\n  %92: ptr.dm = ptradd %6, %90\n\
         \x20 store %92, %91\n  %93: ptr.pm = addr @d2p\n  %94: ptr.dm = ptradd %7, %90\n\
         \x20 store %94, %93\n"
    );
    (
        format!("global @dp: pm {pm}\nglobal @d2p: pm {pm}\n"),
        driver.replacen("  %7: ptr.dm = addr @d2\n", &link, 1),
    )
}

/// The coefficient `i` sets in the runs of [`resident_module`].
const RESIDENT_COEF: f32 = 0.75;

// TRLC-LINKS: REQ-TC-869
/// The arguments of `h(n, ..)` of [`resident_module`] with the input block at `x`.
fn resident_args(n: usize, x: u32) -> [Val; 6] {
    let [n, a, b, t, t2] = pair_args(n, x);
    [n, a, b, t, t2, Val::W(RESIDENT_COEF.to_bits())]
}

/// The words compared after a run of [`resident_module`]: each instance's words before its
/// reserve and both outputs.
const RESIDENT_WORDS: [(&str, usize); 4] = [
    ("d", 5 * BANDS),
    ("d2", 5 * BANDS),
    ("y", BLOCK),
    ("y2", BLOCK),
];

// TRLC-LINKS: REQ-TC-869
/// The words of [`RESIDENT_WORDS`] after `h(n, ..)` in the interpreter.
pub fn resident_want(n: usize) -> Vec<u32> {
    resident_want_of(&resident_module(), n)
}

// TRLC-LINKS: REQ-TC-869, REQ-TC-930
/// The words of [`RESIDENT_WORDS`] after `h(n, ..)` of `m` ([`resident_module`] or
/// [`pm_module`]) in the interpreter.
pub fn resident_want_of(m: &sir::Module, n: usize) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    let x = it.addr_of("x").unwrap();
    it.call("h", &resident_args(n, x)).unwrap();
    let read = |(g, n): &(&str, usize)| it.read_global(g, *n as u32).unwrap();
    RESIDENT_WORDS.iter().flat_map(read).collect()
}

// TRLC-LINKS: REQ-TC-869
/// The same words after the compiled `h(n, ..)` in the simulator.
pub fn resident_got(l: &simrun::Linked, n: usize) -> Vec<u32> {
    let m = resident_module();
    let tys = m.func("h").unwrap().sig.params.clone();
    let (words, nstack) = simrun::layout(&resident_args(n, l.sym("x")), &tys, 6);
    let (_, _, _, s) = simrun::run(l, &words, nstack).unwrap();
    let words = RESIDENT_WORDS
        .iter()
        .flat_map(|(g, n)| (0..*n as u32).map(|k| l.sym(g) + k));
    words.map(|a| s.read_dm32(a).unwrap()).collect()
}
