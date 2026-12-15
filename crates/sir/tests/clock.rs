// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Clocked sample bodies (`sir::clock`, docs/design/clocking.md): the guarded loop against
//! the original through the interpreter, on inputs with and without events.

use sir::{Space, Val};

/// `f` with the pass in its first form ([`sir::clock::Guard::plain`]), whatever the
/// settings' defaults are: these tests are about the stages they turn on themselves.
fn plain<T>(f: impl FnOnce() -> T) -> T {
    sir::clock::with_guard(sir::clock::Guard::plain(), f)
}

/// A sample loop over an instance of 8 words: a one-pole filter `y` (word 1, coefficient
/// word 0), a 0/1 mode word `armed` (word 4), a threshold (word 2), an event `armed && y >
/// thr` that disarms, latches `y + (float)(n' + 1)` into word 3 (a conditional store) and
/// resets the counter `n` (word 5); `y < -thr` arms again. The output is `latch + y`.
const LOOP: &str = "global @d: dm 8
global @x: dm 64
global @y: dm 64
func @f(ptr.dm noalias 8, i32, ptr.dm, ptr.dm) export range %0 4 1 0 1 {
bb0(%0: ptr.dm, %1: i32, %2: ptr.dm, %3: ptr.dm):
  %4: i32 = const 0
  br bb1(%4)
bb1(%5: i32):
  %6: i1 = cmp.lt %5, %1
  cbr %6, bb2(), bb5()
bb2():
  %7: ptr.dm = ptradd %2, %5
  %8: f32 = load %7
  %9: f32 = load %0
  %10: i32 = const 1
  %11: ptr.dm = ptradd %0, %10
  %12: f32 = load %11
  %13: f32 = mul %9, %12
  %14: f32 = add %13, %8
  store %11, %14
  %15: i32 = const 4
  %16: ptr.dm = ptradd %0, %15
  %17: i32 = load %16
  %18: i32 = const 2
  %19: ptr.dm = ptradd %0, %18
  %20: f32 = load %19
  %21: i1 = cmp.gt %14, %20
  %22: i32 = const 0
  %23: i1 = cmp.ne %17, %22
  %24: i1 = and %23, %21
  %25: f32 = neg %20
  %26: i1 = cmp.lt %14, %25
  %27: i32 = select %24, %22, %17
  %28: i32 = select %26, %10, %27
  store %16, %28
  %29: i32 = const 5
  %30: ptr.dm = ptradd %0, %29
  %31: i32 = load %30
  %32: i32 = add %31, %10
  %33: i32 = conv %24
  %34: i32 = sub %10, %33
  %35: i32 = mul %34, %32
  store %30, %35
  cbr %24, bb3(), bb4()
bb3():
  %36: i32 = const 3
  %37: ptr.dm = ptradd %0, %36
  %38: f32 = conv %32
  %39: f32 = add %14, %38
  store %37, %39
  br bb4()
bb4():
  %40: i32 = const 3
  %41: ptr.dm = ptradd %0, %40
  %42: f32 = load %41
  %43: f32 = add %42, %14
  %44: ptr.dm = ptradd %3, %5
  store %44, %43
  %45: i32 = add %5, %10
  br bb1(%45)
bb5():
  ret
}
";

/// [`LOOP`] parsed, and the same with `f` clocked (checked to verify).
fn modules() -> (sir::Module, sir::Module) {
    let m = sir::parse_module(LOOP).unwrap();
    let mut c = m.clone();
    let f = c.funcs.iter_mut().find(|f| f.name == "f").unwrap();
    assert!(plain(|| sir::clock::clock_loops(f)), "the loop qualifies");
    sir::verify_module(&c).unwrap();
    (m, c)
}

/// Runs `f` for 64 samples of a seeded input scaled by `gain`, threshold `thr`, starting
/// armed or not; returns the instance and the output words.
fn run(m: &sir::Module, (seed, gain, thr): (u32, f32, f32), armed: u32) -> (Vec<u32>, Vec<u32>) {
    let mut it = sir::Interp::new(m);
    let (d, x, y) = (
        it.addr_of("d").unwrap(),
        it.addr_of("x").unwrap(),
        it.addr_of("y").unwrap(),
    );
    let mut s = seed;
    for k in 0..64 {
        s = s.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let v = ((s >> 9) as f32 * (1.0 / 4_194_304.0) - 1.0) * gain;
        it.mem(Space::Dm).write(x + k, v.to_bits());
    }
    let init = [0.9f32.to_bits(), 0, thr.to_bits(), 0, armed, 7, 0, 0];
    for (k, w) in init.iter().enumerate() {
        it.mem(Space::Dm).write(d + k as u32, *w);
    }
    for _ in 0..2 {
        let args = [Val::W(d), Val::i32(32), Val::W(x), Val::W(y)];
        it.call("f", &args).unwrap();
    }
    (
        it.read_global("d", 8).unwrap(),
        it.read_global("y", 64).unwrap(),
    )
}

/// The cases: seeds, gains from "no event ever" to "events all the time", both modes.
fn cases() -> impl Iterator<Item = ((u32, f32, f32), u32)> {
    let gains = [0.01f32, 0.3, 1.0, 4.0];
    (1..12u32).flat_map(move |seed| {
        gains
            .into_iter()
            .flat_map(move |g| [0u32, 1].map(|a| ((seed * 7919, g, 0.5), a)))
    })
}

// TRLC-LINKS: REQ-TC-790, REQ-TC-791, REQ-TC-792, REQ-TC-793
#[test]
fn clocked_loop_matches_original() {
    let (m, c) = modules();
    let text = c.to_string();
    assert!(text.contains("cbr.p50"), "a guarded body:\n{text}");
    for (input, armed) in cases() {
        assert_eq!(
            run(&m, input, armed),
            run(&c, input, armed),
            "{input:?} armed {armed}"
        );
    }
}

// TRLC-LINKS: REQ-TC-792
/// Without one of its rows the guard misses events, and the results differ: the rows are
/// what makes the hot path exact.
#[test]
fn dropped_row_is_caught() {
    let (m, _) = modules();
    sir::opt::inject::set("clock_drop_row", true);
    let (_, bad) = modules();
    sir::opt::inject::set("clock_drop_row", false);
    let differs = cases().any(|(input, armed)| run(&m, input, armed) != run(&bad, input, armed));
    assert!(differs, "a guard without a row must change some result");
}

// TRLC-LINKS: REQ-TC-790
/// A loop with a call that may touch memory is left alone.
#[test]
fn loop_with_call_declines() {
    let src = LOOP
        .replace("global @d: dm 8", "extern func @g(i32)\nglobal @d: dm 8")
        .replace(
            "  %45: i32 = add %5, %10",
            "  call @g(%5)\n  %45: i32 = add %5, %10",
        );
    let mut m = sir::parse_module(&src).unwrap();
    let before = m.clone();
    let f = m.funcs.iter_mut().find(|f| f.name == "f").unwrap();
    assert!(!plain(|| sir::clock::clock_loops(f)));
    assert_eq!(m, before);
}

/// Numbered definitions of a loop body in the text form.
struct Body {
    text: String,
    next: u32,
}

impl Body {
    /// Adds `%N: ty = what` and returns `N`.
    fn def(&mut self, ty: &str, what: String) -> u32 {
        self.next += 1;
        self.text
            .push_str(&format!("  %{}: {ty} = {what}\n", self.next));
        self.next
    }

    /// The address of instance word `k`.
    fn word(&mut self, k: u32) -> u32 {
        let o = self.def("i32", format!("const {k}"));
        self.def("ptr.dm", format!("ptradd %0, %{o}"))
    }

    /// The filter `z` and the envelope `e` of the band at word `w` (coefficient bits
    /// `coef`): their (address, value) pairs.
    fn filter(&mut self, w: u32, coef: u32) -> [(u32, u32); 2] {
        self.filter_on(w, coef, 8)
    }

    /// [`Body::filter`] of value `%input` instead of the input sample.
    fn filter_on(&mut self, w: u32, coef: u32, input: u32) -> [(u32, u32); 2] {
        let pz = self.word(w);
        let z0 = self.def("f32", format!("load %{pz}"));
        let c = self.def("f32", format!("const {coef}"));
        let m = self.def("f32", format!("mul %{c}, %{z0}"));
        let z = self.def("f32", format!("add %{m}, %{input}"));
        let pe = self.word(w + 1);
        let e0 = self.def("f32", format!("load %{pe}"));
        let k = self.def("f32", format!("const {}", 0.99f32.to_bits()));
        let ke = self.def("f32", format!("mul %{k}, %{e0}"));
        let a = self.def("f32", format!("abs %{z}"));
        let e = self.def("f32", format!("max %{a}, %{ke}"));
        [(pz, z), (pe, e)]
    }

    /// The mode word (word `w`) with hysteresis on `z` and `e`, and the latch (word
    /// `w + 1`): their (address, value) pairs.
    fn mode(&mut self, w: u32, (z, e): (u32, u32)) -> [(u32, u32); 2] {
        let pm = self.word(w);
        let md = self.def("i32", format!("load %{pm}"));
        let zero = self.def("i32", "const 0".into());
        let on = self.def("i1", format!("cmp.ne %{md}, %{zero}"));
        let off = self.def("i1", format!("cmp.eq %{md}, %{zero}"));
        let half = self.def("f32", format!("const {}", 0.5f32.to_bits()));
        let he = self.def("f32", format!("mul %{half}, %{e}"));
        let lo = self.def("i1", format!("cmp.lt %{z}, %{he}"));
        let fz = self.def("f32", "const 0".into());
        let hi = self.def("i1", format!("cmp.gt %{z}, %{fz}"));
        let set = self.def("i1", format!("and %{off}, %{lo}"));
        let clr = self.def("i1", format!("and %{on}, %{hi}"));
        let one = self.def("i32", "const 1".into());
        let m1 = self.def("i32", format!("select %{set}, %{one}, %{md}"));
        let m2 = self.def("i32", format!("select %{clr}, %{zero}, %{m1}"));
        let pl = self.word(w + 1);
        let l0 = self.def("f32", format!("load %{pl}"));
        let l1 = self.def("f32", format!("select %{set}, %{z}, %{l0}"));
        let l2 = self.def("f32", format!("select %{clr}, %{e}, %{l1}"));
        [(pm, m2), (pl, l2)]
    }
}

/// A sample loop over `bands` bands of four instance words each: a one-pole filter `z`
/// (its own coefficient constant), an envelope `e`, a 0/1 mode word with hysteresis (set
/// when `z < 0.5 e`, cleared when `z > 0`) and a latch; the output is the sum of the
/// latches.
fn bands_loop(bands: u32) -> String {
    let mut b = Body {
        text: String::new(),
        next: 9,
    };
    let mut sum = None;
    let mut stores = Vec::new();
    for band in 0..bands {
        let coef = (0.5 + 0.1 * band as f32).to_bits();
        let ze = b.filter(4 * band, coef);
        let ml = b.mode(4 * band + 2, (ze[0].1, ze[1].1));
        stores.extend(ze.into_iter().chain(ml));
        let latch = ml[1].1;
        sum = Some(match sum {
            Some(s) => b.def("f32", format!("add %{s}, %{latch}")),
            None => latch,
        });
    }
    let po = b.def("ptr.dm", "ptradd %3, %5".into());
    let one = b.def("i32", "const 1".into());
    let step = b.def("i32", format!("add %5, %{one}"));
    stores.push((po, sum.expect("a band")));
    for (p, v) in stores {
        b.text.push_str(&format!("  store %{p}, %{v}\n"));
    }
    let n = 4 * bands;
    let ranges: Vec<String> = (0..bands)
        .map(|k| format!(" range %0 {} 1 0 1", 4 * k + 2))
        .collect();
    let head = format!(
        "global @d: dm {n}\nglobal @x: dm 64\nglobal @y: dm 64
func @f(ptr.dm noalias {n}, i32, ptr.dm, ptr.dm) export{} {{
bb0(%0: ptr.dm, %1: i32, %2: ptr.dm, %3: ptr.dm):
  %4: i32 = const 0
  br bb1(%4)
bb1(%5: i32):
  %6: i1 = cmp.lt %5, %1
  cbr %6, bb2(), bb3()
bb2():
  %7: ptr.dm = ptradd %2, %5
  %8: f32 = load %7
",
        ranges.join("")
    );
    format!("{head}{}  br bb1(%{step})\nbb3():\n  ret\n}}\n", b.text)
}

// TRLC-LINKS: REQ-TC-798
/// Four bands that differ in a constant: their filters and their envelopes are two classes
/// of four units, paired into two lane pairs each; the constant is a table entry and the
/// paired words are four words apart.
#[test]
fn bands_pair_into_lanes() {
    let m = sir::parse_module(&bands_loop(4)).unwrap();
    sir::verify_module(&m).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    let reports = plain(|| sir::clock::lane_reports(f));
    let [r] = reports.as_slice() else {
        panic!("one clocked loop: {reports:?}");
    };
    assert_eq!(r.classes[..2], [4, 4], "{r:?}");
    assert_eq!(r.pairs, 4, "{r:?}");
    assert_eq!(r.paired_ops, 2 * (2 + 3), "{r:?}");
    assert_eq!(
        r.neighbours,
        vec![(0, 4), (1, 5), (8, 12), (9, 13)],
        "{r:?}"
    );
}

/// [`bands_loop`]`(1)` with a filter before the band's: the band filters that filter's
/// output (words 0, 1: the first filter; 4 to 7: the band).
fn cascade_loop() -> String {
    let text = bands_loop(1);
    let mut b = Body {
        text: String::new(),
        next: 200,
    };
    let first = b.filter(0, 0.25f32.to_bits());
    let ze = b.filter_on(4, 0.5f32.to_bits(), first[0].1);
    let ml = b.mode(6, (ze[0].1, ze[1].1));
    let po = b.def("ptr.dm", "ptradd %3, %5".into());
    let one = b.def("i32", "const 1".into());
    let step = b.def("i32", format!("add %5, %{one}"));
    let stores = first.into_iter().chain(ze).chain(ml);
    for (p, v) in stores.chain([(po, ml[1].1)]) {
        b.text.push_str(&format!("  store %{p}, %{v}\n"));
    }
    let head = text.split("  %8: f32 = load %7\n").next().unwrap();
    let head = head
        .replace("dm 4\n", "dm 8\n")
        .replace("noalias 4,", "noalias 8,");
    let head = head.replace("range %0 2 1 0 1", "range %0 6 1 0 1");
    format!(
        "{head}  %8: f32 = load %7\n{}  br bb1(%{step})\nbb3():\n  ret\n}}\n",
        b.text
    )
}

// TRLC-LINKS: REQ-TC-832
/// Two filters of one class in series cannot be the lanes of one iteration. The first is
/// computed from the input sample and its own word only, so it may run one iteration
/// ahead: the two are a skew pair and one ALU statement serves both.
#[test]
fn a_cascade_pairs_across_iterations() {
    let m = sir::parse_module(&cascade_loop()).unwrap();
    sir::verify_module(&m).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    let reports = plain(|| sir::clock::lane_reports(f));
    let [r] = reports.as_slice() else {
        panic!("one clocked loop: {reports:?}");
    };
    assert_eq!(r.skew.len(), 1, "{r:?}");
    assert_eq!(r.skew_alu + 1, r.alu, "the filters' add: {r:?}");
    // Without the series connection there is nothing to skew.
    let m = sir::parse_module(&bands_loop(3)).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    let r = plain(|| sir::clock::lane_reports(f))
        .pop()
        .expect("a clocked loop");
    assert!(r.skew.is_empty() && r.skew_alu == r.alu, "{r:?}");
}

// TRLC-LINKS: REQ-TC-798
/// An odd band has no partner: its operations stay a single lane.
#[test]
fn odd_band_stays_alone() {
    let m = sir::parse_module(&bands_loop(3)).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
    let r = plain(|| sir::clock::lane_reports(f))
        .pop()
        .expect("a clocked loop");
    assert_eq!(r.pairs, 2, "{r:?}");
    assert!(r.lone_ops >= 2 + 3, "{r:?}");
    assert_eq!(r.neighbours, vec![(0, 4), (1, 5)], "{r:?}");
}

// TRLC-LINKS: REQ-TC-839
/// The rest of the exact iteration after the hot one, for the bands and for the cascade.
#[test]
fn rest_after_the_hot_iteration() {
    for text in [bands_loop(3), cascade_loop()] {
        let m = sir::parse_module(&text).unwrap();
        let f = m.funcs.iter().find(|f| f.name == "f").unwrap();
        let r = plain(|| sir::clock::residual_reports(f))
            .pop()
            .expect("a clocked loop");
        eprintln!("{r:?}");
        // The hot path stores some of the words; the rest writes the others and none
        // of the hot operations again.
        assert!(r.hot_words > 0 && r.hot_words < r.exact_words, "{r:?}");
        assert!(r.writes.len() >= r.exact_words - r.hot_words, "{r:?}");
        assert!(r.own_ops > 0 && r.reread > 0, "{r:?}");
        // What it needs of the words the hot path overwrote is a frame word each.
        assert!(r.frame.len() <= r.hot_words, "{r:?}");
    }
}
