// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Skew-pair kernel descriptions and bindings (`SIR_CLOCK_SKEW=1|2`, REQ-TC-832, REQ-TC-835):
//! verifies off-by-default byte-identity, call-guard identity, mode-1 (tail-1, no `lane=y`)
//! vs mode-2 (tail-2 pre-merged `REC.m0`), lazy gating (`SIR_CLOCK_SKEW_LAZY=1`), `sharc-ksyn`
//! parse + check acceptance, fast-fire + conditional dirty-word snapshot binding (via stub
//! maker + `sir::Interp`), and one real end-to-end synthesis + validate + assemble on a small
//! cascade loop (no SHARC simulator execution).

use sharc_isa::target::Cpu;
use sir::clock::{Bound, Guard, KernelDesc, Request, TableWord};
use std::collections::BTreeMap;

/// Minimal SSA text emitter for test SIR bodies.
struct Emit {
    out: String,
    next: u32,
}

impl Emit {
    fn new(next: u32) -> Self {
        Self {
            out: String::new(),
            next,
        }
    }

    fn def(&mut self, ty: &str, rhs: String) -> u32 {
        let v = self.next;
        self.next += 1;
        self.out.push_str(&format!("  %{v}: {ty} = {rhs}\n"));
        v
    }

    fn store(&mut self, p: u32, v: u32) {
        self.out.push_str(&format!("  store %{p}, %{v}\n"));
    }

    fn hyst(
        &mut self,
        (p_mode, p_latch): (u32, u32),
        (z, e): (u32, u32),
        (c0, c1, f0, fhalf): (u32, u32, u32, u32),
    ) -> u32 {
        let md = self.def("i32", format!("load %{p_mode}"));
        let on = self.def("i1", format!("cmp.ne %{md}, %{c0}"));
        let off = self.def("i1", format!("cmp.eq %{md}, %{c0}"));
        let he = self.def("f32", format!("mul %{fhalf}, %{e}"));
        let lo = self.def("i1", format!("cmp.lt %{z}, %{he}"));
        let hi = self.def("i1", format!("cmp.gt %{z}, %{f0}"));
        let set = self.def("i1", format!("and %{off}, %{lo}"));
        let clr = self.def("i1", format!("and %{on}, %{hi}"));
        let m1 = self.def("i32", format!("select %{set}, %{c1}, %{md}"));
        let m2 = self.def("i32", format!("select %{clr}, %{c0}, %{m1}"));
        self.store(p_mode, m2);
        let l0 = self.def("f32", format!("load %{p_latch}"));
        let l1 = self.def("f32", format!("select %{set}, %{z}, %{l0}"));
        let l2 = self.def("f32", format!("select %{clr}, %{e}, %{l1}"));
        self.store(p_latch, l2);
        l2
    }
}

/// Tracker-like SIR module:
/// - `w0`: HP core (`z0 = a0 * w0 + x`)
/// - HP tail shared unit (`hp = x - (b0 * z0 + c0 * w0)`, pulled into `A` by `ahead_closure`)
/// - `w10`: E1 (`z1 = a1 * w10 + hp`, skew partner of HP -> `REC.f0` in mode 1, `REC.m0` in mode 2)
/// - `w2`, `w3`: paired bands A & B (`zA`, `zB` filtering `hp`) + envelopes (`w4`, `w5`)
/// - `w6`, `w7`: paired modes A & B; `w8`, `w9`: paired latches A & B
/// - `w14`: E2 (`z2 = a2 * w14 + z1`, single unit reading partner E1's lane x via `fsel.ne`)
/// - `w11`: E2 envelope; `w12`: E2 mode; `w13`: E2 latch
/// - `w16..w22`: fixed unstored filter coefficients; reserve at `w32..w152`.
fn trk_like_module() -> sir::Module {
    let half = 0.5f32.to_bits();
    let decay = 0.99f32.to_bits();
    let mut pre = Emit::new(4);
    let c0 = pre.def("i32", "const 0".into());
    let c1 = pre.def("i32", "const 1".into());
    let f0 = pre.def("f32", "const 0".into());
    let fhalf = pre.def("f32", format!("const {half}"));
    let fdecay = pre.def("f32", format!("const {decay}"));
    let mut ptr = [0u32; 24];
    for (w, slot) in ptr.iter_mut().enumerate() {
        let k = pre.def("i32", format!("const {w}"));
        *slot = pre.def("ptr.dm", format!("ptradd %0, %{k}"));
    }

    let ind = pre.next;
    let cond = ind + 1;
    let mut b = Emit::new(ind + 2);
    let px = b.def("ptr.pm", format!("ptradd %2, %{ind}"));
    let x = b.def("f32", format!("load %{px}"));
    let a0 = b.def("f32", format!("load %{}", ptr[16]));
    let w0 = b.def("f32", format!("load %{}", ptr[0]));
    let m0 = b.def("f32", format!("mul %{a0}, %{w0}"));
    let z0 = b.def("f32", format!("add %{m0}, %{x}"));
    b.store(ptr[0], z0);
    let b0 = b.def("f32", format!("load %{}", ptr[17]));
    let c0w = b.def("f32", format!("load %{}", ptr[18]));
    let t1 = b.def("f32", format!("mul %{b0}, %{z0}"));
    let t2 = b.def("f32", format!("mul %{c0w}, %{w0}"));
    let t3 = b.def("f32", format!("add %{t1}, %{t2}"));
    let hp = b.def("f32", format!("sub %{x}, %{t3}"));
    let a1 = b.def("f32", format!("load %{}", ptr[19]));
    let w1 = b.def("f32", format!("load %{}", ptr[10]));
    let m1 = b.def("f32", format!("mul %{a1}, %{w1}"));
    let z1 = b.def("f32", format!("add %{m1}, %{hp}"));
    b.store(ptr[10], z1);
    let a_a = b.def("f32", format!("load %{}", ptr[20]));
    let wa = b.def("f32", format!("load %{}", ptr[2]));
    let ma = b.def("f32", format!("mul %{a_a}, %{wa}"));
    let za = b.def("f32", format!("add %{ma}, %{hp}"));
    b.store(ptr[2], za);
    let a_b = b.def("f32", format!("load %{}", ptr[21]));
    let wb = b.def("f32", format!("load %{}", ptr[3]));
    let mb = b.def("f32", format!("mul %{a_b}, %{wb}"));
    let zb = b.def("f32", format!("add %{mb}, %{hp}"));
    b.store(ptr[3], zb);
    let e40 = b.def("f32", format!("load %{}", ptr[4]));
    let e4d = b.def("f32", format!("mul %{fdecay}, %{e40}"));
    let aza = b.def("f32", format!("abs %{za}"));
    let ea = b.def("f32", format!("max %{aza}, %{e4d}"));
    b.store(ptr[4], ea);
    let e50 = b.def("f32", format!("load %{}", ptr[5]));
    let e5d = b.def("f32", format!("mul %{fdecay}, %{e50}"));
    let azb = b.def("f32", format!("abs %{zb}"));
    let eb = b.def("f32", format!("max %{azb}, %{e5d}"));
    b.store(ptr[5], eb);
    let a2 = b.def("f32", format!("load %{}", ptr[22]));
    let w14 = b.def("f32", format!("load %{}", ptr[14]));
    let m2 = b.def("f32", format!("mul %{a2}, %{w14}"));
    let z2 = b.def("f32", format!("add %{m2}, %{z1}"));
    b.store(ptr[14], z2);
    let e110 = b.def("f32", format!("load %{}", ptr[11]));
    let e11d = b.def("f32", format!("mul %{fdecay}, %{e110}"));
    let az2 = b.def("f32", format!("abs %{z2}"));
    let e2 = b.def("f32", format!("max %{az2}, %{e11d}"));
    b.store(ptr[11], e2);
    let la = b.hyst((ptr[6], ptr[8]), (za, ea), (c0, c1, f0, fhalf));
    let lb = b.hyst((ptr[7], ptr[9]), (zb, eb), (c0, c1, f0, fhalf));
    let le = b.hyst((ptr[12], ptr[13]), (z2, e2), (c0, c1, f0, fhalf));
    let s1 = b.def("f32", format!("add %{la}, %{lb}"));
    let s2 = b.def("f32", format!("add %{s1}, %{le}"));
    let po = b.def("ptr.dm", format!("ptradd %3, %{ind}"));
    b.store(po, s2);
    let ni = b.def("i32", format!("add %{ind}, %{c1}"));
    b.out.push_str(&format!("  br bb1(%{ni})\n"));

    let text = format!(
        "global @d: dm 160\nglobal @x: pm 64\nglobal @y: dm 64\n\
         func @step(ptr.dm noalias 160, i32, ptr.pm, ptr.dm) export \
         range %0 6 2 0 1 range %0 12 1 0 1 reserve %0 32 120 {{\n\
         bb0(%0: ptr.dm, %1: i32, %2: ptr.pm, %3: ptr.dm):\n\
         {}  br bb1(%{c0})\n\
         bb1(%{ind}: i32):\n\
         \x20 %{cond}: i1 = cmp.lt %{ind}, %1\n\
         \x20 cbr %{cond}, bb2(), bb3()\n\
         bb2():\n\
         {}\
         bb3():\n  ret\n}}\n",
        pre.out, b.out
    );
    let m = sir::parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    m
}

/// Tiny two-stage filter cascade (`w0` -> `w1`, skew pair) directly feeding two paired
/// envelopes (`w2`, `w3`) and paired modes/latches (`w4..w7`, 2-test fold
/// `@ob_d679a76130000c0e`). Input stream `@x` is in `pm`, keeping real `sharc-ksyn`
/// synthesis + symbolic validation well under 1 minute even in debug builds.
fn direct_cascade_module() -> sir::Module {
    let half = 0.5f32.to_bits();
    let decay = 0.99f32.to_bits();
    let mut pre = Emit::new(4);
    let c0 = pre.def("i32", "const 0".into());
    let c1 = pre.def("i32", "const 1".into());
    let f0 = pre.def("f32", "const 0".into());
    let fhalf = pre.def("f32", format!("const {half}"));
    let fdecay = pre.def("f32", format!("const {decay}"));
    let mut ptr = [0u32; 14];
    for (w, slot) in ptr.iter_mut().enumerate() {
        let k = pre.def("i32", format!("const {w}"));
        *slot = pre.def("ptr.dm", format!("ptradd %0, %{k}"));
    }

    let ind = pre.next;
    let cond = ind + 1;
    let mut b = Emit::new(ind + 2);
    let px = b.def("ptr.pm", format!("ptradd %2, %{ind}"));
    let x = b.def("f32", format!("load %{px}"));
    // Stage 1 (w0) -> Stage 2 (w1) skew pair (a0 = w10, a1 = w11).
    let a0 = b.def("f32", format!("load %{}", ptr[10]));
    let w0 = b.def("f32", format!("load %{}", ptr[0]));
    let m0 = b.def("f32", format!("mul %{a0}, %{w0}"));
    let z0 = b.def("f32", format!("add %{m0}, %{x}"));
    b.store(ptr[0], z0);
    let a1 = b.def("f32", format!("load %{}", ptr[11]));
    let w1 = b.def("f32", format!("load %{}", ptr[1]));
    let m1 = b.def("f32", format!("mul %{a1}, %{w1}"));
    let z1 = b.def("f32", format!("add %{m1}, %{z0}"));
    b.store(ptr[1], z1);
    // Two scaled taps (w12, w13) + paired envelopes (w2, w3) + paired modes/latches (w4..w7).
    let ga = b.def("f32", format!("load %{}", ptr[12]));
    let za = b.def("f32", format!("mul %{ga}, %{z1}"));
    let gb = b.def("f32", format!("load %{}", ptr[13]));
    let zb = b.def("f32", format!("mul %{gb}, %{z1}"));
    let e20 = b.def("f32", format!("load %{}", ptr[2]));
    let e2d = b.def("f32", format!("mul %{fdecay}, %{e20}"));
    let aza = b.def("f32", format!("abs %{za}"));
    let ea = b.def("f32", format!("max %{aza}, %{e2d}"));
    b.store(ptr[2], ea);
    let e30 = b.def("f32", format!("load %{}", ptr[3]));
    let e3d = b.def("f32", format!("mul %{fdecay}, %{e30}"));
    let azb = b.def("f32", format!("abs %{zb}"));
    let eb = b.def("f32", format!("max %{azb}, %{e3d}"));
    b.store(ptr[3], eb);
    let la = b.hyst((ptr[4], ptr[6]), (za, ea), (c0, c1, f0, fhalf));
    let lb = b.hyst((ptr[5], ptr[7]), (zb, eb), (c0, c1, f0, fhalf));
    let sum = b.def("f32", format!("add %{la}, %{lb}"));
    let po = b.def("ptr.dm", format!("ptradd %3, %{ind}"));
    b.store(po, sum);
    let ni = b.def("i32", format!("add %{ind}, %{c1}"));
    b.out.push_str(&format!("  br bb1(%{ni})\n"));

    let text = format!(
        "global @d: dm 160\nglobal @x: pm 64\nglobal @y: dm 64\n\
         func @step(ptr.dm noalias 160, i32, ptr.pm, ptr.dm) export \
         range %0 4 2 0 1 reserve %0 32 120 {{\n\
         bb0(%0: ptr.dm, %1: i32, %2: ptr.pm, %3: ptr.dm):\n\
         {}  br bb1(%{c0})\n\
         bb1(%{ind}: i32):\n\
         \x20 %{cond}: i1 = cmp.lt %{ind}, %1\n\
         \x20 cbr %{cond}, bb2(), bb3()\n\
         bb2():\n\
         {}\
         bb3():\n  ret\n}}\n",
        pre.out, b.out
    );
    let m = sir::parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    m
}

/// Direct cascade feeding three lazy bands (exact proven counter/latch shape from
/// `clockk_sim::lazy_sim_module`, so every obligation is in the committed ledger and
/// `SIR_CLOCK_LAZY=1` produces `plan.has_lazy() == true`).
fn lazy_cascade_module() -> sir::Module {
    let mut ptrs = String::new();
    for w in 0..28usize {
        let (kc, kp) = (10 + 2 * w, 11 + 2 * w);
        ptrs.push_str(&format!(
            "  %{kc}: i32 = const {w}\n  %{kp}: ptr.dm = ptradd %0, %{kc}\n"
        ));
    }
    let mut bands = String::new();
    for b in 0..3usize {
        let v = |k: usize| 100 + 40 * b + k;
        let p = |w: usize| 11 + 2 * (3 * w + b);
        let (v0, v1, v2, v3, v4, v5, v6) = (v(0), v(1), v(2), v(3), v(4), v(5), v(6));
        let (v7, v8, v9, v10, v11, v12) = (v(7), v(8), v(9), v(10), v(11), v(12));
        let (v13, v14, v15, v16, v17, v18) = (v(13), v(14), v(15), v(16), v(17), v(18));
        let (v19, v20, v21, v22, v23, v24) = (v(19), v(20), v(21), v(22), v(23), v(24));
        let (v25, v26, v27, v28, v29, v33) = (v(25), v(26), v(27), v(28), v(29), v(33));
        let (p0, p1, p2, p3) = (p(0), p(1), p(2), p(3));
        let (p4, p5, p6, p7) = (p(4), p(5), p(6), p(7));
        let sum_in = if b == 0 {
            "%84".to_string()
        } else {
            format!("%{}", 100 + 40 * (b - 1) + 33)
        };
        let out_store = if b == 2 {
            format!(
                "  %{}: ptr.dm = ptradd %3, %70\n  store %{}, %{v33}\n",
                v(34),
                v(34)
            )
        } else {
            String::new()
        };
        bands.push_str(&format!(
            "  %{v0}: f32 = load %{p0}\n  %{v1}: f32 = load %{p1}\n  %{v2}: f32 = mul %{v0}, %{v1}\n\
             \x20 %{v3}: f32 = add %{v2}, %83\n  store %{p1}, %{v3}\n\
             \x20 %{v4}: f32 = load %{p2}\n  %{v5}: f32 = mul %6, %{v4}\n  %{v6}: f32 = max %84, %{v5}\n\
             \x20 store %{p2}, %{v6}\n  %{v7}: i32 = load %{p3}\n  %{v8}: i1 = cmp.eq %{v7}, %4\n\
             \x20 %{v9}: i1 = cmp.ne %{v7}, %4\n  %{v10}: f32 = mul %7, %{v6}\n\
             \x20 %{v11}: i1 = cmp.lt %{v3}, %{v10}\n  %{v12}: i1 = and %{v8}, %{v11}\n\
             \x20 %{v13}: i1 = cmp.gt %{v3}, %8\n  %{v14}: i1 = and %{v9}, %{v13}\n\
             \x20 %{v15}: i32 = select %{v12}, %5, %{v7}\n  %{v16}: i32 = select %{v14}, %4, %{v15}\n\
             \x20 store %{p3}, %{v16}\n\
             \x20 %{v17}: i32 = load %{p4}\n  %{v18}: i32 = add %{v17}, %5\n  %{v19}: i32 = conv %{v14}\n\
             \x20 %{v20}: i32 = sub %5, %{v19}\n  %{v21}: i32 = mul %{v20}, %{v18}\n\
             \x20 store %{p4}, %{v21}\n  %{v22}: f32 = load %{p5}\n  %{v23}: f32 = load %{p7}\n\
             \x20 %{v24}: f32 = select %{v14}, %{v6}, %{v23}\n  store %{p7}, %{v24}\n\
             \x20 %{v25}: f32 = conv %{v21}\n  %{v26}: i1 = cmp.lt %{v25}, %{v22}\n\
             \x20 %{v27}: i1 = and %{v9}, %{v26}\n  %{v28}: f32 = load %{p6}\n\
             \x20 %{v29}: f32 = select %{v27}, %{v24}, %{v28}\n  store %{p6}, %{v29}\n\
             \x20 %{v33}: f32 = add {sum_in}, %{v29}\n{out_store}"
        ));
    }
    // Two-stage cascade (w24 -> w26, coeffs w25, w27; ptrs %59/%61/%63/%65) ahead of bands.
    let cascade = "\
  %76: f32 = load %61\n  %77: f32 = load %59\n  %78: f32 = mul %76, %77\n\
  %79: f32 = add %78, %73\n  store %59, %79\n\
  %80: f32 = load %65\n  %81: f32 = load %63\n  %82: f32 = mul %80, %81\n\
  %83: f32 = add %82, %79\n  store %63, %83\n  %84: f32 = abs %83\n";
    let text = format!(
        "global @d: dm 160\nglobal @x: pm 64\nglobal @y: dm 64\n\
         func @step(ptr.dm noalias 160, i32, ptr.pm noalias 64, ptr.dm noalias 64) export \
         range %0 9 3 0 1 reserve %0 32 120 {{\n\
         bb0(%0: ptr.dm, %1: i32, %2: ptr.pm, %3: ptr.dm):\n\
         \x20 %4: i32 = const 0\n  %5: i32 = const 1\n  %6: f32 = const 1065185444\n\
         \x20 %7: f32 = const 1056964608\n  %8: f32 = const 0\n{ptrs}  br bb1(%4)\n\
         bb1(%70: i32):\n  %71: i1 = cmp.lt %70, %1\n  cbr %71, bb2(), bb3()\n\
         bb2():\n  %72: ptr.pm = ptradd %2, %70\n  %73: f32 = load %72\n\
         {cascade}{bands}  %75: i32 = add %70, %5\n  br bb1(%75)\nbb3():\n  ret\n}}\n"
    );
    let m = sir::parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    m
}

fn exit_record_guard(fire: bool, fast_fire: Option<bool>) -> Guard {
    Guard {
        fire,
        exit: true,
        force: Some(false),
        freeze: Some(false),
        record: Some(true),
        pm: Some(false),
        hoist: Some(false),
        deadline: Some(false),
        fast_fire,
        lazy: Some(false),
    }
}

/// Fast deterministic stub kernel maker (no `sharc-ksyn` search): lays out every `REC.*`
/// object and `TAB.*` entry from `req.desc` in DM words of the reserve so binding, split
/// proofs, fast-fire `A(k + 1)` emission, redirect, and conditional dirty-word snapshots can
/// be tested and interpreted in milliseconds.
fn stub_make(req: &Request) -> Result<Bound, String> {
    let mut rec_places: BTreeMap<String, (u32, bool)> = BTreeMap::new();
    let mut next_word = 0u32;
    for line in req.desc.ksd.lines() {
        if let Some(name) = line.strip_prefix("obj REC.") {
            rec_places.insert(name.trim().to_string(), (next_word, false));
            next_word += 2;
        }
    }
    let record: Vec<(u32, bool)> = req
        .desc
        .record
        .iter()
        .map(|(x, _)| rec_places[&format!("w{x}")])
        .collect();
    let int_tabs: std::collections::BTreeSet<String> = req
        .desc
        .ksd
        .lines()
        .filter_map(|l| {
            let rest = l.strip_prefix("obj TAB.")?;
            let (name, tail) = rest.split_once(' ')?;
            tail.split_whitespace()
                .any(|t| t == "int")
                .then(|| name.to_string())
        })
        .collect();
    let mut tables = Vec::new();
    for (name, x, y) in &req.desc.table {
        let int = int_tabs.contains(name);
        tables.push(TableWord {
            word: next_word,
            pm: false,
            value: Some(x.clone()),
            int,
        });
        tables.push(TableWord {
            word: next_word + 1,
            pm: false,
            value: Some(y.clone()),
            int,
        });
        next_word += 2;
    }
    let elapsed_word = req.desc.has_elapsed.then(|| {
        let w = next_word;
        next_word += 1;
        w
    });
    let resident = req
        .reserve
        .is_some_and(|(_, avail)| u64::from(next_word) < u64::from(avail));
    Ok(Bound {
        kernel: "_step_hot".into(),
        inst_words: next_word,
        tables,
        pm_words: 0,
        min_count: 2,
        resident,
        record,
        rec_places,
        elapsed_word,
        asm: ".global _step_hot;\n_step_hot:\n  RTS;\n".into(),
    })
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// Mode 1 (default tail-1, no `lane=y` record store) and mode 2 (tail-2 `REC.m0`) parse and
/// pass `sharc-ksyn`'s checker; skew is off by default, stays unskewed on call guards, and
/// declines lazy plans unless `SIR_CLOCK_SKEW_LAZY=1`.
#[test]
fn skew_descriptions_parse_and_check_in_ksyn() {
    for (tag, mut m) in [
        ("trk_like", trk_like_module()),
        ("direct_cascade", direct_cascade_module()),
    ] {
        sir::clock::survey(&mut m);
        let g_exit = exit_record_guard(false, None);
        let off = KernelDesc::with_skew(false, || sharc_cc::clockk::descriptions(&m, g_exit));
        let default = sharc_cc::clockk::descriptions(&m, g_exit);
        assert_eq!(off, default, "{tag}: skew must be off by default");
        assert_eq!(off.len(), 1);
        assert!(
            !off[0].contains("REC.f0") && !off[0].contains("REC.m0"),
            "{tag}: unskewed must have no skew objects"
        );

        // Call guard must stay byte-identical for both skew modes.
        let mut g_call = g_exit;
        g_call.exit = false;
        let call_off = KernelDesc::with_skew(false, || sharc_cc::clockk::descriptions(&m, g_call));
        for mode in [1u8, 2] {
            let call_on =
                KernelDesc::with_skew_mode(mode, || sharc_cc::clockk::descriptions(&m, g_call));
            assert_eq!(
                call_off, call_on,
                "{tag} mode {mode}: call guard must stay unskewed"
            );
        }

        // Mode 1 (default `SIR_CLOCK_SKEW=1`): tail-1, REC.f0, no REC.m0, no `lane=y` store.
        let m1 = KernelDesc::with_skew(true, || sharc_cc::clockk::descriptions(&m, g_exit));
        assert_eq!(m1.len(), 1, "{tag}: expected mode-1 skewed description");
        let ksd1 = &m1[0];
        assert!(
            ksd1.contains("obj REC.f0"),
            "{tag}: missing REC.f0:\n{ksd1}"
        );
        assert!(
            !ksd1.contains("obj REC.m0"),
            "{tag}: mode 1 must not emit REC.m0:\n{ksd1}"
        );
        assert!(
            !ksd1.contains("lane=y"),
            "{tag}: mode 1 must not emit lane=y store:\n{ksd1}"
        );
        assert!(
            !ksd1.contains("copy "),
            "{tag}: mode 1 fresh S0@1 merge needs no copy:\n{ksd1}"
        );
        assert!(
            ksd1.contains("fsel.ne "),
            "{tag}: missing fsel.ne in mode 1:\n{ksd1}"
        );
        let parsed1 = sharc_ksyn::ksd::parse(ksd1)
            .unwrap_or_else(|e| panic!("{tag} m1: ksd::parse: {e}\n{ksd1}"));
        sharc_ksyn::check::check(&parsed1)
            .unwrap_or_else(|e| panic!("{tag} m1: ksyn::check: {e}\n{ksd1}"));

        // Mode 2 (`SIR_CLOCK_SKEW=2`): tail-2 pre-merged REC.m0 + S0@1 + lane=y.
        let m2 = KernelDesc::with_skew_mode(2, || sharc_cc::clockk::descriptions(&m, g_exit));
        assert_eq!(m2.len(), 1, "{tag}: expected mode-2 skewed description");
        let ksd2 = &m2[0];
        assert!(
            ksd2.contains("obj REC.m0"),
            "{tag}: missing REC.m0:\n{ksd2}"
        );
        assert!(ksd2.contains("load S0@1"), "{tag}: missing S0@1:\n{ksd2}");
        assert!(
            ksd2.contains("store REC.m0 ") && ksd2.contains(" lane=y"),
            "{tag}: missing mixed REC.m0 stores:\n{ksd2}"
        );
        let parsed2 = sharc_ksyn::ksd::parse(ksd2)
            .unwrap_or_else(|e| panic!("{tag} m2: ksd::parse: {e}\n{ksd2}"));
        sharc_ksyn::check::check(&parsed2)
            .unwrap_or_else(|e| panic!("{tag} m2: ksyn::check: {e}\n{ksd2}"));
    }

    // Lazy gating: plans with lazy counters/latches/budget decline skew unless SIR_CLOCK_SKEW_LAZY=1.
    let mut lm = lazy_cascade_module();
    sir::clock::survey(&mut lm);
    let g_lazy = Guard {
        fire: false,
        exit: true,
        force: Some(true),
        freeze: Some(true),
        record: Some(true),
        pm: Some(false),
        hoist: Some(true),
        deadline: Some(true),
        fast_fire: None,
        lazy: Some(true),
    };
    let lazy_off = KernelDesc::with_skew(false, || sharc_cc::clockk::descriptions(&lm, g_lazy));
    let lazy_skew_default = KernelDesc::with_skew(true, || {
        KernelDesc::with_skew_lazy(false, || sharc_cc::clockk::descriptions(&lm, g_lazy))
    });
    assert_eq!(
        lazy_off, lazy_skew_default,
        "lazy plan must not skew without SIR_CLOCK_SKEW_LAZY=1"
    );
    let lazy_skew_optin = KernelDesc::with_skew(true, || {
        KernelDesc::with_skew_lazy(true, || sharc_cc::clockk::descriptions(&lm, g_lazy))
    });
    assert_eq!(lazy_skew_optin.len(), 1);
    assert!(
        lazy_skew_optin[0].contains("obj REC.f0")
            && (lazy_skew_optin[0].contains(" budget TAB.")
                || lazy_skew_optin[0].contains(" elapsed")),
        "SIR_CLOCK_SKEW_LAZY=1 should emit lazy skewed KSD:\n{}",
        lazy_skew_optin[0]
    );
    let parsed = sharc_ksyn::ksd::parse(&lazy_skew_optin[0]).unwrap();
    sharc_ksyn::check::check(&parsed).unwrap();
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-869, REQ-TC-951
/// Fast stub-maker binding tests: verifies fast-fire + `A(k + 1)` + redirect, mode 1 & 2,
/// SIR verification + SHARC codegen/assembly, and runs `sir::Interp` over the rewritten
/// `@step` to prove the conditional dirty-word snapshot keeps `dirty = 1` on quiet tail
/// iterations and clears `dirty = 0` when a tail iteration flips a watched mode word.
#[test]
fn skew_stub_bind_verifies_fast_fire_and_dirty_snapshot() {
    sharc_cc::clockk::descriptions(&trk_like_module(), exit_record_guard(false, None));
    let cpu = Cpu::Adsp2146x;
    for (tag, mode, ff) in [
        ("m1-plain", 1u8, Some(false)),
        ("m1-fast", 1, Some(true)),
        ("m2-fast", 2, Some(true)),
    ] {
        let mut m = trk_like_module();
        sir::clock::survey(&mut m);
        let added = KernelDesc::with_skew_mode(mode, || {
            sir::clock::bind_kernels(
                &mut m.funcs[0],
                exit_record_guard(false, ff),
                &mut stub_make,
            )
        });
        assert_eq!(added.funcs.len(), 1, "{tag}: expected bound routine");
        assert_eq!(
            added.dirty.len(),
            1,
            "{tag}: expected 1 resident dirty word"
        );
        let dirty_off = added.dirty[0] as usize;
        added.into_module(&mut m);
        sir::verify_module(&m).unwrap_or_else(|e| panic!("{tag}: verify: {e:?}\n{m}"));

        // Compile & assemble `m1-fast` with full `-O2` backend (no simulator).
        if mode == 1 && ff == Some(true) {
            let opts = sharc_cc::driver::Opts {
                cpu,
                ..Default::default()
            };
            let asm = sharc_cc::compile_opts(&m, &opts)
                .unwrap_or_else(|e| panic!("{tag}: compile_opts: {e:?}\n{m}"));
            let (obj, diag) = sharc_as::assemble_str(
                "skew_stub.s",
                &asm,
                &sharc_as::Options {
                    cpu,
                    ..Default::default()
                },
            );
            assert!(
                obj.is_some() && diag.errors.is_empty(),
                "{tag}: assemble failed: {:?}",
                diag.errors
            );
        }

        // Execute `@step` in `sir::Interp` with a no-op `_step_hot` hook to verify the
        // conditional dirty-word snapshot on quiet vs firing tails.
        if mode == 1 && ff == Some(true) {
            let mut it = sir::Interp::new(&m);
            it.hook("_step_hot", Box::new(|_, _, _| Ok(None)));
            let d_addr = it.addr_of("d").unwrap();
            let x_addr = it.addr_of("x").unwrap();
            let y_addr = it.addr_of("y").unwrap();
            let d_ptr = sir::interp::Val::W(d_addr);
            let x_ptr = sir::interp::Val::W(x_addr);
            let y_ptr = sir::interp::Val::W(y_addr);
            // Seed coefficients and initial positive quiet samples (no mode flip on tail).
            let mut inst = vec![0u32; 160];
            inst[16] = 0.25f32.to_bits();
            inst[19] = 0.25f32.to_bits();
            inst[20] = 0.25f32.to_bits();
            inst[21] = 0.25f32.to_bits();
            inst[22] = 0.25f32.to_bits();
            for (k, &v) in inst.iter().enumerate() {
                it.mem(sir::Space::Dm).write(d_addr + k as u32, v);
            }
            let quiet = vec![0.5f32.to_bits(); 8];
            for (k, &v) in quiet.iter().enumerate() {
                it.mem(sir::Space::Pm).write(x_addr + k as u32, v);
            }

            // Call 1 (N = 4, quiet tail): dirty starts 0 -> refill sets dirty = 1 -> quiet tail
            // keeps dirty == 1!
            it.call("step", &[d_ptr, sir::interp::Val::W(4), x_ptr, y_ptr])
                .unwrap();
            let after_quiet = it.read_global("d", 160).unwrap();
            assert_eq!(
                after_quiet[dirty_off], 1,
                "quiet tail iteration must keep resident dirty word set to 1"
            );

            // Call 2 (N = 4, last sample x[3] = -4.0 flips hysteresis mode 0 -> 1 in tail):
            // dirty snapshot sees watched mode word changed -> clears dirty = 0!
            let mut fire_tail = quiet.clone();
            fire_tail[3] = (-4.0f32).to_bits();
            for (k, &v) in fire_tail.iter().enumerate() {
                it.mem(sir::Space::Pm).write(x_addr + k as u32, v);
            }
            it.call("step", &[d_ptr, sir::interp::Val::W(4), x_ptr, y_ptr])
                .unwrap();
            let after_fire = it.read_global("d", 160).unwrap();
            assert_eq!(
                after_fire[dirty_off], 0,
                "firing tail iteration (mode flip) must clear resident dirty word to 0"
            );

            // Call 3 (N = 4, quiet tail again): refill runs (dirty 0 -> 1), quiet tail keeps 1.
            for (k, &v) in quiet.iter().enumerate() {
                it.mem(sir::Space::Pm).write(x_addr + k as u32, v);
            }
            it.call("step", &[d_ptr, sir::interp::Val::W(4), x_ptr, y_ptr])
                .unwrap();
            let after_refill = it.read_global("d", 160).unwrap();
            assert_eq!(
                after_refill[dirty_off], 1,
                "quiet tail after refill must keep dirty == 1"
            );

            // Call 4 (N = 1, fallback path): `slow` clears dirty = 0.
            it.call("step", &[d_ptr, sir::interp::Val::W(1), x_ptr, y_ptr])
                .unwrap();
            let after_fallback = it.read_global("d", 160).unwrap();
            assert_eq!(
                after_fallback[dirty_off], 0,
                "short fallback block must clear dirty = 0"
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-834, REQ-TC-835, REQ-TC-951
/// One real end-to-end `sharc-ksyn` synthesis + symbolic validation + fast-fire binding +
/// SIR verify + SHARC compile/assemble on a small cascade loop (single CPU for fast debug runs).
#[test]
fn skew_tiny_loop_synthesizes_and_assembles() {
    let cpu = Cpu::Adsp2146x;
    let mut m = direct_cascade_module();
    let bound = KernelDesc::with_skew(true, || {
        sharc_cc::clockk::bind_module(&mut m, cpu, exit_record_guard(false, Some(true)))
    });
    assert_eq!(bound, 1, "expected 1 bound skewed loop\n{m}");
    sir::verify_module(&m).unwrap_or_else(|e| panic!("verify: {e:?}\n{m}"));
    // Keep backend compilation fast in unoptimized debug builds (full `-O2` pipeline + SIMD
    // is already exercised on `trk_like_module` in `skew_stub_bind_verifies_fast_fire_and_dirty_snapshot`).
    for f in &mut m.funcs {
        f.attrs.no_pipeline = true;
    }
    let opts = sharc_cc::driver::Opts {
        cpu,
        ..Default::default()
    };
    let asm =
        sharc_cc::compile_opts(&m, &opts).unwrap_or_else(|e| panic!("compile_opts: {e:?}\n{m}"));
    let (obj, diag) = sharc_as::assemble_str(
        "skew_tiny.s",
        &asm,
        &sharc_as::Options {
            cpu,
            ..Default::default()
        },
    );
    assert!(
        obj.is_some() && diag.errors.is_empty(),
        "assemble failed: {:?}\n{asm}",
        diag.errors
    );
}
