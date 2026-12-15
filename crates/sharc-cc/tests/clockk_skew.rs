// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Skew-pair kernel descriptions and bindings (`SIR_CLOCK_SKEW=1`, REQ-TC-832, REQ-TC-835):
//! verifies off-by-default byte-identity, `sharc-ksyn` parse + check acceptance on both a
//! tracker-like loop (HP core + HP tail shared unit + paired bands + skew E1 + E2) and a
//! direct filter cascade, and full binding + SIR verification + SHARC codegen/assembly on
//! both CPUs (no simulator execution).

use sharc_isa::target::Cpu;
use sir::clock::{Guard, KernelDesc};

const CPUS: [Cpu; 2] = [Cpu::Adsp2146x, Cpu::Adsp2156x];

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
/// - `w1`: E1 (`z1 = a1 * w1 + hp`, skew partner of HP -> `REC.m0`, `tail = 2`)
/// - `w2`, `w3`: paired bands A & B (`zA`, `zB` filtering `hp` in the same iteration)
/// - `w4`, `w5`: paired envelopes A & B
/// - `w6`, `w7`: paired modes A & B; `w8`, `w9`: paired latches A & B
/// - `w10`: E2 (`z2 = a2 * w10 + z1`, single unit reading partner E1's lane x via `fsel.ne`)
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
    // HP core (w0)
    let a0 = b.def("f32", format!("load %{}", ptr[16]));
    let w0 = b.def("f32", format!("load %{}", ptr[0]));
    let m0 = b.def("f32", format!("mul %{a0}, %{w0}"));
    let z0 = b.def("f32", format!("add %{m0}, %{x}"));
    b.store(ptr[0], z0);
    // HP tail shared unit
    let b0 = b.def("f32", format!("load %{}", ptr[17]));
    let c0w = b.def("f32", format!("load %{}", ptr[18]));
    let t1 = b.def("f32", format!("mul %{b0}, %{z0}"));
    let t2 = b.def("f32", format!("mul %{c0w}, %{w0}"));
    let t3 = b.def("f32", format!("add %{t1}, %{t2}"));
    let hp = b.def("f32", format!("sub %{x}, %{t3}"));
    // E1 (w10, skew partner of HP — non-adjacent to paired bands w2/w3)
    let a1 = b.def("f32", format!("load %{}", ptr[19]));
    let w1 = b.def("f32", format!("load %{}", ptr[10]));
    let m1 = b.def("f32", format!("mul %{a1}, %{w1}"));
    let z1 = b.def("f32", format!("add %{m1}, %{hp}"));
    b.store(ptr[10], z1);
    // Paired bands A (w2) & B (w3) + envelopes (w4, w5)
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
    // E2 (w14, single unit reading E1's z1) + envelope (w11)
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
    // Hysteresis modes + latches: pair (w6, w7) + single w12 -> 3-test fold @ob_5daba5b4d811684c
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

/// Direct two-stage filter cascade (`w0` -> `w1`, no shared tail unit) feeding two paired
/// bands (`w2`, `w3`) with paired envelopes (`w4`, `w5`) and paired modes/latches (`w6..w9`,
/// 2-test fold `@ob_d679a76130000c0e`).
fn direct_cascade_module() -> sir::Module {
    let half = 0.5f32.to_bits();
    let decay = 0.99f32.to_bits();
    let mut pre = Emit::new(4);
    let c0 = pre.def("i32", "const 0".into());
    let c1 = pre.def("i32", "const 1".into());
    let f0 = pre.def("f32", "const 0".into());
    let fhalf = pre.def("f32", format!("const {half}"));
    let fdecay = pre.def("f32", format!("const {decay}"));
    let mut ptr = [0u32; 16];
    for (w, slot) in ptr.iter_mut().enumerate() {
        let k = pre.def("i32", format!("const {w}"));
        *slot = pre.def("ptr.dm", format!("ptradd %0, %{k}"));
    }

    let ind = pre.next;
    let cond = ind + 1;
    let mut b = Emit::new(ind + 2);
    let px = b.def("ptr.dm", format!("ptradd %2, %{ind}"));
    let x = b.def("f32", format!("load %{px}"));
    // Stage 1 (w0) -> Stage 2 (w1) directly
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
    // Paired bands A (w2) & B (w3) reading partner's z1 (lane x broadcast via fsel.ne)
    let a_a = b.def("f32", format!("load %{}", ptr[12]));
    let wa = b.def("f32", format!("load %{}", ptr[2]));
    let ma = b.def("f32", format!("mul %{a_a}, %{wa}"));
    let za = b.def("f32", format!("add %{ma}, %{z1}"));
    b.store(ptr[2], za);
    let a_b = b.def("f32", format!("load %{}", ptr[13]));
    let wb = b.def("f32", format!("load %{}", ptr[3]));
    let mb = b.def("f32", format!("mul %{a_b}, %{wb}"));
    let zb = b.def("f32", format!("add %{mb}, %{z1}"));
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
    let la = b.hyst((ptr[6], ptr[8]), (za, ea), (c0, c1, f0, fhalf));
    let lb = b.hyst((ptr[7], ptr[9]), (zb, eb), (c0, c1, f0, fhalf));
    let sum = b.def("f32", format!("add %{la}, %{lb}"));
    let po = b.def("ptr.dm", format!("ptradd %3, %{ind}"));
    b.store(po, sum);
    let ni = b.def("i32", format!("add %{ind}, %{c1}"));
    b.out.push_str(&format!("  br bb1(%{ni})\n"));

    let text = format!(
        "global @d: dm 160\nglobal @x: dm 64\nglobal @y: dm 64\n\
         func @step(ptr.dm noalias 160, i32, ptr.dm, ptr.dm) export \
         range %0 6 2 0 1 reserve %0 32 120 {{\n\
         bb0(%0: ptr.dm, %1: i32, %2: ptr.dm, %3: ptr.dm):\n\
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

// TRLC-LINKS: REQ-TC-832, REQ-TC-835
/// Skew descriptions parse and pass `sharc-ksyn`'s full checker; with skew off (or on a
/// call guard) the description is byte-identical.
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
        assert!(!off[0].contains("REC.m0"), "{tag}: unskewed has no REC.m0");

        // Call guard must stay byte-identical even with skew enabled.
        let mut g_call = g_exit;
        g_call.exit = false;
        let call_off = KernelDesc::with_skew(false, || sharc_cc::clockk::descriptions(&m, g_call));
        let call_on = KernelDesc::with_skew(true, || sharc_cc::clockk::descriptions(&m, g_call));
        assert_eq!(call_off, call_on, "{tag}: call guard must stay unskewed");

        let on = KernelDesc::with_skew(true, || sharc_cc::clockk::descriptions(&m, g_exit));
        assert_eq!(on.len(), 1, "{tag}: expected skewed description");
        let ksd = &on[0];
        assert!(ksd.contains("obj REC.m0"), "{tag}: missing REC.m0:\n{ksd}");
        assert!(ksd.contains("load S0@1"), "{tag}: missing S0@1:\n{ksd}");
        assert!(
            ksd.contains("store REC.m0 ") && ksd.contains(" lane=y"),
            "{tag}: missing mixed REC.m0 stores:\n{ksd}"
        );
        assert!(
            ksd.contains("fsel.ne "),
            "{tag}: missing partner lane-x extract:\n{ksd}"
        );
        let parsed =
            sharc_ksyn::ksd::parse(ksd).unwrap_or_else(|e| panic!("{tag}: ksd::parse: {e}\n{ksd}"));
        sharc_ksyn::check::check(&parsed)
            .unwrap_or_else(|e| panic!("{tag}: ksyn::check: {e}\n{ksd}"));
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-834, REQ-TC-835
/// Full skewed binding (split proof, `sharc-ksyn` schedule/emit/validate, `A(0)` and
/// `A(k + 1)` emission, tail hand-off, SIR verification, backend compilation, and assembler
/// check) succeeds on both CPUs for normal, forced-fire, and `fast_fire`-bypassed configs.
#[test]
fn skew_binding_verifies_and_assembles_on_both_cpus() {
    for cpu in CPUS {
        for (tag, base, fire, ff) in [
            ("trk_like", trk_like_module(), false, None),
            ("trk_like_fired", trk_like_module(), true, None),
            ("trk_like_ff_ignored", trk_like_module(), false, Some(true)),
            ("direct_cascade", direct_cascade_module(), false, None),
        ] {
            let mut m = base;
            let bound = KernelDesc::with_skew(true, || {
                sharc_cc::clockk::bind_module(&mut m, cpu, exit_record_guard(fire, ff))
            });
            assert_eq!(bound, 1, "{tag} on {cpu:?}: expected 1 bound loop\n{m}");
            sir::verify_module(&m).unwrap_or_else(|e| panic!("{tag} on {cpu:?}: {e:?}\n{m}"));
            let opts = sharc_cc::driver::Opts {
                cpu,
                ..Default::default()
            };
            let asm = sharc_cc::compile_opts(&m, &opts)
                .unwrap_or_else(|e| panic!("{tag} on {cpu:?}: compile_opts: {e:?}\n{m}"));
            let (obj, diag) = sharc_as::assemble_str(
                "skew.s",
                &asm,
                &sharc_as::Options {
                    cpu,
                    ..Default::default()
                },
            );
            assert!(
                obj.is_some() && diag.errors.is_empty(),
                "{tag} on {cpu:?}: assemble failed: {:?}\n{asm}",
                diag.errors
            );
        }
    }
}
