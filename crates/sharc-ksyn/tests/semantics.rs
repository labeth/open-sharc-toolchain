// SPDX-License-Identifier: GPL-3.0-or-later
//! Emitted selects, integer ops and gathers computed on the `sharc` simulator (REQ-TC-787,
//! REQ-TC-788, REQ-TC-819, REQ-TC-850):
//! a SIMD kernel with every float and an integer select, integer multiply, minimum and
//! maximum runs on chosen words (NaN, signed zero, wrapping products), and each lane's
//! results equal the description's meaning (IEEE compares: unordered is false except `ne`).

#[path = "common/sim.rs"]
mod sim;

use sharc::NullBus;
use sharc_isa::target::Cpu;
use sharc_ksyn::desc::Desc;
use sharc_ksyn::emit::emit;
use sharc_ksyn::{ksd, model::Model, prep::Ctx, search, spill, validate};
use sim::{link, loaded, sym};

/// Float selects `u CMP 1.0 ? 3.0 : u` for each compare, then `j * k`, `min(j * k, k)`,
/// `max(j * k, k)` and `j < k ? j : k` on integers.
const SEM: &str = "
kernel sem
lanes 2
region C table bus=any
region IN stream step=4 bus=dm
region OUT stream step=20 bus=dm
obj C.hi x=1.0f y=1.0f
obj C.t x=3.0f y=3.0f
obj C.k x=-3 y=7 int
u = load IN@0
j = load IN@2
hi = load C.hi
t = load C.t
k = load C.k
e0 = copy u
s0 = fsel.eq u hi t e0
e1 = copy u
s1 = fsel.ne u hi t e1
e2 = copy u
s2 = fsel.lt u hi t e2
e3 = copy u
s3 = fsel.le u hi t e3
e4 = copy u
s4 = fsel.gt u hi t e4
e5 = copy u
s5 = fsel.ge u hi t e5
m = imul j k
n = imin m k
p = imax m k
z = copy k
q = isel.lt j z j k
store OUT@0 s0
store OUT@2 s1
store OUT@4 s2
store OUT@6 s3
store OUT@8 s4
store OUT@10 s5
store OUT@12 m
store OUT@14 n
store OUT@16 p
store OUT@18 q
";

/// Iterations: (x lane, y lane) of the float input and of the integer input.
const INPUT: [([f32; 2], [i32; 2]); 3] = [
    ([2.0, -0.0], [5, -4]),
    ([f32::NAN, 1.0], [-3, i32::MAX]),
    ([0.5, -7.0], [100_000, -100_000]),
];

/// The integer table entry `k` per lane.
const K: [i32; 2] = [-3, 7];

// TRLC-LINKS: REQ-TC-787, REQ-TC-788
/// The words a lane of iteration `(u, j)` stores, in store order.
fn expected(u: f32, j: i32, k: i32) -> [u32; 10] {
    let sel = |c: bool| if c { 3.0f32.to_bits() } else { u.to_bits() };
    let m = j.wrapping_mul(k);
    [
        sel(u == 1.0),
        sel(u != 1.0),
        sel(u < 1.0),
        sel(u <= 1.0),
        sel(u > 1.0),
        sel(u >= 1.0),
        m as u32,
        m.min(k) as u32,
        m.max(k) as u32,
        if j < k { j as u32 } else { k as u32 },
    ]
}

// TRLC-LINKS: REQ-TC-787, REQ-TC-788
/// The output words of the kernel run on `cpu` over [`INPUT`].
fn run(cpu: Cpu) -> Vec<u32> {
    let d = ksd::parse(SEM).expect("parses");
    run_desc(&d, &d, cpu)
}

// TRLC-LINKS: REQ-TC-787, REQ-TC-843
/// [`run`] of the description `d` the engine rewrote from `orig` ([`SEM`]).
fn run_desc(d: &Desc, orig: &Desc, cpu: Cpu) -> Vec<u32> {
    let words: Vec<u32> = INPUT
        .iter()
        .flat_map(|(u, j)| [u[0].to_bits(), u[1].to_bits(), j[0] as u32, j[1] as u32])
        .collect();
    let n = INPUT.len() as u32;
    simulate_desc((d, orig, cpu), (&[("_buf0", &words)], n), ("_buf1", 20 * n))
}

// TRLC-LINKS: REQ-TC-787, REQ-TC-788, REQ-TC-819
/// Kernel `src` run on `cpu` for `count` iterations over the buffer words `inputs`, its
/// table entries set: the first `n` words of buffer `out`.
fn simulate(
    (src, cpu): (&str, Cpu),
    (inputs, count): (&[(&str, &[u32])], u32),
    (out, n): (&str, u32),
) -> Vec<u32> {
    let d = ksd::parse(src).expect("parses");
    simulate_desc((&d, &d, cpu), (inputs, count), (out, n))
}

// TRLC-LINKS: REQ-TC-787, REQ-TC-843
/// [`simulate`] of description `d`, which the engine rewrote from `orig`.
fn simulate_desc(
    (d, orig, cpu): (&Desc, &Desc, Cpu),
    (inputs, count): (&[(&str, &[u32])], u32),
    (out, n): (&str, u32),
) -> Vec<u32> {
    let cx = Ctx::rewritten(d, orig, Model::new(cpu));
    let b = search::Budget {
        attempts: 40,
        ii_span: 24,
        seed: 3,
        stages: 1,
        ..Default::default()
    };
    let f = search::search(&cx, b).expect("schedules");
    let k = emit(&cx, &f.sched).expect("emits");
    validate::validate(&cx, &f.sched, &k).expect("validates");
    let guard = d.stmts.iter().find_map(|s| match s {
        sharc_ksyn::desc::Stmt::Guard { sym, .. } => Some(sym.as_str()),
        _ => None,
    });
    let exe = link(&k, (&format!("_{}", d.name), guard.unwrap_or("")), cpu);
    let mut s = loaded(&exe, &k, count);
    for (buf, words) in inputs {
        s.write_dm32(sym(&exe, buf), words).expect("input");
    }
    for w in &k.setup {
        let v = w.value.as_deref().unwrap_or("0");
        let bits = match v.strip_suffix('f') {
            Some(f) => f.parse::<f32>().expect("float entry").to_bits(),
            None => v.parse::<i32>().expect("integer entry") as u32,
        };
        let part = if w.bus == sharc_ksyn::mrt::Bus::Pm {
            "_inst_pm"
        } else {
            "_inst"
        };
        s.write_dm32(sym(&exe, part) + w.word, &[bits])
            .expect("table");
    }
    while !s.core.idle {
        s.step(&mut NullBus).expect("runs");
    }
    let at = sym(&exe, out);
    (0..n)
        .map(|a| s.read_dm32(at + a).expect("output"))
        .collect()
}

/// Gathers at masked indices from an instance region, one span also stored into: each
/// iteration reads word `8 + (j & 7)` after the previous iteration's store to word 9.
const GATHER: &str = "
kernel gat
lanes 1
region C table bus=any
region S stream step=0 bus=dm
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
obj C.mask x=7 int
j = load IN@0
k = load C.mask
i = iand j k
u = load S@8 idx i span 8
store S@9 u
store OUT@0 u
";

// TRLC-LINKS: REQ-TC-819
/// The gather kernel's outputs by the description: an instance of 16 words, indices `js`.
fn gathered(inst: &[u32], js: &[u32]) -> Vec<u32> {
    let mut s = inst.to_vec();
    js.iter()
        .map(|j| {
            let u = s[8 + (j & 7) as usize];
            s[9] = u;
            u
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-819
#[test]
fn gathers_read_the_indexed_words() {
    let inst: Vec<u32> = (100..116).collect();
    let js: Vec<u32> = vec![3, 1, 9, 0, 15, 1, 6, 17, 2, 1];
    let want = gathered(&inst, &js);
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let inputs: [(&str, &[u32]); 2] = [("_buf0", &inst), ("_buf1", &js)];
        let got = simulate(
            (GATHER, cpu),
            (&inputs, js.len() as u32),
            ("_buf2", js.len() as u32),
        );
        assert_eq!(got, want, "{cpu:?}");
    }
}

/// The scatter kernel ([`common`] `SCATTER`): `u = S[8 + (j & 7)]`, then `S[8 + (j & 7)] = v`,
/// `y = u + S[9]`.
const SCATTER: &str = "
kernel sca
lanes 1
region C table bus=any
region S stream step=0 bus=dm
region IN stream step=2 bus=dm
region OUT stream step=1 bus=dm
obj C.mask x=7 int
j = load IN@0
v = load IN@1
k = load C.mask
i = iand j k
u = load S@8 idx i span 8
store S@8 idx i span 8 v
w = load S@9
y = iadd u w
store OUT@0 y
";

// TRLC-LINKS: REQ-TC-850
/// The scatter kernel's outputs by the description: an instance of 16 words, inputs
/// `(j, v)`.
fn scattered(inst: &[u32], ins: &[(u32, u32)]) -> Vec<u32> {
    let mut s = inst.to_vec();
    ins.iter()
        .map(|&(j, v)| {
            let a = 8 + (j & 7) as usize;
            let u = s[a];
            s[a] = v;
            u.wrapping_add(s[9])
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-850
/// Scatters write the indexed word, after the gather of it and before the plain load of a
/// word of the span, on both CPUs.
#[test]
fn scatters_write_the_indexed_words() {
    let inst: Vec<u32> = (100..116).collect();
    let ins: Vec<(u32, u32)> = [3, 1, 9, 1, 15, 1, 6, 17, 2, 9, 1]
        .iter()
        .enumerate()
        .map(|(n, j)| (*j, 1000 + 7 * n as u32))
        .collect();
    let words: Vec<u32> = ins.iter().flat_map(|(j, v)| [*j, *v]).collect();
    let want = scattered(&inst, &ins);
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let inputs: [(&str, &[u32]); 2] = [("_buf0", &inst), ("_buf1", &words)];
        let got = simulate(
            (SCATTER, cpu),
            (&inputs, ins.len() as u32),
            ("_buf2", ins.len() as u32),
        );
        assert_eq!(got, want, "{cpu:?}");
    }
}

/// A ring scatter (from the ring's base) at `(j + 1) & 7`, the gather of word `j & 7`, the
/// ring's moving word read and written.
const SCATTER_RING: &str = "
kernel scr
lanes 1
region C table bus=any
region H ring len=8 step=1 bus=dm
region IN stream step=2 bus=dm
region OUT stream step=1 bus=dm
obj C.mask x=7 int
obj C.one x=1 int
obj H.a at=0
j = load IN@0
v = load IN@1
k = load C.mask
o = load C.one
i = iand j k
e = iadd i o
f = iand e k
store H@0 idx f span 8 v
h = load H@0 idx i span 8
a = load H.a
y = iadd h a
store H.a y
store OUT@0 y
";

// TRLC-LINKS: REQ-TC-850
/// The ring kernel's outputs by the description: the ring's words all 1.0 at the start
/// (the loader's fill), its place at word `ph` in the first iteration.
fn ring_scattered(ins: &[(u32, u32)], ph: usize) -> Vec<u32> {
    let mut h = [1.0f32.to_bits(); 8];
    ins.iter()
        .enumerate()
        .map(|(n, &(j, v))| {
            let i = (j & 7) as usize;
            h[(i + 1) & 7] = v;
            let at = (ph + n) & 7;
            let y = h[i].wrapping_add(h[at]);
            h[at] = y;
            y
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-850
/// A scatter to a ring writes the word from the ring's base, ordered with the gather and the
/// ring's moving load and store, on both CPUs.
#[test]
fn ring_scatters_write_from_the_base() {
    let ins: Vec<(u32, u32)> = [3, 2, 7, 0, 5, 4, 6, 1, 3, 3, 0, 2]
        .iter()
        .enumerate()
        .map(|(n, j)| (*j, 500 + 3 * n as u32))
        .collect();
    let words: Vec<u32> = ins.iter().flat_map(|(j, v)| [*j, *v]).collect();
    let want = ring_scattered(&ins, 0);
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let inputs: [(&str, &[u32]); 1] = [("_buf0", &words)];
        let got = simulate(
            (SCATTER_RING, cpu),
            (&inputs, ins.len() as u32),
            ("_buf1", ins.len() as u32),
        );
        assert_eq!(got, want, "{cpu:?}");
    }
}

// TRLC-LINKS: REQ-TC-787, REQ-TC-788
/// Each lane of each iteration of `got` holds [`expected`]'s words.
fn check(cpu: Cpu, got: &[u32]) {
    for (n, (u, j)) in INPUT.iter().enumerate() {
        for lane in 0..2 {
            let lanes: Vec<u32> = (0..10).map(|w| got[20 * n + 2 * w + lane]).collect();
            let want = expected(u[lane], j[lane], K[lane]);
            assert_eq!(lanes, want, "{cpu:?} iteration {n} lane {lane}");
        }
    }
}

// TRLC-LINKS: REQ-TC-787, REQ-TC-788
#[test]
fn selects_and_integer_ops_compute() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        check(cpu, &run(cpu));
    }
}

/// One-lane stores: lane x to one stream, lane y to another.
const LANES: &str = "
kernel lsem
lanes 2
region C table bus=any
region IN stream step=2 bus=dm
region OX stream step=2 bus=dm
region OY stream step=2 bus=dm
obj C.k x=2.0f y=4.0f
u = load IN@0
k = load C.k
t = fmul u k
store OX@0 t lane=x
store OY@0 t lane=y
";

// TRLC-LINKS: REQ-TC-821
/// A lane store writes its lane's word of each pair; the other word keeps what it held.
#[test]
fn lane_stores_keep_the_other_word() {
    let n = 9u32;
    let input: Vec<u32> = (0..2 * n).map(|w| (w as f32 + 0.5).to_bits()).collect();
    let keep = vec![KEEP; 2 * n as usize];
    let inputs: [(&str, &[u32]); 3] = [("_buf0", &input), ("_buf1", &keep), ("_buf2", &keep)];
    let cases = [Cpu::Adsp2146x, Cpu::Adsp2156x]
        .into_iter()
        .flat_map(|cpu| [(cpu, "_buf1", 0, 2.0), (cpu, "_buf2", 1, 4.0)]);
    for (cpu, out, lane, k) in cases {
        let got = simulate((LANES, cpu), (&inputs, n), (out, 2 * n));
        assert_eq!(got, lane_words(&input, lane, k), "{cpu:?} {out}");
    }
}

/// The word the lane stores leave in place.
const KEEP: u32 = 0x5A5A_5A5A;

// TRLC-LINKS: REQ-TC-821
/// The words of an output of the lane kernel: lane `lane` of each pair the input's times
/// `k`, the other `KEEP`.
fn lane_words(input: &[u32], lane: usize, k: f32) -> Vec<u32> {
    let scaled = |w: usize| (f32::from_bits(input[w]) * k).to_bits();
    (0..input.len())
        .map(|w| if w % 2 == lane { scaled(w) } else { KEEP })
        .collect()
}

// TRLC-LINKS: REQ-TC-822
/// An exit guard on the flags of fixed-point op `op`'s result: a fired iteration leaves
/// its output word as it was (the routine returns at once).
fn int_guard(op: &str, cond: &str) -> String {
    format!(
        "
kernel ig
lanes 1
region A stream step=1 bus=dm
region B stream step=1 bus=dm
region OUT stream step=1 bus=dm
a = load A@0
b = load B@0
g = {op} a b
guard exit _ig_hit if {cond} on g
store OUT@0 g
"
    )
}

/// Operand pairs: signs, zero, overflow, float bit patterns (negative NaN all ones, a
/// positive quiet NaN, infinities, signed zeros).
const INT_PAIRS: [(u32, u32); 16] = [
    (5, 3),
    (3, 5),
    (0, 0),
    (0xFFFF_FFFF, 1),
    (0x7FFF_FFFF, 1),
    (0x8000_0000, 0xFFFF_FFFF),
    (0x8000_0000, 0x8000_0000),
    (0x3F80_0000, 0xFFFF_FFFF),
    (0x7FC0_0000, 0x3F80_0000),
    (0xBF80_0000, 0x3F80_0000),
    (0x7F80_0000, 0xFF80_0000),
    (0x8000_0000, 0),
    (0x0000_00F0, 0x0000_000F),
    (0xF0F0_F0F0, 0x0F0F_0F0F),
    (0x4120_0000, 0x4120_0000),
    (1, 0xFFFF_FFFF),
];

/// A fixed-point op on exact operands.
type IntOp = fn(i64, i64) -> i64;

// TRLC-LINKS: REQ-TC-822
/// The result of fixed-point op `op` and whether `cond` holds on its flags: AZ the
/// result all clear; LT / LE on the sign of the exact result (AN xor AV with ALUSAT clear,
/// PGR Table 4-37 footnotes 2 and 4: an overflowing add or subtract included).
fn int_flags(op: &str, cond: &str, (a, b): (u32, u32)) -> (u32, bool) {
    let (x, y) = (i64::from(a as i32), i64::from(b as i32));
    let ops: [(&str, IntOp); 5] = [
        ("iadd", |x, y| x + y),
        ("isub", |x, y| x - y),
        ("iand", |x, y| x & y),
        ("imin", i64::min),
        ("imax", i64::max),
    ];
    let f = ops.iter().find(|o| o.0 == op).expect("an op").1;
    let exact = f(x, y);
    let (g, neg) = (exact as u32, exact < 0);
    let flags = [
        ("lt", neg),
        ("le", neg || g == 0),
        ("eq", g == 0),
        ("ne", g != 0),
    ];
    let fire = flags.iter().find(|c| c.0 == cond).expect("a condition").1;
    (g, fire)
}

// TRLC-LINKS: REQ-TC-822
/// Guards on fixed-point results fire as the flags of the result say, on the simulator:
/// every op and condition, the float-bit-pattern minimum (NaN all ones) among the pairs.
#[test]
fn integer_guards_test_the_result_flags() {
    const KEEP: u32 = 0x5A5A_5A5A;
    let a: Vec<u32> = INT_PAIRS.iter().map(|p| p.0).collect();
    let b: Vec<u32> = INT_PAIRS.iter().map(|p| p.1).collect();
    let keep = vec![KEEP; a.len()];
    let inputs: [(&str, &[u32]); 3] = [("_buf0", &a), ("_buf1", &b), ("_buf2", &keep)];
    let ops = ["iadd", "isub", "iand", "imin", "imax"];
    let cases = ops
        .into_iter()
        .flat_map(|op| ["lt", "le", "eq", "ne"].map(|c| (op, c)))
        .flat_map(|oc| [Cpu::Adsp2146x, Cpu::Adsp2156x].map(|cpu| (oc, cpu)));
    for ((op, cond), cpu) in cases {
        let text = int_guard(op, cond);
        let got = simulate(
            (&text, cpu),
            (&inputs, a.len() as u32),
            ("_buf2", a.len() as u32),
        );
        let want: Vec<u32> = INT_PAIRS
            .iter()
            .map(|&p| match int_flags(op, cond, p) {
                (_, true) => KEEP,
                (g, false) => g,
            })
            .collect();
        assert_eq!(got, want, "{op} {cond} {cpu:?}");
    }
}

/// Broadcast loads from two regions on the DM bus: the instance's words through I1, the
/// input sample through a scratch DAG register and its transfer.
const BCAST2: &str = "
kernel bcast2
lanes 2
region IN stream step=1 bus=dm
region INST stream step=0 bus=dm
region OUT stream step=2 bus=dm
a = load IN@0 bcast
k = load INST@3 bcast
j = load INST@5 bcast
t = fmul a k
s = fadd t j
store OUT@0 s
";

// TRLC-LINKS: REQ-TC-843
/// Kernels with every computed value spilled to scratch words (the broadcast-through-scratch
/// and the select kernels) compute what they compute without spills, on both CPUs.
#[test]
fn spilled_values_reach_their_uses() {
    let n = 9u32;
    let input: Vec<u32> = (0..n).map(|w| (w as f32 + 0.5).to_bits()).collect();
    let inst: Vec<u32> = (0..8).map(|w| (w as f32 * 2.0).to_bits()).collect();
    let inputs: [(&str, &[u32]); 2] = [("_buf0", &input), ("_buf1", &inst)];
    let d = ksd::parse(BCAST2).expect("parses");
    let sd = spill::apply(&d, &spill::every(&d));
    assert!(sd.stmts.len() > d.stmts.len());
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let want = simulate((BCAST2, cpu), (&inputs, n), ("_buf2", 2 * n));
        let got = simulate_desc((&sd, &d, cpu), (&inputs, n), ("_buf2", 2 * n));
        assert_eq!(got, want, "{cpu:?}");
        let sem = ksd::parse(SEM).expect("parses");
        let got = run_desc(&spill::apply(&sem, &spill::every(&sem)), &sem, cpu);
        check(cpu, &got);
    }
}

// TRLC-LINKS: REQ-TC-842
/// A broadcast through a scratch DAG register gives both lanes the word (the transfer to a
/// data register writes both PEs in SIMD).
#[test]
fn second_broadcast_region_reaches_both_lanes() {
    let n = 9u32;
    let input: Vec<u32> = (0..n).map(|w| (w as f32 + 0.5).to_bits()).collect();
    let inst: Vec<u32> = (0..8).map(|w| (w as f32 * 2.0).to_bits()).collect();
    let inputs: [(&str, &[u32]); 2] = [("_buf0", &input), ("_buf1", &inst)];
    let want: Vec<u32> = (0..2 * n as usize)
        .map(|w| (f32::from_bits(input[w / 2]) * 6.0 + 10.0).to_bits())
        .collect();
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let got = simulate((BCAST2, cpu), (&inputs, n), ("_buf2", 2 * n));
        assert_eq!(got, want, "{cpu:?}");
    }
}

/// The compiler's NaN-aware maximum without `-ffast-math` (REQ-TC-1014): `m = a >= b ? a : b`,
/// then `a` where `b` is a NaN and `b` where `a` is one, spelled as selects whose compared operands are one value
/// (`fsel.ne x x`, the NaN test).
const NAN_MAX: &str = "
kernel nmax
lanes 2
region IN stream step=4 bus=dm
region OUT stream step=2 bus=dm
a = load IN@0
b = load IN@2
m0e = copy b
m0 = fsel.ge a b a m0e
m1e = copy m0
m1 = fsel.ne b b a m1e
m2e = copy m1
m2 = fsel.ne a a b m2e
store OUT@0 m2
";

// TRLC-LINKS: REQ-TC-1014
/// [`NAN_MAX`]'s word for one lane by the description's meaning (IEEE compares: an
/// unordered compare holds only for `ne`).
fn nan_max(a: f32, b: f32) -> u32 {
    let m0 = if a >= b { a } else { b };
    let m1 = if b.is_nan() { a } else { m0 };
    let m2 = if a.is_nan() { b } else { m1 };
    m2.to_bits()
}

// TRLC-LINKS: REQ-TC-1014
/// Selects that compare a value with itself test for a NaN on the machine as the
/// description means, on both CPUs.
#[test]
fn self_compared_selects_test_for_nan() {
    let pairs: [(f32, f32); 6] = [
        (1.0, 2.0),
        (f32::NAN, 2.0),
        (-3.0, f32::NAN),
        (f32::NAN, f32::NAN),
        (-0.0, 0.0),
        (5.5, -1.0),
    ];
    // two lanes an iteration: pairs (2k, 2k + 1) run as lane x and lane y
    let words: Vec<u32> = pairs
        .chunks(2)
        .flat_map(|c| [c[0].0, c[1].0, c[0].1, c[1].1].map(f32::to_bits))
        .collect();
    let want: Vec<u32> = pairs.iter().map(|&(a, b)| nan_max(a, b)).collect();
    let n = (pairs.len() / 2) as u32;
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let inputs: [(&str, &[u32]); 1] = [("_buf0", &words)];
        let got = simulate((NAN_MAX, cpu), (&inputs, n), ("_buf1", 2 * n));
        assert_eq!(got, want, "{cpu:?}");
    }
}
