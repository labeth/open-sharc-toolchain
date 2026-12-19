// SPDX-License-Identifier: GPL-3.0-or-later
//! Kernel descriptions shared by the emission tests: one per statement class, and seeded
//! random ones.

use sharc_isa::target::Cpu;
use sharc_ksyn::rng::Rng;

pub const SMALL: &str = "
kernel small
lanes 2
region C table bus=any
region S record bus=pm
region IO stream step=1 circ bus=dm
obj C.k x=1.0f y=1.0f
obj S.s
pin two r7 2.0
u = load IO@0
k = load C.k
s = load S.s
t = fmul u k
n = fadd t s
store S.s n
d = fsub n s
g = fmin d d
guard call _rare if le on g keep d
";

pub const PATCHES: &str = "
kernel patch
lanes 2
region C table bus=any
region S record bus=dm
region IN stream step=1 circ bus=dm
region OUT stream step=1 bus=dm
obj C.k x=0.5f y=0.25f
obj S.s
obj S.r
pin two r7 2.0
once a = load IN@0
once b = load S.r
once c = fadd a b
once store S.r c
u = load IN@1
k = load C.k
s = load S.s
t = fmul u k
n = fadd t s
store S.s n keepx
m = fmul n two
store OUT@0 m junky
";

/// A block pass: broadcast loads from an input record stream, integer table entries,
/// conversions and address arithmetic, many stores to an output record stream.
pub const PASS: &str = "
kernel pass
lanes 2
region C table bus=any
region IN stream step=8 bus=dm
region OUT stream step=12 bus=dm
obj C.h x=0.5f y=0.25f
obj C.one x=1.0f y=1.0f
obj C.base x=64 y=320 int
obj C.mask x=255 y=255 int
pin zero r12 0
a = load IN@1 bcast
b = load IN@2 bcast
q = load IN@5 bcast
h = load C.h
one = load C.one
base = load C.base
mask = load C.mask
t = fmul a h
p m = faddsub one t
i = trunc p
fi = floatby i zero
fr = fsub p fi
d = isub q i
e = iand d mask
ad = iadd base e
g = fmul b m
k = fsub one g
j = fmul h m
store OUT@0 ad
store OUT@2 fr
store OUT@4 p
store OUT@6 m
store OUT@8 k
store OUT@10 j
";

/// Clamps (float compares, operands exchanged for `gt`) and an integer select on a copied
/// else operand.
pub const SELECT: &str = "
kernel sel
lanes 2
region C table bus=any
region S record bus=dm
region IN stream step=1 circ bus=dm
region OUT stream step=2 bus=dm
obj C.hi x=1.0f y=0.5f
obj C.lo x=-1.0f y=-0.5f
obj C.k x=3 y=-2 int
obj S.s
u = load IN@0
hi = load C.hi
lo = load C.lo
s = load S.s
t = fmul u hi
a = fsel.gt t hi hi t
b = fsel.lt s lo lo s
c = fadd a b
store S.s c
k = load C.k
i = trunc u
z = copy k
r = isel.ge i z i k
store OUT@0 r
store OUT@2 c
";

/// Integer multiply, minimum and maximum, and a fast division (SISD).
pub const INTDIV: &str = "
kernel intdiv
lanes 1
region C table bus=any
region IN stream step=1 bus=dm
region OUT stream step=2 bus=dm
obj C.two x=2.0f
obj C.k x=3 int
obj C.h x=0.75f
u = load IN@0
two = load C.two
h = load C.h
q = fdiv u h two
k = load C.k
i = trunc u
m = imul i k
n = imax m k
p = imin n i
store OUT@0 q
store OUT@1 p
";

/// Four pointer arguments (a record stream, an instance pointer that does not step, an input
/// and an output stream): the count and the last pointer arrive on the caller's stack.
pub const NPTR: &str = "
kernel nptr
lanes 1
region R stream step=2 bus=dm
region I stream step=0 bus=dm
region A stream step=1 bus=dm
region B stream step=1 bus=dm
u = load A@0
g = load I@2
w = load R@1
t = fmul u g
s = fadd t w
store R@0 s
store B@0 t
";

/// Gathers from an instance region at masked indices (two spans, one of them stored into).
pub const GATHER: &str = "
kernel gather
lanes 1
region C table bus=any
region S stream step=0 bus=dm
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
obj C.mask x=7 int
j = load IN@0
k = load C.mask
g = load S@1
i = iand j k
u = load S@8 idx i span 8
e = iadd i k
f = iand e k
w = load S@16 idx f span 8
t = fmul u g
y = fadd t w
store S@9 y
store OUT@0 y
";

/// Scatters (REQ-TC-850) to an instance region: after a gather of the same word, and
/// before a plain load of a word of the span.
pub const SCATTER: &str = "
kernel scatter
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

/// A scatter to a ring (from its base, REQ-TC-850) and a gather of it, beside the ring's
/// moving load and store.
pub const SCATTER_RING: &str = "
kernel scatring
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

/// An exit guard (SIMD): a stream of pairs, a table, a record and loads after the guard;
/// with every word 1.0 the guard fires in every iteration.
pub const EXIT: &str = "
kernel exitk
lanes 2
region C table bus=any
region S record bus=pm
region IN stream step=2 bus=dm
region OUT stream step=2 bus=dm
obj C.k x=1.0f y=1.0f
obj C.h x=0.5f y=0.25f
obj S.s
u = load IN@0
k = load C.k
s = load S.s
d = fsub u k
guard exit _rare if le on d keep s
h = load C.h
t = fmul u h
n = fadd t s
store S.s n
store OUT@0 t
";

/// A residual guard call after the stores it reads (docs/design/ksyn.md 3.7): the routine
/// reads the output word and adds to the state word the next iteration loads; a store of
/// an object it does not touch follows the call.
pub const RESID: &str = "
kernel resid
lanes 2
region C table bus=any
region S record bus=pm
region IN stream step=2 bus=dm
region OUT stream step=2 bus=dm
region T stream step=2 bus=dm
obj C.k x=1.0f y=1.0f
obj C.h x=0.5f y=0.25f
obj S.s
u = load IN@0
k = load C.k
s = load S.s
d = fsub u k
h = load C.h
t = fmul u h
n = fadd t s
store S.s n
store OUT@0 t
guard call _rare if le on d keep s reads OUT@0 writes S.s
w = fmul t t
store T@0 w
";

/// A one-lane residual call writing a ring word that a later iteration loads through
/// another object.
pub const RESID1: &str = "
kernel resid1
lanes 1
region C table bus=any
region H ring len=4 step=1 bus=dm
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
obj C.k x=1.0f
obj C.h x=0.5f
obj H.a at=0
obj H.b at=3
u = load IN@0
k = load C.k
a = load H.b
d = fsub u k
h = load C.h
t = fmul u h
y = fadd t a
store H.a y
guard call _rare if le on d keep a reads H.a writes H.a
store OUT@0 y
";

/// One-lane stores (SIMD) to a stream, a record and a ring, x and y lanes.
pub const LANE: &str = "
kernel lanes
lanes 2
region C table bus=any
region S record bus=pm
region H ring len=8 step=2 bus=dm
region IN stream step=2 bus=dm
region OUT stream step=2 bus=dm
obj C.k x=0.5f y=2.0f
obj S.a
obj S.b
obj H.a at=0
obj H.b at=4
u = load IN@0
k = load C.k
t = fmul u k
a = load S.a
h = load H.b
n = fadd t a
m = fsub n h
store S.a n
store OUT@0 t lane=x
store S.b n lane=y
store H.a m lane=y
";

/// An exit guard (SISD) with a ring read ahead of its write.
pub const EXIT1: &str = "
kernel exit1
lanes 1
region C table bus=any
region H ring len=8 step=1 bus=dm
region IN stream step=1 bus=dm
region OUT stream step=1 bus=dm
obj C.k x=1.0f
obj C.h x=0.5f
obj H.a at=0
obj H.b at=3
u = load IN@0
k = load C.k
a = load H.b
d = fsub u k
guard exit _rare if le on d keep a
h = load C.h
t = fmul u h
y = fadd t a
store H.a y
store OUT@0 y
";

// TRLC-LINKS: REQ-TC-783, REQ-TC-784
/// A seeded random description: loads from a table, a record and a stream, a chain of
/// float operations, stores to the record and an output stream.
pub fn random(seed: u64) -> String {
    let mut g = Gen {
        r: Rng::new(seed),
        d: format!(
            "kernel rnd{seed}\nlanes 2\nregion C table bus=any\nregion S record bus=any\n\
             region IN stream step=1 circ bus=dm\nregion OUT stream step=1 bus=dm\n"
        ),
        vals: Vec::new(),
        used: Vec::new(),
    };
    let (nk, ns) = (1 + g.r.next_u64() % 4, 1 + g.r.next_u64() % 3);
    g.loads(nk, ns);
    g.ops();
    let acc = g.fold();
    for k in 0..ns {
        g.d += &format!("store S.s{k} {}\n", g.vals[acc - k as usize]);
    }
    g.d += &format!("store OUT@0 {}\n", g.vals[acc]);
    g.d
}

// TRLC-LINKS: REQ-TC-890
/// A random description over a still record of many scattered words (like the tracking
/// kernel's instance record): 10 to 29 words up to word 250, each a broadcast load or a
/// load of its pair, then random operations, a store to some of the words (one lane of
/// a broadcast word, the pair of a pair) and the result to the stream.
#[allow(dead_code)]
pub fn scattered(seed: u64) -> String {
    scattered_in(seed, 126)
}

// TRLC-LINKS: REQ-TC-890
/// [`scattered`] over the first `pairs` pairs of the record.
pub fn scattered_in(seed: u64, pairs: u64) -> String {
    let mut g = Gen {
        r: Rng::new(seed),
        d: format!(
            "kernel wide{seed}\nlanes 2\nregion W stream step=0 bus=dm\n\
             region IN stream step=1 bus=dm\nregion OUT stream step=1 bus=dm\n"
        ),
        vals: Vec::new(),
        used: Vec::new(),
    };
    let mut words: Vec<u64> = (0..pairs).map(|w| 2 * w).collect();
    for k in (1..words.len()).rev() {
        words.swap(k, (g.r.next_u64() % (k as u64 + 1)) as usize);
    }
    let n = 10 + g.r.next_u64() % 20;
    words.truncate(n.min(pairs) as usize);
    let bcast: Vec<bool> = words
        .iter()
        .map(|_| g.r.next_u64().is_multiple_of(2))
        .collect();
    g.def("u".into(), "load IN@0");
    for (k, (w, b)) in words.iter().zip(&bcast).enumerate() {
        let def = format!("load W@{w}{}", if *b { " bcast" } else { "" });
        g.def(format!("m{k}"), &def);
    }
    g.ops();
    let acc = g.fold();
    let stored: Vec<bool> = words
        .iter()
        .map(|_| g.r.next_u64().is_multiple_of(2))
        .collect();
    for (k, (w, b)) in words.iter().zip(&bcast).enumerate().filter(|x| stored[x.0]) {
        let lane = if *b { " lane=x" } else { "" };
        g.d += &format!("store W@{w} {}{lane}\n", g.vals[acc - k % 3]);
    }
    g.d += &format!("store OUT@0 {}\n", g.vals[acc]);
    g.d
}

/// A description whose record words are each read early and again late: 9 to 14 words, a
/// first pass multiplies each by a constant into a sum, a second pass multiplies it by another
/// constant into the sum and stores the result back, so every loaded word lives across the
/// loop unless it is loaded again.
#[allow(dead_code)]
pub fn crowded(seed: u64) -> String {
    let mut r = Rng::new(seed);
    let n = 9 + r.next_u64() % 6;
    let mut d = format!(
        "kernel cr{seed}\nlanes 2\nregion R record bus=dm\nregion C table bus=any\n\
         region IN stream step=1 bus=dm\nregion OUT stream step=1 bus=dm\n"
    );
    (0..n).for_each(|k| d += &format!("obj R.r{k}\n"));
    (0..2 * n).for_each(|k| d += &format!("obj C.c{k} x=0.5f y=0.5f\n"));
    d += "u = load IN@0\n";
    let mut acc = "u".to_string();
    for k in 0..n {
        d += &format!("s{k} = load R.r{k}\nc{k} = load C.c{k}\n");
        d += &format!("p{k} = fmul s{k} c{k}\na{k} = fadd {acc} p{k}\n");
        acc = format!("a{k}");
    }
    for k in 0..n {
        let op = ["fadd", "fsub", "fmax"][(r.next_u64() % 3) as usize];
        d += &format!("e{k} = load C.c{}\n", n + k);
        d += &format!("q{k} = fmul s{k} e{k}\nb{k} = {op} {acc} q{k}\n");
        acc = format!("b{k}");
        d += &format!("store R.r{k} b{k}\n");
    }
    d += &format!("store OUT@0 {acc}\n");
    d
}

/// A random description being written: its text, its values and which are used.
struct Gen {
    r: Rng,
    d: String,
    vals: Vec<String>,
    used: Vec<bool>,
}

impl Gen {
    // TRLC-LINKS: REQ-TC-783, REQ-TC-784
    /// A new value `v` defined by `def`.
    fn def(&mut self, v: String, def: &str) {
        self.d += &format!("{v} = {def}\n");
        self.vals.push(v);
        self.used.push(false);
    }

    // TRLC-LINKS: REQ-TC-783, REQ-TC-784
    /// `nk` table and `ns` record objects and their loads, after the stream's.
    fn loads(&mut self, nk: u64, ns: u64) {
        for k in 0..nk {
            self.d += &format!("obj C.k{k} x=0.5f y=0.5f\n");
        }
        for k in 0..ns {
            self.d += &format!("obj S.s{k}\n");
        }
        self.def("u".into(), "load IN@0");
        for k in 0..nk {
            self.def(format!("k{k}"), &format!("load C.k{k}"));
        }
        for k in 0..ns {
            self.def(format!("s{k}"), &format!("load S.s{k}"));
        }
    }

    // TRLC-LINKS: REQ-TC-783, REQ-TC-784
    /// A chain of 4 to 15 random float operations on random earlier values.
    fn ops(&mut self) {
        let ops = ["fmul", "fadd", "fsub", "fmin", "fmax"];
        for k in 0..(4 + self.r.next_u64() % 12) {
            let op = ops[(self.r.next_u64() % ops.len() as u64) as usize];
            let n = self.vals.len() as u64;
            let (a, b) = (
                (self.r.next_u64() % n) as usize,
                (self.r.next_u64() % n) as usize,
            );
            let def = format!("{op} {} {}", self.vals[a], self.vals[b]);
            (self.used[a], self.used[b]) = (true, true);
            self.def(format!("v{k}"), &def);
        }
    }

    // TRLC-LINKS: REQ-TC-783, REQ-TC-784
    /// Every value used: the unused ones folded into the last; the result's index.
    fn fold(&mut self) -> usize {
        let unused: Vec<usize> = (0..self.vals.len() - 1)
            .filter(|&x| !self.used[x])
            .collect();
        for (k, x) in unused.into_iter().enumerate() {
            let def = format!("fadd {} {}", self.vals[self.vals.len() - 1], self.vals[x]);
            self.def(format!("w{k}"), &def);
        }
        self.vals.len() - 1
    }
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-784
/// The descriptions every emission test runs: one per statement class, six random ones.
pub fn descriptions() -> Vec<String> {
    let mut texts = vec![
        SMALL.to_string(),
        PATCHES.to_string(),
        PASS.to_string(),
        SELECT.to_string(),
        INTDIV.to_string(),
        NPTR.to_string(),
        GATHER.to_string(),
        SCATTER.to_string(),
        SCATTER_RING.to_string(),
        EXIT.to_string(),
        EXIT1.to_string(),
        RESID.to_string(),
        RESID1.to_string(),
        LANE.to_string(),
    ];
    texts.extend((1..=6).map(random));
    texts
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-784
/// The errors of `f` on each of `texts` for each CPU.
// not used by tests/race.rs
#[allow(dead_code)]
pub fn failures(texts: &[String], f: impl Fn(&str, Cpu) -> Result<(), String>) -> Vec<String> {
    let cpus = [Cpu::Adsp2146x, Cpu::Adsp2156x];
    texts
        .iter()
        .flat_map(|t| cpus.map(|cpu| f(t, cpu)))
        .filter_map(Result::err)
        .collect()
}

/// A kernel with a guard and a routine: kept values, state and table words, a fixed
/// object, a stream word, ring words of past iterations, division, selects, every test.
// used by tests/routine.rs and tests/instance.rs only
#[allow(dead_code)]
pub const RARE: &str = "
kernel rk
lanes 2
region C table bus=any
region S record bus=pm
region F fixed bus=dm
region H ring len=4 step=2 bus=pm
region IO stream step=1 circ bus=dm
region OUT stream step=1 bus=dm
obj C.k x=1.0f y=1.0f
obj S.s
obj F.e at=0
obj H.h at=0
obj IO.w at=0
obj OUT.o at=0
pin two r7 2.0
u = load IO.w
k = load C.k
e = load F.e
s = load S.s
t = fmul u k
t2 = fmul t e
n = fadd t2 s
store S.s n
store H.h t
d = fsub n s
store OUT.o d
g = fmin d d
guard call _rare if le on g keep d writes F.e
routine _rare
table half x=0.5f
state cnt int init=3
state last
block entry
  dx = keep d x
  dy = keep d y
  z = const 0.0f
  br le dx z then ev else quiet
block quiet
  c = load cnt
  br eq c then out else dec
block dec
  one = const 1
  c = isub c one
  store cnt c
  jump out
block ev
  h1 = load H.h.y back 1
  h2 = load H.h.x back 3
  w = load IO.w
  q = fdiv dy h1
  hf = load half
  r = fmul q hf
  m = fmax r h2
  a = fabs m
  i = iter
  b = bset i 2
  br set 2 b then ev2 else out
block ev2
  l = load last
  x = sel gt a l then a else w
  store last x
  store F.e.x x
  ii = trunc x
  f = float ii
  k2 = const 2.0f
  br lt f k2 then out else out2
block out2
  k4 = const 4.0f
  store F.e.y k4
  jump out
block out
  return
";
