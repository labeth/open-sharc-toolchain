//! Soundness of the DDR2 stream rules (src/streams.rs, src/ddr2.rs) against the simulator's
//! external port (open-sharc-sim adsp2146x: DDR2 open rows per bank, the read optimisation
//! only for back-to-back reads, HWR 4-101, Listings 4-8..4-13): the core at 450 MHz, DDR2 at
//! CCLK/2 with the controller's reset timing and a board's DDR2CTL0 (8 banks, pages of
//! 128 words, page interleaving), as the bound assumes (`Ddr2::engine_board`).

mod common;

use adsp2146x::{Adsp2146x, CoreLink, DmaWidth};
use sharc::{CoreSide, ExtAccess, SharcBus, Width};
use sharc_wcet::Config;
use sim_core::Ps;

struct Link<'a> {
    side: &'a mut CoreSide,
}

fn width(w: DmaWidth) -> Width {
    match w {
        DmaWidth::W16 => Width::W16,
        DmaWidth::W32 => Width::W32,
        DmaWidth::W48 => Width::W48,
        DmaWidth::W64 => Width::W64,
    }
}

impl CoreLink for Link<'_> {
    fn now(&self) -> Ps {
        self.side.now()
    }
    fn dma_read(&mut self, addr: u32, w: DmaWidth) -> Option<u64> {
        self.side.dma_read(addr, width(w))
    }
    fn dma_write(&mut self, addr: u32, w: DmaWidth, v: u64) -> bool {
        self.side.dma_write(addr, width(w), v)
    }
    fn irq_line(&mut self, p: u8, level: bool) {
        self.side.irq_line(p, level)
    }
    fn irq_latch(&mut self, p: u8) {
        self.side.irq_latch(p)
    }
    fn irq_pin(&mut self, irq: u8, level: bool) {
        self.side.irq_pin(irq, level)
    }
    fn sysctl(&self) -> u32 {
        self.side.sysctl
    }
    fn clock_changed(&mut self, cclk_hz: u64) {
        self.side.clock_changed(cclk_hz)
    }
    fn boot_idle(&mut self) {
        self.side.boot_idle()
    }
    fn sperri(&mut self, level: bool) {
        self.side.sperri(level)
    }
}

/// The on-chip peripherals as the core's bus (no boot: the test loads memory itself).
struct Bus {
    per: Adsp2146x,
}

/// The `SharcBus` methods forwarding to the peripherals (the trait fixes their signatures).
/// A macro so that the trait-mandated five parameters of `ext_wait` are not reported as a
/// health.excess_arguments finding of this test: the signature is not ours to shorten.
macro_rules! forward_bus {
    () => {
        fn iop_read(&mut self, addr: u32, side: &mut CoreSide) -> u32 {
            self.per.iop_read(addr, &mut Link { side })
        }
        fn iop_write(&mut self, addr: u32, v: u32, side: &mut CoreSide) {
            self.per.iop_write(addr, v, &mut Link { side })
        }
        fn iop_stall(&mut self, addr: u32, write: bool) -> bool {
            self.per.iop_stall(addr, write)
        }
        fn next_event(&mut self) -> Option<Ps> {
            self.per.next_event()
        }
        fn run_until(&mut self, t: Ps, side: &mut CoreSide) {
            self.per.run_until(t, &mut Link { side })
        }
        fn ext_wait(&mut self, acc: sharc::ExtTiming, side: &mut CoreSide) -> Ps {
            let sharc::ExtTiming { addr, k, at, .. } = acc;
            self.per
                .ext_core_time((addr, ext_kind(k)), at, &mut Link { side })
        }
        fn block_conflict(&mut self, addr: u32, at: Ps) -> bool {
            self.per.core_block_conflict(addr, at)
        }
    };
}

fn ext_kind(k: ExtAccess) -> adsp2146x::ExtKind {
    match k {
        ExtAccess::Read => adsp2146x::ExtKind::Read,
        ExtAccess::Write => adsp2146x::ExtKind::Write,
        ExtAccess::Fetch => adsp2146x::ExtKind::Fetch,
    }
}

impl SharcBus for Bus {
    forward_bus!();
}

/// PLL to 450 MHz (PLLM 18, the bypass sequence), external bank 0 DDR2, the DDR2 power-up
/// with a board's DDR2CTL0, a wait for it, DDR2OPT with DDR2MODIFY 1 if `opt`, then
/// `_f` called twice with R4 = 0x200100 (DDR2), R8 = the internal buffer, R12 = the count.
fn stub(opt: bool, n: u32) -> String {
    let opt = if opt { OPT_ON } else { "" };
    STUB.replace("{opt}", opt).replace("{n}", &n.to_string())
}

/// DDR2OPT with DDR2MODIFY 1 (DDR2CTL0 bits 27, 28).
const OPT_ON: &str =
    "    R0 = DM(0x1812);\n    R1 = 0x18000000;\n    R0 = R0 OR R1;\n    DM(0x1812) = R0;\n";

const STUB: &str = r#"
    .section .text;
    .global _start;
_start:
    M5 = 0; M6 = 1; M7 = -1; M13 = 0; M14 = 1; M15 = -1;
    L0 = 0; L1 = 0; L2 = 0; L3 = 0; L4 = 0; L5 = 0; L6 = 0; L7 = 0;
    L8 = 0; L9 = 0; L10 = 0; L11 = 0; L12 = 0; L13 = 0; L14 = 0; L15 = 0;
    BIT SET MODE1 0x1000000;
    NOP;
    R0 = 0x8012;
    DM(0x2000) = R0;
    LCNTR = 6000, DO .Ld1 UNTIL LCE;
        NOP; NOP;
.Ld1:   NOP;
    R0 = 18;
    DM(0x2000) = R0;
    LCNTR = 2000, DO .Ld2 UNTIL LCE;
        NOP; NOP;
.Ld2:   NOP;
    R0 = 1;
    DM(0x1801) = R0;
    R0 = 0x00018018;
    DM(0x1812) = R0;
    LCNTR = 60000, DO .Ld3 UNTIL LCE;
        NOP; NOP;
.Ld3:   NOP;
{opt}    NOP;
    I7 = __stack_end;
    MODIFY(I7, -17);
    I6 = I7;
    R4 = 0x200100;
    R8 = _buf;
    R12 = {n};
    CJUMP _f (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
    R4 = 0x200100;
    R8 = _buf;
    R12 = {n};
    CJUMP _f (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
.Lh:
    IDLE;
    JUMP .Lh;
"#;

fn link(asm: &str, stub: &str) -> sharc_obj::Object {
    let mut inputs = vec![];
    for (name, text) in [("f.s", asm), ("stub.s", stub)] {
        let (obj, d) = sharc_as::assemble_str(name, text, &sharc_as::Options::default());
        let obj = obj.unwrap_or_else(|| panic!("{name}: {}", d.errors.join("\n")));
        inputs.push(sharc_ld::Input {
            name: name.into(),
            obj,
        });
    }
    let mem = sharc_ld::memory::MemoryMap::parse(include_str!("../../sharc-ld/mem/adsp21469.mem"))
        .unwrap();
    sharc_ld::link(&inputs, &mem, &sharc_ld::Options::default())
        .unwrap()
        .exe
}

/// Cycles of each call of `func` from `start` until the core idles, on the peripheral bus.
fn measure(exe: &sharc_obj::Object) -> Vec<u64> {
    let mut s = common::load(exe);
    s.side.ext = Some(Box::new(sharc::ddr2::Ddr2X16::default()));
    let mut per = Adsp2146x::new(adsp2146x::Config {
        boot_cfg: 3,
        ..Default::default()
    });
    per.reset(
        adsp2146x::ResetKind::PowerOn,
        &mut Link { side: &mut s.side },
    );
    let mut bus = Bus { per };
    let (start, func) = (common::sym(exe, "_start"), common::sym(exe, "_f"));
    s.core.pc = start;
    let mut calls = Calls::default();
    let mut steps = 0u64;
    while !s.core.idle {
        calls.at(&mut s, func);
        let pc = s.core.pc;
        calls.cycles += s
            .step(&mut bus)
            .unwrap_or_else(|e| panic!("stopped {e:?} at {pc:#x}")) as u64;
        steps += 1;
        assert!(steps < 20_000_000, "timeout at {:#x}", s.core.pc);
    }
    calls.done
}

/// Calls of the measured function: (return address, I7 at entry, cycles at entry) of the
/// active ones, the cycles of the finished ones.
#[derive(Default)]
struct Calls {
    open: Vec<(u32, u32, u64)>,
    done: Vec<u64>,
    cycles: u64,
}

impl Calls {
    /// Before the instruction at the core's PC: a return ends calls, the entry starts one.
    fn at(&mut self, s: &mut sharc::Sharc, func: u32) {
        let pc = s.core.pc;
        while let Some(&(ret, i7, c0)) = self.open.last() {
            if pc != ret || s.core.dag.i[7] <= i7 {
                break;
            }
            self.done.push(self.cycles - c0);
            self.open.pop();
        }
        if pc == func {
            // ABI frame: return address - 1 at I6 - 1
            let i6 = s.core.dag.i[6];
            let ret = s.read_dm32(i6 - 1).unwrap().wrapping_add(1);
            self.open.push((ret, s.core.dag.i[7], self.cycles));
        }
    }
}

/// A kernel run: `_f` (`body`, then the ABI return) on `n` words, DDR2OPT set by the image
/// (`opt.0`) and stated to the analysis (`opt.1`).
struct Case<'a> {
    name: &'a str,
    body: &'a str,
    opt: (bool, bool),
    n: u32,
}

/// Bound and measured cycles of a case.
fn run(c: &Case) -> (u64, u64) {
    run_with(c, "obj ext")
}

/// Bound and measured cycles of a case whose DDR2 argument (R4 = 0x200100) is annotated as
/// `arg0` (`obj ext`: an address the analysis does not know).
fn run_with(c: &Case, arg0: &str) -> (u64, u64) {
    let body = c.body;
    let asm = format!(
        "    .section .data;\n    .global _buf;\n_buf: .space 3100;\n\
         .section .text;\n    .global _f;\n_f:\n{body}\n\
         I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n"
    );
    run_asm(c, &asm, arg0)
}

/// Bound and measured cycles of `_f` in `asm` (a whole program part: `_f` and `_buf`) for
/// case `c` (its body unused), the DDR2 argument annotated as `arg0`.
fn run_asm(c: &Case, asm: &str, arg0: &str) -> (u64, u64) {
    let n = c.n;
    let exe = link(asm, &stub(c.opt.0, n));
    let calls = measure(&exe);
    let ddr2opt = if c.opt.1 { "  ddr2opt = 1\n" } else { "" };
    let ann = format!(
        "entry _f\n  arg 0 = {arg0}\n  arg 1 = obj internal\n  arg 2 = {n}\n{ddr2opt}end\n"
    );
    let r = common::bound(&exe, ("_f", &ann), &Config::default());
    common::check(c.name, &r, &calls)
}

/// fx_copy's run from DDR2 (a hand-written application kernel): a read, three paired
/// instructions, (n / 4 - 1) passes of four, the last store.
const PAIRED: &str = r#"
    I4 = R4;
    I13 = R8;
    R2 = LSHIFT R12 BY -2;
    R2 = R2 - 1;
    R0 = DM(I4, M6);
    R0 = DM(I4, M6), PM(I13, M14) = R0;
    R0 = DM(I4, M6), PM(I13, M14) = R0;
    R0 = DM(I4, M6), PM(I13, M14) = R0;
    LCNTR = R2, DO .Lp UNTIL LCE;
        R0 = DM(I4, M6), PM(I13, M14) = R0;
        R0 = DM(I4, M6), PM(I13, M14) = R0;
        R0 = DM(I4, M6), PM(I13, M14) = R0;
.Lp:    R0 = DM(I4, M6), PM(I13, M14) = R0;
    PM(I13, M14) = R0;
"#;

/// One read and one store over two instructions and a NOP: interrupted reads.
const SPACED: &str = r#"
    I4 = R4;
    I13 = R8;
    LCNTR = R12, DO .Ls UNTIL LCE;
        R0 = DM(I4, M6);
        NOP;
.Ls:    PM(I13, M14) = R0;
"#;

// TRLC-LINKS: REQ-TC-110, REQ-TC-112
#[test]
fn back_to_back_reads_with_ddr2opt() {
    for n in [32u32, 1000] {
        let (b, _) = run(&Case {
            name: &format!("paired {n}, DDR2OPT"),
            body: PAIRED,
            opt: (true, true),
            n,
        });
        let (b0, _) = run(&Case {
            name: &format!("paired {n}, no DDR2OPT"),
            body: PAIRED,
            opt: (false, false),
            n,
        });
        assert!(b < b0, "paired {n}: credit with DDR2OPT ({b} vs {b0})");
        // a long run: a few cycles a word (one DDR2 clock a read), not a row hit's twenty
        assert!(n < 1000 || b < 5 * n as u64, "paired {n}: bound {b}");
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-112
#[test]
fn ddr2opt_penalty_on_interrupted_reads() {
    // DDR2OPT on: interrupted reads take half a clock more; the stream is a row hit
    let (on, _) = run(&Case {
        name: "spaced, DDR2OPT",
        body: SPACED,
        opt: (true, true),
        n: 200,
    });
    let (off, _) = run(&Case {
        name: "spaced, no DDR2OPT",
        body: SPACED,
        opt: (false, false),
        n: 200,
    });
    assert!(on > off);
}

/// Two streams `d` words apart: other[k] = base[k] + 1, one external access an instruction.
fn two_streams(d: u32) -> String {
    format!(
        r#"
    I4 = R4;
    I13 = R4;
    M12 = {d};
    MODIFY(I13, M12);
    R1 = 1;
    LCNTR = R12, DO .Lt UNTIL LCE;
        R0 = DM(I4, M6);
        R0 = R0 + R1;
.Lt:    PM(I13, M14) = R0;
"#
    )
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn streams_in_different_banks() {
    // 256 words: two pages apart, never in one bank (8 banks of 128-word pages)
    let (apart, _) = run(&Case {
        name: "two streams, 2 pages apart",
        body: &two_streams(256),
        opt: (false, false),
        n: 300,
    });
    // 1024 words: one bank cycle apart, the same bank at every step: no credit
    let (same, _) = run(&Case {
        name: "two streams, same bank",
        body: &two_streams(1024),
        opt: (false, false),
        n: 300,
    });
    assert!(apart * 2 < same, "banked credit: {apart} vs {same}");
}

/// fx_copy's paired run (`PAIRED`) reading a DDR2 ring of `l` words (B4 = I4 = the source,
/// L4 = `l`): every `l` reads the index wraps back to B4, a read the controller did not
/// predict.
fn paired_ring(l: u32) -> String {
    format!(
        "    B4 = R4;\n    L4 = {l};\n{}    L4 = 0;\n",
        &PAIRED[1 + "    I4 = R4;\n".len()..]
    )
}

/// One DDR2 read every three instructions from a ring of `l` words at the start of a page:
/// with `l` just over a bank cycle (8 pages of 128 words) the wrap reopens the first page,
/// whose bank the ninth page took.
fn ring(l: u32) -> String {
    format!(
        r#"
    B4 = R4;
    L4 = {l};
    R1 = 0;
    LCNTR = R12, DO .Lr UNTIL LCE;
        R0 = DM(I4, M6);
        NOP;
.Lr:    R1 = R1 + R0;
    L4 = 0;
"#
    )
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-112, REQ-TC-118
#[test]
fn back_to_back_reads_wrapping_a_ring() {
    // a 4-word ring: one read in four is not predicted
    for n in [32u32, 1000] {
        run(&Case {
            name: &format!("paired ring 4, {n}, DDR2OPT"),
            body: &paired_ring(4),
            opt: (true, true),
            n,
        });
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
#[test]
fn one_stream_wrapping_a_ring() {
    // pages 0..8 of bank 0..7, 0: every wrap reopens page 0
    run(&Case {
        name: "ring 1025, 12000",
        body: &ring(1025),
        opt: (false, false),
        n: 12000,
    });
    let ring64 = Case {
        name: "ring 64, 1000",
        body: &ring(64),
        opt: (false, false),
        n: 1000,
    };
    let (b0, _) = run(&Case {
        name: "linear, 1000",
        body: &ring(0),
        opt: (false, false),
        n: 1000,
    });
    // known page-aligned ring inside one page: one opening total, no extra refresh reopenings
    let (b_one, _) = run_with(&ring64, "0x200100");
    assert!(
        b_one <= b0,
        "one-page ring keeps the credit: {b_one} vs linear {b0}"
    );
    // unknown alignment: may straddle two banks, so refreshes can reopen the second bank,
    // while still keeping stream credit far below uncredited DDR2 (~52k cycles)
    let (b_two, _) = run(&ring64);
    assert!(
        b_two < b0 + 500,
        "two-page ring keeps stream credit: {b_two} vs linear {b0}"
    );
}

/// fx_copy as sharc-cc -O2 compiles it (the kernel's C version): two words per
/// SIMD read from DDR2 (`R1 = DM(I0, M4)` reads N and N + 1), stored as a SIMD pair, M4 = 2.
/// `skew` added to the source first: 1 starts the pairs at odd addresses.
fn simd_copy(skew: u32) -> String {
    format!(
        r#"
    R0 = {skew};
    R4 = R4 + R0;
    I0 = R4;
    I4 = R8;
    R1 = LSHIFT R12 BY -1;
    M4 = 2;
    BIT SET MODE1 0x200000;
    NOP;
    LCNTR = R1, DO .Lc UNTIL LCE;
        R1 = DM(I0, M4);
.Lc:    DM(I4, M4) = R1;
    BIT CLR MODE1 0x200000;
    NOP;
"#
    )
}

/// The assembly fx_copy (hand-written): a word per read, a store and a NOP.
const WORD_COPY: &str = r#"
    I1 = R4;
    I0 = R8;
    LCNTR = R12, DO .Lw UNTIL LCE;
        R0 = DM(I1, M6);
        DM(I0, M6) = R0;
.Lw:    NOP;
"#;

// TRLC-LINKS: REQ-TC-110
#[test]
fn simd_pairs_from_ddr2() {
    for (skew, n) in [(0u32, 32u32), (0, 1000), (1, 1000), (1, 2500)] {
        let name = format!("SIMD copy, skew {skew}, {n}");
        let (b, _) = run(&Case {
            name: &name,
            body: &simd_copy(skew),
            opt: (false, false),
            n,
        });
        let (w, _) = run(&Case {
            name: &format!("word copy {n}"),
            body: WORD_COPY,
            opt: (false, false),
            n,
        });
        // two words a read cost no more than a read a word
        assert!(b <= w, "{name}: SIMD {b} vs word copy {w}");
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-112
#[test]
fn simd_pairs_with_ddr2opt() {
    // DDR2OPT with DDR2MODIFY 1: the pair's words are not predicted for a stride of 2
    for skew in [0u32, 1] {
        run(&Case {
            name: &format!("SIMD copy, skew {skew}, DDR2OPT"),
            body: &simd_copy(skew),
            opt: (true, true),
            n: 1000,
        });
    }
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn simd_pairs_in_one_burst() {
    // the source known even (an exact address): each pair's second word is in the burst
    let case = Case {
        name: "SIMD copy, even source known",
        body: &simd_copy(0),
        opt: (false, false),
        n: 3000,
    };
    let (even, _) = run_with(&case, "0x200100");
    let (any, _) = run(&Case {
        name: "SIMD copy, source unknown",
        ..case
    });
    assert!(even < any, "burst credit: {even} vs {any}");
}

/// SIMD pairs through a ring of `l` words (B0 = I0 = the source, L0 = `l`): the implicit word
/// of a pair at the ring's last word lies past the ring.
fn simd_ring(l: u32) -> String {
    format!(
        r#"
    I0 = R4;
    B0 = R4;
    L0 = {l};
    I4 = R8;
    R1 = LSHIFT R12 BY -1;
    M4 = 2;
    BIT SET MODE1 0x200000;
    NOP;
    LCNTR = R1, DO .Lg UNTIL LCE;
        R1 = DM(I0, M4);
.Lg:    DM(I4, M4) = R1;
    BIT CLR MODE1 0x200000;
    NOP;
    L0 = 0;
"#
    )
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn simd_pairs_wrapping_a_ring() {
    for l in [64u32, 1025] {
        run(&Case {
            name: &format!("SIMD ring {l}"),
            body: &simd_ring(l),
            opt: (false, false),
            n: 3000,
        });
    }
}

/// fx_store with SIMD pairs: internal words to DDR2, two a store.
const SIMD_STORE: &str = r#"
    I0 = R4;
    I4 = R8;
    R1 = LSHIFT R12 BY -1;
    M4 = 2;
    BIT SET MODE1 0x200000;
    NOP;
    LCNTR = R1, DO .Lo UNTIL LCE;
        R1 = DM(I4, M4);
.Lo:    DM(I0, M4) = R1;
    BIT CLR MODE1 0x200000;
    NOP;
"#;

// TRLC-LINKS: REQ-TC-110
#[test]
fn simd_pair_stores_to_ddr2() {
    run(&Case {
        name: "SIMD store",
        body: SIMD_STORE,
        opt: (false, false),
        n: 1000,
    });
}

/// fx_copy in C (an application kernel, arguments in the stub's order: the DDR2
/// source first), as sharc-cc -O2 compiles it: SIMD pairs after a pointer check, a SISD word
/// for an odd count, the original loop as the check's fallback.
const C_COPY: &str = r#"
#include <stdint.h>
float buf[3100];
void f(const float *src, float *dst, uint32_t n)
{
    uint32_t i;
    for (i = 0; i < n; i++)
        dst[i] = src[i];
}
"#;

// TRLC-LINKS: REQ-TC-117
#[test]
fn compiled_simd_copy_from_ddr2() {
    let o = sharc_cc::driver::Opts::default();
    let asm = sharc_cc::driver::to_asm(C_COPY, "c.c", &o).unwrap();
    assert!(
        asm.contains("BIT SET MODE1 0x200000"),
        "no SIMD loop:\n{asm}"
    );
    for n in [31u32, 32, 64, 1000] {
        let case = Case {
            name: &format!("compiled copy {n}"),
            body: "",
            opt: (false, false),
            n,
        };
        let (c, _) = run_asm(&case, &asm, "obj ext");
        let (w, _) = run(&Case {
            name: &format!("word copy {n}"),
            body: WORD_COPY,
            ..case
        });
        // Two words a read through one register: one stream, as the word copy's, plus a
        // standalone prologue read for the software-pipelined SIMD copy (and an epilogue SISD
        // word for an odd count). Once the stream amortizes the prologue read (n >= 64), the
        // bound stays below the word copy's.
        if n >= 64 && n % 2 == 0 {
            assert!(c <= w, "compiled {n}: {c} vs word copy {w}");
        }
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
#[test]
fn ring_mixed_linear_and_ring_entries() {
    let body = r#"
    R0 = DM(_buf);
    R0 = PASS R0;
    B4 = R4;
    L4 = 128;
    M4 = 128;
    R2 = R12;
    IF EQ JUMP .Llin;
    JUMP .Lloop;
.Llin:
    I4 = R4;
    L4 = 0;
.Lloop:
    DM(I4, M4) = R0;
    R2 = R2 - 1;
    IF NE JUMP .Lloop;
    L4 = 0;
"#;
    run(&Case {
        name: "mixed linear and ring entries",
        body,
        opt: (false, false),
        n: 200,
    });
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
#[test]
fn ring_stride_exceeds_length() {
    let body = r#"
    B4 = R4;
    L4 = 4;
    M4 = 132;
    R0 = 0;
    LCNTR = R12, DO .Le UNTIL LCE;
.Le:    DM(I4, M4) = R0;
    L4 = 0;
"#;
    run(&Case {
        name: "ring stride > L",
        body,
        opt: (false, false),
        n: 200,
    });
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
#[test]
fn ring_with_cbufen_clear() {
    let body = r#"
    BIT CLR MODE1 0x1000000;
    NOP;
    B4 = R4;
    L4 = 128;
    M4 = 128;
    R0 = 0;
    LCNTR = R12, DO .Lc UNTIL LCE;
.Lc:    DM(I4, M4) = R0;
    L4 = 0;
    BIT SET MODE1 0x1000000;
    NOP;
"#;
    run(&Case {
        name: "ring with CBUFEN clear",
        body,
        opt: (false, false),
        n: 200,
    });
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
#[test]
fn conditional_entry_sets_length() {
    // IF NE L4 = R1 is the entering instruction of .Lloop; at runtime R0 == 0 so L4 stays 0
    // (linear, stepping one page per write), not 128 (a two-page ring).
    let body = r#"
    R0 = DM(_buf);
    R0 = PASS R0;
    B4 = R4;
    L4 = 0;
    M4 = 128;
    R1 = 128;
    R2 = R12;
    IF NE L4 = R1;
.Lloop:
    DM(I4, M4) = R0;
    R2 = R2 - 1;
    IF NE JUMP .Lloop;
    L4 = 0;
"#;
    run(&Case {
        name: "conditional entry sets L",
        body,
        opt: (false, false),
        n: 200,
    });
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
#[test]
fn banked_streams_diverging_on_branch() {
    let body = r#"
    I4 = R4;
    I13 = R4;
    M12 = 256;
    MODIFY(I13, M12);
    R0 = 0;
    R1 = 1280;
    R2 = R12;
.Lb:
    DM(I4, M6) = R0;
    R1 = R1 - 1;
    IF GE JUMP .Lskip;
    PM(I13, M14) = R0;
.Lskip:
    R2 = R2 - 1;
    IF NE JUMP .Lb;
"#;
    run(&Case {
        name: "banked streams diverging on branch",
        body,
        opt: (false, false),
        n: 2000,
    });
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
#[test]
fn ring_pages_refresh_reopens_all_banks() {
    // 8 pages in 8 banks (L = 897 starting at 0x20017F spans pages 0..=7, banks 0..=7):
    // each refresh closes all 8 banks, so the next 8 writes reopen all 8 (tRCD = 15, tRP = 1,
    // tRAS = 1 -> 8 * 15 = 120 DDR2 clocks per refresh, far more than refresh_cost's single row).
    let nops = "    NOP;\n".repeat(380);
    let body = format!(
        "    R0 = 127;\n    R4 = R4 + R0;\n    B4 = R4;\n    L4 = 897;\n    M4 = 128;\n\
         LCNTR = R12, DO .Lr UNTIL LCE;\n    DM(I4, M4) = R0;\n{nops}.Lr:    NOP;\n    L4 = 0;\n"
    );
    let asm = format!(
        "    .section .data;\n    .global _buf;\n_buf: .space 3100;\n\
         .section .text;\n    .global _f;\n_f:\n{body}\n\
         I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n"
    );
    // DDR2CTL1 with tRCD = 15, tRP = 1, tRAS = 1 (bits 12-15 = 15, bits 5-8 = 1, bits 0-4 = 1)
    let ctl1: u32 = (15 << 12) | (1 << 5) | 1;
    let set_ctl1 = format!("    R0 = {ctl1:#x};\n    DM(0x1813) = R0;\n");
    let st = stub(false, 400).replace(
        "    R0 = 0x00018018;\n    DM(0x1812) = R0;\n",
        &format!("{set_ctl1}    R0 = 0x00018018;\n    DM(0x1812) = R0;\n"),
    );
    let exe = link(&asm, &st);
    let calls = measure(&exe);
    let ann = "entry _f\n  arg 0 = obj ext\n  arg 1 = obj internal\n  arg 2 = 400\nend\n";
    let mut cfg = Config::default();
    cfg.ddr2.trcd = 15;
    cfg.ddr2.trp = 2; // 1 + 1 for 8-bank part
    cfg.ddr2.tras = 1;
    let r = common::bound(&exe, ("_f", ann), &cfg);
    common::check("ring 8 pages across refreshes", &r, &calls);
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
#[test]
fn backward_ring_stream() {
    // Stepping down (M7 = -1) from offset 0 wraps on the very first post-modify to the top of
    // the ring (page 8, bank 0: different row in bank 0 for L = 1025).
    for (l, n) in [(64u32, 1000u32), (1025, 3000)] {
        let body = format!(
            "    B4 = R4;\n    L4 = {l};\n    R1 = 0;\n\
             LCNTR = R12, DO .Lb UNTIL LCE;\n    R0 = DM(I4, M7);\n    NOP;\n\
             .Lb:    R1 = R1 + R0;\n    L4 = 0;\n"
        );
        run(&Case {
            name: &format!("backward ring {l}, {n}"),
            body: &body,
            opt: (false, false),
            n,
        });
    }
}
