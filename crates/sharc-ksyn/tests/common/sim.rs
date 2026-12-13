// SPDX-License-Identifier: GPL-3.0-or-later
//! The simulator harness of the emission tests: a stub that calls the kernel function with
//! its arguments (the instance, stream buffers, then the count; R4, R8, R12, then the
//! caller's stack, docs/abi.md), the link with one buffer per stream and an instance
//! (`_inst` DM part, `_inst_pm` PM part, REQ-TC-882), and the loaded simulator.

use sharc::Sharc;
use sharc_isa::target::Cpu;
use sharc_ksyn::emit::Kernel;

/// Words of each stream buffer.
pub const BUF: u32 = 64;

/// The stub before its argument words: modes, stack, frame.
const STUB_HEAD: &str = "
    .section .text;
    .global _start;
_start:
    M5 = 0; M6 = 1; M7 = -1; M13 = 0; M14 = 1; M15 = -1;
    L0 = 0; L1 = 0; L2 = 0; L3 = 0; L4 = 0; L5 = 0; L6 = 0; L7 = 0;
    L8 = 0; L9 = 0; L10 = 0; L11 = 0; L12 = 0; L13 = 0; L14 = 0; L15 = 0;
    BIT SET MODE1 0x1010000;
    BIT CLR MODE1 0x8000;
    NOP;
    I7 = __stack_end;
    MODIFY(I7, -17);
    I6 = I7;
    I0 = __t_args;
";

// TRLC-LINKS: REQ-TC-783, REQ-TC-799
/// A stub that calls `func` with `n` argument words from `__t_args` (three in R4, R8, R12,
/// the rest as the caller's outgoing stack words at `I7 + 1 ...`) and idles.
pub fn stub(func: &str, n: usize) -> String {
    let mut s = format!(
        ".section .data;\n.global __t_args;\n__t_args: .space {};\n",
        n.max(3)
    );
    s += STUB_HEAD;
    for r in [4, 8, 12] {
        s += &format!("    R{r} = DM(I0, M6);\n");
    }
    for k in 0..n.saturating_sub(3) {
        s += &format!("    R0 = DM(I0, M6);\n    DM({}, I7) = R0;\n", k + 1);
    }
    s += &format!(
        "    CJUMP {func} (DB);\n    DM(I7, M7) = R2;\n    DM(I7, M7) = PC;\n.Lt_halt:\n    IDLE;\n    JUMP .Lt_halt;\n"
    );
    s
}

// TRLC-LINKS: REQ-TC-783
/// The memory map the linker places a CPU's program with.
fn mem_map(cpu: Cpu) -> sharc_ld::memory::MemoryMap {
    let file = if cpu == Cpu::Adsp2146x {
        "adsp21469.mem"
    } else {
        "adsp21569.mem"
    };
    let path = format!("{}/../sharc-ld/mem/{file}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(path).expect("memory map");
    sharc_ld::memory::MemoryMap::parse(&text).expect("parses")
}

// TRLC-LINKS: REQ-TC-783
/// The buffers of kernel `k`: one per stream, at least two.
pub fn buffers(k: &Kernel) -> Vec<String> {
    (0..k.streams.max(2)).map(|b| format!("_buf{b}")).collect()
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-799
/// A linked program: the kernel, the stub, stream buffers and an empty guard routine.
pub fn link(k: &Kernel, (func, guard): (&str, &str), cpu: Cpu) -> sharc_obj::Object {
    link_routine(k, (func, guard, "RTS;"), cpu)
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-871
/// [`link`] with guard routine `body` (instructions ending with its return).
#[allow(dead_code)]
pub fn link_routine(
    k: &Kernel,
    (func, guard, body): (&str, &str, &str),
    cpu: Cpu,
) -> sharc_obj::Object {
    let text = match guard.is_empty() {
        true => String::new(),
        false => format!(".section .text;\n.global {guard};\n{guard}:\n{body}\n"),
    };
    link_text(k, (func, &text), cpu)
}

/// A run-time division stand-in (docs/abi.md call and return): R0 = R4, and every other
/// caller-saved data and index register it may write written.
const FDIV: &str = "
.section .text;
.global __sharc_fdiv;
__sharc_fdiv:
    R0 = R4;
    R1 = 0x11; R2 = 0x22; R4 = 0x44; R8 = 0x88; R12 = 0xCC;
    I4 = 0x4444; I13 = 0x1313;
    I12 = DM(M7, I6);
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
";

// TRLC-LINKS: REQ-TC-783, REQ-TC-885
/// [`link`] with assembly `text` (a guard routine and its data) and a run-time division
/// stand-in.
#[allow(dead_code)]
pub fn link_text(k: &Kernel, (func, text): (&str, &str), cpu: Cpu) -> sharc_obj::Object {
    let mut extra = ".section .data;\n".to_string();
    for b in buffers(k) {
        extra += &format!(".global {b};\n{b}: .space {BUF};\n");
    }
    // a second instance and buffer set, and two words for a test's routine (REQ-TC-884)
    for b in buffers(k) {
        extra += &format!(".global {b}B;\n{b}B: .space {BUF};\n");
    }
    extra += ".global _t_flag;\n_t_flag: .space 1;\n.global _t_n;\n_t_n: .space 1;\n";
    for i in ["_inst", "_inst2"] {
        extra += &format!(".global {i};\n{i}: .space {};\n", k.inst.dm.max(1));
    }
    extra += ".section .pmdata;\n";
    for i in ["_inst_pm", "_inst2_pm"] {
        extra += &format!(".global {i};\n{i}: .space {};\n", k.inst.pm.max(1));
    }
    extra += text;
    extra += FDIV;
    let stub = stub(func, k.streams + 2);
    let opts = sharc_as::Options {
        cpu,
        ..Default::default()
    };
    let inputs = [("k.s", k.asm.as_str()), ("x.s", &extra), ("stub.s", &stub)]
        .iter()
        .map(|(name, text)| {
            let (obj, d) = sharc_as::assemble_str(name, text, &opts);
            sharc_ld::Input {
                name: (*name).into(),
                obj: obj.unwrap_or_else(|| panic!("{name}: {}", d.errors.join("\n"))),
            }
        })
        .collect::<Vec<_>>();
    sharc_ld::link(&inputs, &mem_map(cpu), &sharc_ld::Options::default())
        .expect("links")
        .exe
}

// TRLC-LINKS: REQ-TC-783
/// The address of symbol `n`.
pub fn sym(exe: &sharc_obj::Object, n: &str) -> u32 {
    exe.symbols.iter().find(|s| s.name == n).expect(n).value
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-799
/// The simulator with program `exe` loaded, its blocks and buffers holding 1.0, and the
/// stub's arguments for kernel `k` running `count` iterations.
pub fn loaded(exe: &sharc_obj::Object, k: &Kernel, count: u32) -> Sharc {
    let mut s = Sharc::new(450_000_000);
    let cpu = Cpu::from_elf_flags(exe.flags).unwrap_or_default();
    if cpu.has_dp() {
        s.set_cpu(cpu);
    }
    let loadable = |x: &&sharc_obj::Section| x.flags.alloc && !x.flags.nobits && !x.data.is_empty();
    for sec in exe.sections.iter().filter(loadable) {
        load_section(&mut s, sec);
    }
    let one = 1.0f32.to_bits();
    let bufs = buffers(k);
    for b in &bufs {
        s.write_dm32(sym(exe, b), &vec![one; BUF as usize])
            .expect("buffer");
    }
    let inst = sym(exe, "_inst");
    fill_inst(&mut s, k, (inst, sym(exe, "_inst_pm")));
    let mut args = vec![inst];
    args.extend(bufs[..k.streams].iter().map(|b| sym(exe, b)));
    args.push(count);
    s.write_dm32(sym(exe, "__t_args"), &args).expect("args");
    s.core.pc = sym(exe, "_start");
    s
}

// TRLC-LINKS: REQ-TC-884
/// Call the kernel again from the stub with arguments `args` (instance, streams, count) and
/// run until the stub idles.
#[allow(dead_code)]
pub fn call(s: &mut Sharc, exe: &sharc_obj::Object, args: &[u32]) {
    s.write_dm32(sym(exe, "__t_args"), args).expect("args");
    s.core.pc = sym(exe, "_start");
    s.core.idle = false;
    run(s);
}

// TRLC-LINKS: REQ-TC-884
/// Run until the stub idles (a bounded number of steps).
#[allow(dead_code)]
pub fn run(s: &mut Sharc) {
    let mut n = 0u32;
    while !s.core.idle {
        s.step(&mut sharc::NullBus).expect("runs");
        n += 1;
        assert!(n < 2_000_000, "the call does not return");
    }
}

// TRLC-LINKS: REQ-TC-882
/// An instance of kernel `k` at `dm` and `pm`: its blocks holding 1.0, its kept words 0,
/// word 0 the PM part's address.
pub fn fill_inst(s: &mut Sharc, k: &Kernel, (dm, pm): (u32, u32)) {
    let one = 1.0f32.to_bits();
    s.write_dm32(dm, &vec![0; k.inst.dm.max(1) as usize])
        .expect("instance");
    for (j, b) in k.layout.blocks.iter().enumerate() {
        if let Some(at) = k.inst.blocks[j] {
            let base = block_base(b.bus, (dm, pm)) + at;
            s.write_dm32(base, &vec![one; b.words as usize])
                .expect("block");
        }
    }
    if k.inst.pm > 0 {
        s.write_dm32(dm, &[pm]).expect("pm part");
    }
}

// TRLC-LINKS: REQ-TC-882
/// The address of block `b`'s word 0 in the instance at `dm` and `pm`.
#[allow(dead_code)]
pub fn block_addr(k: &Kernel, b: usize, inst: (u32, u32)) -> Option<u32> {
    let at = k.inst.blocks[b]?;
    Some(block_base(k.layout.blocks[b].bus, inst) + at)
}

fn block_base(bus: sharc_ksyn::mrt::Bus, (dm, pm): (u32, u32)) -> u32 {
    if bus == sharc_ksyn::mrt::Bus::Pm {
        pm
    } else {
        dm
    }
}

// TRLC-LINKS: REQ-TC-783
/// Load one section: code words, or data words through DMA.
fn load_section(s: &mut Sharc, sec: &sharc_obj::Section) {
    if sec.width == sharc_obj::Width::W48 {
        s.load_pm48(sec.addr, &sec.data).expect("code loads");
        return;
    }
    for (a, w) in (sec.addr..).zip(&sec.data) {
        assert!(s.side.dma_write(a, sharc::Width::W32, *w & 0xFFFF_FFFF));
    }
}
