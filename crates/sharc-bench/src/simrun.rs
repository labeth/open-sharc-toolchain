// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! End-to-end harness shared with sharc-cc's simulator tests (`tests/simrun` there re-exports
//! this module): compile -> sharc-as -> sharc-ld (default 21469 map) -> load into the `sharc`
//! simulator -> run a test stub that calls one function, or a whole C program from `_start`,
//! and read the results.

use sharc::{NullBus, Sharc};
use sharc_obj::{Object, Width};

/// Test stub: sets up the ABI state (docs/abi.md), loads argument registers and stack
/// arguments from `__t_args`, calls `__t_fn` through its address in `__t_target`, stores R0/R1
/// to `__t_ret` and idles.
pub const STUB: &str = r#"
    .section .data;
    .global __t_args;
__t_args:
    .space 16;
    .global __t_ret;
__t_ret:
    .space 2;
    .global __t_nstack;
__t_nstack:
    .space 1;
    .section .text;
    .global _start;
_start:
    M5 = 0;
    M6 = 1;
    M7 = -1;
    M13 = 0;
    M14 = 1;
    M15 = -1;
    L0 = 0; L1 = 0; L2 = 0; L3 = 0; L4 = 0; L5 = 0; L6 = 0; L7 = 0;
    L8 = 0; L9 = 0; L10 = 0; L11 = 0; L12 = 0; L13 = 0; L14 = 0; L15 = 0;
    // IRPTEN, RND32 and CBUFEN: the machine state of docs/abi.md, as crt0 leaves it.
    BIT SET MODE1 0x1011000;
    BIT CLR MODE1 0x8000;
    NOP;
    I7 = __stack_end;
    MODIFY(I7, -17);
    I6 = I7;
    I0 = __t_args;
    R4 = DM(I0, M6);
    R8 = DM(I0, M6);
    R12 = DM(I0, M6);
    // stack arguments: copy __t_args[3..3+n] to DM(1 + k, I7) .. in order
    R0 = DM(__t_nstack);
    R0 = PASS R0;
    IF EQ JUMP .Lt_call;
    I1 = MODIFY(I7, 1);
.Lt_copy:
    R1 = DM(I0, M6);
    DM(I1, M6) = R1;
    R0 = R0 - 1;
    IF NE JUMP .Lt_copy;
    // the callee's frame starts below the stack arguments
.Lt_call:
    CJUMP __t_fn (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
    DM(__t_ret) = R0;
    DM(__t_ret + 1) = R1;
.Lt_halt:
    IDLE;
    JUMP .Lt_halt;
"#;

#[derive(Debug)]
pub struct Linked {
    pub exe: Object,
}

impl Linked {
    // TRLC-LINKS: REQ-TC-070
    pub fn sym(&self, n: &str) -> u32 {
        self.exe
            .symbols
            .iter()
            .find(|s| s.name == n)
            .unwrap_or_else(|| panic!("no symbol {}", n))
            .value
    }
}

/// Assembles and links `asm` (which must define the function `func`) with the stub.
// TRLC-LINKS: REQ-TC-070
pub fn build(asm: &str, func: &str) -> Result<Linked, String> {
    build_for(asm, func, sharc_isa::target::Cpu::default())
}

/// [`build`] for processor `cpu`: its assembler and its default memory map; [`run`] then
/// runs the program on that processor's core (the executable's flags name it).
// TRLC-LINKS: REQ-TC-070, REQ-TC-866
pub fn build_for(asm: &str, func: &str, cpu: sharc_isa::target::Cpu) -> Result<Linked, String> {
    let stub = STUB.replace("__t_fn", func);
    let mut inputs = Vec::new();
    let opts = sharc_as::Options {
        cpu,
        ..Default::default()
    };
    for (name, text) in [("prog.s", asm), ("stub.s", stub.as_str())] {
        let (obj, d) = sharc_as::assemble_str(name, text, &opts);
        match obj {
            Some(o) => inputs.push(sharc_ld::Input {
                name: name.into(),
                obj: o,
            }),
            None => return Err(format!("{}: {}", name, d.errors.join("\n"))),
        }
    }
    let map = match cpu.has_dp() {
        true => "adsp21569.mem",
        false => "adsp21469.mem",
    };
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../sharc-ld/mem/");
    let memtext = std::fs::read_to_string(format!("{dir}{map}")).map_err(|e| e.to_string())?;
    let mem = sharc_ld::memory::MemoryMap::parse(&memtext).map_err(|e| format!("{:?}", e))?;
    let out =
        sharc_ld::link(&inputs, &mem, &sharc_ld::Options::default()).map_err(|e| e.to_string())?;
    Ok(Linked { exe: out.exe })
}

// TRLC-LINKS: REQ-TC-070
/// Arranges argument values per the ABI (docs/abi.md) into the stub's layout:
/// (R4, R8, R12, stack words...) and the number of stack words.
pub fn layout(args: &[sir::interp::Val], tys: &[sir::Type], fixed: usize) -> (Vec<u32>, usize) {
    use sharc_cc::isel::{arg_locs, reg_words};
    let words: Vec<u32> = tys.iter().map(|t| reg_words(*t)).collect();
    let locs = arg_locs(&words, fixed);
    let mut a = ArgWords::default();
    for (v, ls) in args.iter().zip(&locs) {
        let ws: Vec<u32> = match v {
            sir::interp::Val::W(x) => vec![*x],
            sir::interp::Val::D(d) => vec![*d as u32, (*d >> 32) as u32],
            _ => panic!("unsupported argument"),
        };
        for (w, l) in ws.iter().zip(ls) {
            a.place(l, *w);
        }
    }
    let n = a.stack.len();
    let mut out = a.regs.to_vec();
    out.extend(a.stack);
    (out, n)
}

/// Argument words of a call: R4, R8 and R12, then the stack words.
#[derive(Default)]
struct ArgWords {
    regs: [u32; 3],
    stack: Vec<u32>,
}

impl ArgWords {
    // TRLC-LINKS: REQ-TC-070
    /// Puts one argument word at its ABI location: R4, R8 or R12, or stack word `k`.
    fn place(&mut self, l: &sharc_cc::isel::ArgLoc, w: u32) {
        use sharc_cc::isel::ArgLoc;
        match l {
            ArgLoc::Reg(n) => self.regs[[4u8, 8, 12].iter().position(|r| r == n).unwrap()] = w,
            ArgLoc::Stack(k) => {
                if self.stack.len() <= *k as usize {
                    self.stack.resize(*k as usize + 1, 0);
                }
                self.stack[*k as usize] = w;
            }
        }
    }
}

/// Runs `func(args)` in the simulator. Returns (R0, R1, cycles).
// TRLC-LINKS: REQ-TC-070
pub fn run(l: &Linked, args: &[u32], nstack: usize) -> Result<(u32, u32, u64, Sharc), String> {
    let mut s = load(&l.exe)?;
    let a = l.sym("__t_args");
    s.write_dm32(a, args).map_err(|e| format!("{:?}", e))?;
    s.write_dm32(l.sym("__t_nstack"), &[nstack as u32])
        .map_err(|e| format!("{:?}", e))?;
    s.core.pc = l.sym("_start");
    let steps = step_until_idle(&mut s)?;
    let r = l.sym("__t_ret");
    let r0 = s.read_dm32(r).unwrap();
    let r1 = s.read_dm32(r + 1).unwrap();
    Ok((r0, r1, steps, s))
}

// TRLC-LINKS: REQ-TC-070
/// Steps the core until it idles (at most 20 million instructions); returns the steps.
fn step_until_idle(s: &mut Sharc) -> Result<u64, String> {
    let mut bus = NullBus;
    let mut steps = 0u64;
    while !s.core.idle {
        steps += 1;
        if steps > 20_000_000 {
            return Err(format!("timeout at pc {:#x}", s.core.pc));
        }
        if let Err(e) = s.step(&mut bus) {
            return Err(format!("stopped: {:?} at {:#x}", e, s.core.pc));
        }
    }
    Ok(steps)
}

// TRLC-LINKS: REQ-TC-560
/// Initialises DMC0 for the default 4 Gbit x16 DDR3-1066 device (HWR ch. 9, matching
/// `MemTiming::default().ddr_default`), as a board's boot init block would before loading
/// DDR3 sections into `EXTCODE` / `EXT2`.
fn init_dmc0(dmc: &mut sharc::plus::dmc::Dmc) {
    // Byte offsets from DMC0_REGS (HWR table A-56): CFG, TR0, TR1, MR, CTL.
    dmc.write(0x40, 0x0622, 0);
    dmc.write(0x44, 0x0707, 0);
    dmc.write(0x48, (130 << 16) | 3900, 0);
    dmc.write(0x60, 0x0030, 0);
    dmc.write(0x04, 0x0005, 0);
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-092, REQ-TC-560
/// A fresh simulator for `exe`: an executable for SHARC+ (ELF e_flags) runs on the
/// simulator's SHARC+ core, with its ADSP-2156x memory layout, L2 RAM and initialised DMC0
/// DDR3 (`Sharc::set_cpu`).
fn new_core(exe: &Object) -> Sharc {
    let mut s = Sharc::new(450_000_000);
    let cpu = sharc_isa::target::Cpu::from_elf_flags(exe.flags).unwrap_or_default();
    if cpu.has_dp() {
        s.set_cpu(cpu);
        if let Some(ps) = s.plus_state_mut() {
            init_dmc0(&mut ps.dmc);
        }
    } else {
        // External DDR2 (bank 0 of the 21469 map), for data placed there (`section(".ext")`):
        // storage only, the external port's wait states come from a board, which is not here.
        s.side.ext = Some(Box::new(sharc::ddr2::Ddr2X16::default()));
    }
    s
}

/// The first external memory address (ADSP-21469 data sheet, Table 3 / external memory table).
const EXTERNAL: u32 = 0x20_0000;

// TRLC-LINKS: REQ-TC-070
/// Writes 48-bit instructions to external (DDR2) memory from ISA address `addr` on.
fn load_ext48(s: &mut Sharc, addr: u32, code: &[u64]) -> Result<(), String> {
    for (k, w) in (addr..).zip(code) {
        if !s.side.dma_write(k, sharc::Width::W48, *w) {
            return Err(format!("cannot write the instruction at {:#x}", k));
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-070
/// Writes 32-bit data words from `addr` on, internal or external (DDR2) memory.
fn load_dm32(s: &mut Sharc, addr: u32, data: &[u64]) -> Result<(), String> {
    for (k, w) in (addr..).zip(data) {
        if !s.side.dma_write(k, sharc::Width::W32, *w & 0xFFFF_FFFF) {
            return Err(format!("cannot write the data word at {:#x}", k));
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-070
/// A 32-bit data word of internal or external (DDR2) memory, as the core reads it.
pub fn read_dm32(s: &mut Sharc, addr: u32) -> Option<u32> {
    s.side.dma_read(addr, sharc::Width::W32).map(|v| v as u32)
}

// TRLC-LINKS: REQ-TC-1529
/// A 40-bit data word of a native 40-bit object (`__dm40`, `__pm40`): `addr` is its address
/// in the 48-bit view, the value is bits 47-8 of the memory word (PGR 7-20).
pub fn read_dm40(s: &mut Sharc, addr: u32) -> Option<u64> {
    s.side.dma_read(addr, sharc::Width::W48).map(|v| v >> 8)
}

/// Loads an executable into a fresh simulator.
// TRLC-LINKS: REQ-TC-070
pub fn load(exe: &Object) -> Result<Sharc, String> {
    let mut s = new_core(exe);
    for sec in &exe.sections {
        if !(sec.flags.nobits || sec.data.is_empty() || !sec.flags.alloc) {
            load_section(&mut s, sec)?;
        }
    }
    Ok(s)
}

// TRLC-LINKS: REQ-TC-070
/// Writes the contents of one section: code or data, internal or external memory.
fn load_section(s: &mut Sharc, sec: &sharc_obj::Section) -> Result<(), String> {
    match sec.width {
        Width::W48 if sec.addr >= EXTERNAL => load_ext48(s, sec.addr, &sec.data),
        // (40-bit data: 48-bit words too, the value in bits 47-8)
        Width::W48 | Width::W40 => s
            .load_pm48(sec.addr, &sec.data)
            .map_err(|e| format!("{:?}", e)),
        Width::W32 => load_dm32(s, sec.addr, &sec.data),
        w => Err(format!("section {} width {:?}", sec.name, w)),
    }
}

/// Compiles C sources, links them with crt0 and libsharc-rt, runs from `_start` until the
/// core idles; returns main's result, the simulated core cycles, the simulator and the
/// executable.
// TRLC-LINKS: REQ-TC-070
pub fn run_c_program(sources: &[(&str, &str)]) -> Result<(u32, u64, Sharc, Object), String> {
    run_c_program_opts(sources, &sharc_cc::driver::Opts::default())
}

/// [`run_c_program`] with compiler options.
// TRLC-LINKS: REQ-TC-070
pub fn run_c_program_opts(
    sources: &[(&str, &str)],
    o: &sharc_cc::driver::Opts,
) -> Result<(u32, u64, Sharc, Object), String> {
    let o = o.clone();
    let mut objs = Vec::new();
    for (name, src) in sources {
        let asm = sharc_cc::driver::to_asm(src, name, &o)?;
        objs.push((
            name.to_string(),
            sharc_cc::driver::assemble(&asm, name, &o)?,
        ));
    }
    let out = sharc_cc::driver::link(objs, &o)?;
    let exe = out.exe;
    let mut s = load(&exe)?;
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).map(|x| x.value);
    s.core.pc = sym("_start").ok_or("no _start")?;
    let mut bus = NullBus;
    let mut steps = 0u64;
    let mut cycles = 0u64;
    while !s.core.idle {
        steps += 1;
        if steps > 50_000_000 {
            return Err(format!("timeout at pc {:#x}", s.core.pc));
        }
        cycles += s
            .step(&mut bus)
            .map_err(|e| format!("stopped: {:?} at {:#x}", e, s.core.pc))? as u64;
    }
    let code = s
        .read_dm32(sym("__sharc_exit_code").ok_or("no exit code symbol")?)
        .unwrap();
    // Simulated core cycles (stalls included).
    Ok((code, cycles, s, exe))
}
