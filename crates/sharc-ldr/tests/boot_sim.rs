// ENGMODEL-OWNER-UNIT: FU-TC-LDR
//! End to end: assemble -> link -> build an SPI-slave boot stream with the open kernel ->
//! boot it in the simulator (crate `sharc` core + crate `adsp2146x` peripherals, SPI slave
//! boot) by clocking the stream in as an SPI host would, then check memory and execution.

use adsp2146x::{Adsp2146x, Config, CoreLink, DmaWidth};
use sharc::mem::{CoreSide, SharcBus, Width as MemWidth};
use sharc::{ResetKind, Sharc};
use sharc_isa::target::Cpu;
use sharc_obj::{Object, Width};
use sim_core::Ps;

struct Link<'a>(&'a mut CoreSide);

fn mw(w: DmaWidth) -> MemWidth {
    match w {
        DmaWidth::W16 => MemWidth::W16,
        DmaWidth::W32 => MemWidth::W32,
        DmaWidth::W48 => MemWidth::W48,
        DmaWidth::W64 => MemWidth::W64,
    }
}

impl CoreLink for Link<'_> {
    fn now(&self) -> Ps {
        self.0.now()
    }
    fn dma_read(&mut self, addr: u32, w: DmaWidth) -> Option<u64> {
        self.0.dma_read(addr, mw(w))
    }
    fn dma_write(&mut self, addr: u32, w: DmaWidth, v: u64) -> bool {
        self.0.dma_write(addr, mw(w), v)
    }
    fn irq_line(&mut self, p: u8, level: bool) {
        self.0.irq_line(p, level)
    }
    fn irq_latch(&mut self, p: u8) {
        self.0.irq_latch(p)
    }
    fn irq_pin(&mut self, irq: u8, level: bool) {
        self.0.irq_pin(irq, level)
    }
    fn sysctl(&self) -> u32 {
        self.0.sysctl
    }
    fn clock_changed(&mut self, hz: u64) {
        self.0.clock_changed(hz)
    }
    fn boot_idle(&mut self) {
        self.0.boot_idle()
    }
}

/// Peripherals plus bank 0 storage checked against the selected controller model.
struct Bus(
    Adsp2146x,
    std::collections::HashMap<u32, u64>,
    Vec<u32>,
    Vec<(u32, Option<u64>)>, // external port trace: None for a dummy read
);

impl SharcBus for Bus {
    fn iop_read(&mut self, addr: u32, side: &mut CoreSide) -> u32 {
        let status = self.0.iop_read(addr, &mut Link(side));
        if addr == 0x1803 {
            let event = (addr, Some(u64::from(status & 4)));
            if self.3.last() != Some(&event) {
                self.3.push(event);
            }
        }
        status
    }
    fn iop_write(&mut self, addr: u32, v: u32, side: &mut CoreSide) {
        if (0x1800..=0x1802).contains(&addr) {
            self.3.push((addr, Some(u64::from(v))));
        }
        self.0.iop_write(addr, v, &mut Link(side))
    }
    fn next_event(&mut self) -> Option<Ps> {
        self.0.next_event()
    }
    fn run_until(&mut self, t: Ps, side: &mut CoreSide) {
        self.0.run_until(t, &mut Link(side))
    }
    fn ext_read(&mut self, addr: u32, _w: MemWidth, side: &mut CoreSide) -> Option<u64> {
        self.3.push((addr, None));
        if !self.0.ext_access(addr, false, &mut Link(side)) {
            self.2.push(addr);
        }
        Some(self.1.get(&addr).copied().unwrap_or(0))
    }
    /// Fetch from external memory. ISA instruction L is the 16-bit locations 3L..3L+2, low
    /// half first (HWR table 4-9); VISA short word S is location S, the most significant parcel
    /// first (HWR 4-47); a 32-bit word D is locations 2D (low) and 2D+1.
    fn ext_fetch(&mut self, addr: u32, visa: bool, side: &mut CoreSide) -> Option<u64> {
        if !self.0.ext_access(addr, false, &mut Link(side)) {
            self.2.push(addr);
        }
        let loc = |u: u64| {
            (self.1.get(&((u / 2) as u32)).copied().unwrap_or(0) >> (16 * (u % 2))) & 0xFFFF
        };
        if visa {
            let u = addr as u64;
            return Some(loc(u) << 32 | loc(u + 1) << 16 | loc(u + 2));
        }
        let u = addr as u64 * 3;
        Some(loc(u) | loc(u + 1) << 16 | loc(u + 2) << 32)
    }
    fn ext_write(&mut self, wr: sharc::MemWrite, side: &mut CoreSide) -> bool {
        let sharc::MemWrite { addr, v, .. } = wr;
        self.3.push((addr, Some(v)));
        if !self.0.ext_access(addr, true, &mut Link(side)) {
            self.2.push(addr); // access before the DDR2 power-up sequence completed
        }
        self.1.insert(addr, v & 0xFFFF_FFFF);
        true
    }
}

/// DDR2 set-up for the test: values of the simulator's known-good sequence (HWR 4-83 example
/// refresh: 200 MHz, tREFI 7.8 us, tRAS 9, tRP 3).
const DDR2: &str = "ddr2_banks 0\nddr2rrc 0x60C\nddr2ctl0 0x00018018\ndelay_words 32\n";

const APP: &str = r#"
.global _start
.section .ivt
            nop; nop; nop; nop;
            nop;                        // reset vector: overwritten by the FINAL_INIT patch
            jump _start;
            .space 0x30 - 6
            r15 = r15 + 1;              // P1I vector: saved in the FINAL_INIT header
            .space 0x100 - 0x31

.section .text
_start:     r0 = dm(val);
            r1 = r0 + r0;
            dm(out) = r1;
            r2 = dm(zbuf + 99);
            dm(out + 1) = r2;
            i0 = shorts;
            m0 = 1;
            r3 = dm(i0, m0);
            dm(out + 2) = r3;
            call vfun;                  // VISA code (short-word addresses)
            dm(out + 3) = r7;
            r9 = dm(table + 2);         // loaded into DDR2 by the boot kernel
            dm(out + 4) = r9;
            call xfun;                  // code in DDR2
            dm(out + 5) = r11;
            r0 = __load_start_ovl_a;    // overlays: copy the load image to the run area
            r1 = __run_nw_start_ovl_a;
            r2 = __load_stop_ovl_a;
            r2 = r2 - r0;
            call copy;
            call ova;
            dm(out + 6) = r12;
            r0 = __load_start_ovl_b;
            r1 = __run_nw_start_ovl_b;
            r2 = __load_stop_ovl_b;
            r2 = r2 - r0;
            call copy;
            call ovb;                   // same address as ova
            dm(out + 7) = r12;
done:       jump done;
            .space 40                   // a zero run inside code: ZERO_L48
odd:        r4 = r4 + 1;                // more code after it
            r5 = r5 + 1;
            r6 = r6 + 1;

.section .vtext, "ax", visa
vfun:       r7 = 5;                     // 32-bit form
            r8 = 9;
            r7 = r7 + r8;               // 16-bit short compute
            if eq jump (pc, vend);
            r7 = r7 + r7;
vend:       rts;                        // 16-bit

copy:       i0 = r0;
            i1 = r1;
            m0 = 1;
cloop:      r3 = dm(i0, m0);
            r2 = r2 - 1, dm(i1, m0) = r3;
            if ne jump cloop;
            flush cache;
            rts;

.section .ovl_a, "ax", pm48
ova:        r12 = 111;
            r12 = r12 + r12;
            rts;
.section .ovl_b, "ax", pm48
ovb:        r12 = 333;
            rts;

.section .exttext
xfun:       r11 = 0x7777;
            r11 = r11 + r9;
            rts;
.section .ext
table:      .word 100, 200, 300, 400
            .space 20
            .word 0xABCD
.section .data
val:        .word 21
out:        .space 8
words:      .word 0x11111111, 0x22222222, 0x33333333
            .space 30
            .word 0x44444444
.section .bss
zbuf:       .space 100
.section .data.sw, "aw", sw16
shorts:     .short 0x1234, 0x5678, 0x9ABC
.section .data.lw, "aw", lw64
longs:      .dword 0x1122334455667788, 0x99AABBCCDDEEFF00
.section .pmdata
pmw:        .word 0xCAFEF00D
"#;

/// An application with native 40-bit data (docs/abi.md, "Native 40-bit objects"): 40-bit
/// sections for data and program memory with and without contents, the start-up write of
/// the linker's IMDW bits to SYSCTL, and 40-bit moves of data registers between them.
const APP40: &str = r#"
.global _start
.global __sharc_imdw_init
.section .ivt
            nop; nop; nop; nop;
            nop;                        // reset vector: overwritten by the FINAL_INIT patch
            jump _start;
            .space 0x30 - 6
            nop;                        // P1I vector: saved in the FINAL_INIT header
            .space 0x100 - 0x31

.section .text
__sharc_imdw_init:
_start:     r0 = dm(0x30024);           // SYSCTL: read, set the bits, write
            r1 = __sharc_imdw;
            r0 = r0 or r1;
            dm(0x30024) = r0;
            nop;
            nop;
            r4 = dm(x40 + 1);           // 40 bits a move
            dm(z40 + 2) = r4;
            r5 = pm(h40);
            dm(z40) = r5;
            pm(k40 + 1) = r4;
            r2 = dm(val);               // 32-bit data in another block
            r2 = r2 + r2;
            dm(out) = r2;
done:       jump done;

.section .data40, "aw", ep40
x40:        .word 0x3FC000001200, 0x40200000AB00
.section .bss40, "awb", ep40
z40:        .space 4
.section .pmdata40, "aw", pm40
h40:        .word 0x40400000CD00
.section .pmbss40, "awb", pm40
k40:        .space 2
.section .data
val:        .word 21
out:        .space 1
pad:        .word 1, 2, 3
            .space 40                   // room for the DDR2 power-up padding of the stream
            .word 4
"#;

fn build_app() -> (Object, Vec<u32>) {
    // default map with an overlay run area in block 3 and load images in DDR2
    let text = sharc_ld::memory::ADSP21469.replace(
        "region DATA3    BLOCK3 nw32 0xE0000 .. 0xE3FFF",
        "region DATA3    BLOCK3 nw32 0xE0000 .. 0xE1FFF\nregion OVL    BLOCK3 nw32 0xE2000 .. 0xE3FFF",
    ) + "overlay OVL EXT2 .ovl_a .ovl_b\n";
    build(APP, &text, DDR2)
}

/// `app` assembled, linked with the memory file `map` and made a boot stream.
fn build(app: &str, map: &str, init: &str) -> (Object, Vec<u32>) {
    let ext = sharc_ldr::ext::ExtInit::parse(init).unwrap();
    let opts = sharc_as::Options {
        cpu: if ext.sdram {
            Cpu::Adsp21489
        } else {
            Cpu::Adsp2146x
        },
        ..Default::default()
    };
    let (obj, d) = sharc_as::assemble_str("app.s", app, &opts);
    let obj = obj.unwrap_or_else(|| panic!("{:?}", d.errors));
    let mem = sharc_ld::memory::MemoryMap::parse(map).unwrap();
    let out = sharc_ld::link(
        &[sharc_ld::Input {
            name: "app.o".into(),
            obj,
        }],
        &mem,
        &Default::default(),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let kernel = sharc_ldr::kernel::kernel_words_for(out.exe.flags, Some(&ext)).unwrap();
    let b = sharc_ldr::build::build(
        &out.exe,
        &kernel,
        &sharc_ldr::build::Options {
            min_zero_run: 8,
            ext_init: Some(ext),
        },
    )
    .unwrap();
    assert!(b.warnings.is_empty(), "{:?}", b.warnings);
    (out.exe, b.words)
}

fn view(w: Width) -> MemWidth {
    match w {
        Width::W16 => MemWidth::W16,
        Width::W32 => MemWidth::W32,
        Width::W40 | Width::W48 => MemWidth::W48,
        Width::W64 => MemWidth::W64,
        Width::W8 => unreachable!("byte sections are not loaded"),
    }
}

/// Boot the application stream: returns the core and bus after the last stream word.
fn boot() -> (Object, Sharc, Bus) {
    let (exe, words) = build_app();
    let (core, bus) = boot_stream(&words, &[]);
    (exe, core, bus)
}

/// Boots the stream `words`, with 48-bit garbage at the addresses `dirty` before it.
fn boot_stream(words: &[u32], dirty: &[u32]) -> (Sharc, Bus) {
    boot_stream_on(Cpu::Adsp2146x, words, dirty)
}

/// [`boot_stream`] on the processor `cpu`.
fn boot_stream_on(cpu: Cpu, words: &[u32], dirty: &[u32]) -> (Sharc, Bus) {
    let s = sharc_ldr::stream::walk(words, sharc_ldr::stream::KERNEL_WORDS).unwrap();
    assert!(s.problems.is_empty(), "{:?}", s.problems);

    let mut core = Sharc::new(150_000_000);
    core.strict = true;
    let chip = adsp2146x::Chip::from_elf_flags(cpu.elf_family()).unwrap();
    let mut bus = Bus(
        Adsp2146x::for_chip(chip, Config::default()),
        Default::default(),
        Vec::new(),
        Vec::new(),
    ); // BOOT_CFG = 000: SPI slave
    core.set_cpu(cpu);
    core.reset(ResetKind::Hard);
    // garbage where .bss goes, to see the ZERO block work
    let data = if cpu == Cpu::Adsp2137x {
        0xB8000
    } else {
        0xB2000
    };
    core.write_dm32(data, &vec![0xDEAD_BEEF; 0x200]).unwrap();
    for &a in dirty {
        core.side
            .mem
            .write(a, MemWidth::W48, 0xDEAD_BEEF_F00D)
            .unwrap();
    }
    bus.0
        .reset(adsp2146x::ResetKind::PowerOn, &mut Link(&mut core.side));
    bus.0.spi_set_ds(0, true, &mut Link(&mut core.side));
    bus.0.spi_set_ds(0, false, &mut Link(&mut core.side));

    // SPI host: one 32-bit word every 1.6 us (20 MHz SPICLK), LSB first on the wire.
    let word_ps: Ps = 1_600_000;
    let mut t = core.side.now();
    for (k, &w) in words.iter().enumerate() {
        t += word_ps;
        let e = core.run(&mut bus, 1 << 40, Some(t));
        assert!(
            matches!(e.reason, sharc::Stop::Budget | sharc::Stop::Idle),
            "word {k}: {:?} pc {:#x}",
            e.reason,
            core.core.pc
        );
        bus.0
            .spi_slave_xfer(0, (w.reverse_bits(), 32), &mut Link(&mut core.side));
    }
    (core, bus)
}

/// The word the boot leaves at word `k` of a section (`ivt_patched`: after FINAL_INIT ran).
fn expected(sec: &sharc_obj::Section, k: u32, ivt_patched: bool) -> u64 {
    let want = if sec.flags.nobits {
        0
    } else {
        sec.data[k as usize]
    };
    match (sec.name.as_str(), k, ivt_patched) {
        // FINAL_INIT conventions (manual 5-29): stream patch and RTI, then the
        // patch replaces itself by PM(0, I8) = PX and restores the P1I vector
        (".ivt", 4, false) => sharc_ldr::stream::OPC_FINAL_PATCH,
        (".ivt", 0x30, false) => sharc_ldr::stream::OPC_RTI,
        (".ivt", 4, true) => 0xB16B_0000_0000,
        _ => want,
    }
}

/// The word at `a` of a section of `width`: internal memory, or DDR2 through the core stores.
fn loaded((core, bus): (&Sharc, &Bus), width: Width, a: u32) -> u64 {
    let loc =
        |u: u64| (bus.1.get(&((u / 2) as u32)).copied().unwrap_or(0) >> (16 * (u % 2))) & 0xFFFF;
    if a < 0x20_0000 {
        return core.side.mem.read(a, view(width)).unwrap();
    }
    match width {
        Width::W32 => bus.1.get(&a).copied().unwrap_or(0),
        Width::W48 => {
            let u = a as u64 * 3;
            loc(u) | loc(u + 1) << 16 | loc(u + 2) << 32
        }
        Width::W16 => loc(a as u64),
        _ => core.side.mem.read(a, view(width)).unwrap(),
    }
}

/// The sections the boot loads (after the application has run, `.data` holds its results,
/// checked separately).
fn checked(s: &sharc_obj::Section, ivt_patched: bool) -> bool {
    let results = ivt_patched && s.name == ".data";
    s.flags.alloc && s.lma.is_none() && !results
}

fn check_sections(exe: &Object, sim: (&Sharc, &Bus), ivt_patched: bool) {
    // after the application has run, `.data` holds its results (checked separately)
    let secs = exe.sections.iter().filter(|s| checked(s, ivt_patched));
    for sec in secs {
        for k in 0..sec.size {
            let a = sec.addr + k;
            let want = expected(sec, k, ivt_patched);
            let got = loaded(sim, sec.width, a);
            assert_eq!(got & sec.width.mask(), want, "{} + {k} ({a:#x})", sec.name);
        }
    }
}

/// The application's results: out = 2 * val, zbuf[99] = 0, shorts[0], a VISA function, DDR2
/// data and code, and the two overlays at the same run address.
fn check_outputs(exe: &Object, core: &Sharc) {
    let out = exe.symbols.iter().find(|s| s.name == "out").unwrap().value;
    let want = [
        (42, "out = 2 * val"),
        (0, "zbuf[99]"),
        (0x1234, "shorts[0]"),
        (28, "VISA function result"),
        (300, "DDR2 data"),
        (0x7777 + 300, "function in DDR2"),
        (222, "overlay a"),
        (333, "overlay b at the same run address"),
    ];
    for (k, (v, what)) in want.into_iter().enumerate() {
        assert_eq!(core.read_dm32(out + k as u32), Some(v), "{what}");
    }
}

/// An application of the ADSP-2137x: its own vector table, code, data and program memory data
/// in the four blocks.
const APP_2137X: &str = r#"
.global _start
.section .ivt
            nop; nop; nop; nop;
            nop;                        // reset vector: overwritten by the FINAL_INIT patch
            jump _start;
            .space 0x30 - 6
            r15 = r15 + 1;              // P1I vector: saved in the FINAL_INIT header
            .space 0x100 - 0x31

.section .text
_start:     r0 = dm(val);
            r1 = pm(pmw);
            r2 = dm(zbuf + 99);
            r0 = r0 + r1;
            r0 = r0 + r2;
            dm(out) = r0;
done:       jump done;
.section .pmdata
pmw:        .word 1000
.section .data
val:        .word 21
out:        .space 1
.section .bss
zbuf:       .space 5000                 // the host sends on while the kernel stores this
"#;

// TRLC-LINKS: REQ-TC-070, REQ-TC-031, REQ-TC-091
/// The kernel of the ADSP-2137x at its own vector table loads and starts a program.
#[test]
fn boot_stream_boots_the_2137x() {
    let cpu = Cpu::Adsp2137x;
    let opts = sharc_as::Options {
        cpu,
        ..Default::default()
    };
    let (obj, d) = sharc_as::assemble_str("app.s", APP_2137X, &opts);
    let obj = obj.unwrap_or_else(|| panic!("{:?}", d.errors));
    let mem = sharc_ld::memory::MemoryMap::parse(sharc_ld::memory::ADSP21371).unwrap();
    let name = "app.o".into();
    let exe = sharc_ld::link(&[sharc_ld::Input { name, obj }], &mem, &Default::default())
        .unwrap_or_else(|e| panic!("{e}"))
        .exe;
    let kernel = sharc_ldr::kernel::kernel_words_for(exe.flags, None).unwrap();
    let stream = |ext_init| {
        let o = sharc_ldr::build::Options {
            min_zero_run: 8,
            ext_init,
        };
        sharc_ldr::build::build(&exe, &kernel, &o)
    };
    let words = stream(None).unwrap().words;
    let (mut core, mut bus) = boot_stream_on(cpu, &words, &[]);
    core.run(&mut bus, 200_000, None);
    let sym = |n: &str| exe.symbols.iter().find(|s| s.name == n).unwrap().value;
    assert_eq!(core.core.pc, sym("done"));
    assert_eq!(core.read_dm32(sym("out")), Some(1021));
    let ivt = exe.sections.iter().find(|s| s.name == ".ivt").unwrap();
    assert_eq!(ivt.addr, 0x9_0000);
    check_sections(&exe, (&core, &bus), true);
    // It has no DDR2 controller.
    assert!(stream(Some(sharc_ldr::ext::ExtInit::parse(DDR2).unwrap())).is_err());
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-031
/// The FINAL_INIT loop starts with the NOP before the patch. The simulator fetches a rewritten
/// instruction at once, the five-stage pipeline does not: with a loop of the patch alone the
/// SPI vector keeps the loader's RTI.
#[test]
fn final_loop_has_two_instructions() {
    for (cpu, ivt) in [(Cpu::Adsp2146x, 0x8_C000u64), (Cpu::Adsp2137x, 0x9_0000)] {
        let k = sharc_ldr::kernel::kernel_words_for(cpu.elf_family(), None).unwrap();
        let ins = sharc_ldr::stream::unpack48(&k);
        // PCSTK = <top of loop>
        assert!(ins.contains(&(0x0F64_0000_0000 | (ivt + 3))), "{ivt:#x}");
        assert_eq!(ins[3], 0);
    }
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-031
/// Kernel load, every block type and the final IVT DMA, in the simulator.
#[test]
fn boot_stream_loads_every_section_in_the_simulator() {
    let (exe, mut core, mut bus) = boot();
    // the final DMA has completed: run up to the reset vector (the self-modifying patch)
    core.breakpoints.insert(0x8C004);
    let e = core.run(&mut bus, 100_000, None);
    if e.reason != sharc::Stop::Breakpoint(0x8C004) {
        use sharc::Ureg;
        eprintln!(
            "r0 {:#x} r1 {:#x} r2 {:#x}",
            core.reg(Ureg(0)),
            core.reg(Ureg(1)),
            core.reg(Ureg(2))
        );
        for l in bus.0.take_log() {
            eprintln!("{l:?}");
        }
    }
    assert_eq!(
        e.reason,
        sharc::Stop::Breakpoint(0x8C004),
        "pc {:#x}",
        core.core.pc
    );
    check_sections(&exe, (&core, &bus), false);
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-031
/// Through the FINAL_INIT self-modifying sequence (the patch instruction's DM move must see
/// the IMDW0 of before the instruction, PGR A-45) into the application.
#[test]
fn boot_stream_boots_and_runs_in_the_simulator() {
    let (exe, mut core, mut bus) = boot();
    let e = core.run(&mut bus, 200_000, None);
    assert!(
        matches!(e.reason, sharc::Stop::Budget),
        "{:?} pc {:#x}",
        e.reason,
        core.core.pc
    );
    let done = exe.symbols.iter().find(|s| s.name == "done").unwrap().value;
    assert_eq!(
        core.core.pc, done,
        "application did not reach its idle loop"
    );
    check_sections(&exe, (&core, &bus), true);
    // and the program ran
    check_outputs(&exe, &core);
    let ova = exe.symbols.iter().find(|s| s.name == "ova").unwrap().value;
    let ovb = exe.symbols.iter().find(|s| s.name == "ovb").unwrap().value;
    assert_eq!(ova, ovb);
    assert_eq!(bus.1.get(&(0x20_0000 + 24)).copied(), Some(0xABCD));
    assert!(
        bus.2.is_empty(),
        "DDR2 accessed before its power-up completed: {:x?}",
        bus.2
    );
}

// TRLC-LINKS: REQ-TC-1529, REQ-TC-031
/// A program with native 40-bit data boots: the stream loads the 40-bit sections as 48-bit
/// words and clears the ones without contents, and the program's own start-up write to SYSCTL
/// makes its data-register moves to them 40 bits wide.
#[test]
fn boot_stream_loads_and_runs_a_program_with_40_bit_data() {
    let (exe, words) = build(APP40, sharc_ld::memory::ADSP21469, DDR2);
    let sym = |n: &str| exe.symbols.iter().find(|s| s.name == n).unwrap().value;
    let (z, k) = (sym("z40"), sym("k40"));
    assert_eq!(sym("__sharc_imdw"), 0x1800);
    assert_eq!((z >> 17, k >> 17), (0xE_0000 >> 17, 0xC_0000 >> 17));
    let dirty: Vec<u32> = (0..4).map(|i| z + i).chain([k, k + 1]).collect();
    let (mut core, mut bus) = boot_stream(&words, &dirty);
    core.breakpoints.insert(0x8C004);
    let e = core.run(&mut bus, 100_000, None);
    assert_eq!(e.reason, sharc::Stop::Breakpoint(0x8C004));
    check_sections(&exe, (&core, &bus), false);
    core.breakpoints.clear();
    let e = core.run(&mut bus, 200_000, None);
    assert!(matches!(e.reason, sharc::Stop::Budget), "{:?}", e.reason);
    assert_eq!(core.core.pc, sym("done"));
    assert_eq!(core.core.sysctl & 0x1800, 0x1800, "{:#x}", core.core.sysctl);
    let word = |a: u32| core.side.mem.read(a, MemWidth::W48).unwrap();
    let want = [
        (z, 0x4040_0000_CD00),
        (z + 1, 0),
        (z + 2, 0x4020_0000_AB00),
        (z + 3, 0),
        (k, 0),
        (k + 1, 0x4020_0000_AB00),
    ];
    for (a, v) in want {
        assert_eq!(word(a), v, "{a:#x}");
    }
    assert_eq!(core.read_dm32(sym("out")), Some(42));
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-031
#[test]
fn adsp21489_starts_sdram_before_the_first_store() {
    let app = ".global _start\n.section .ivt\nnop; nop; nop; nop; nop; jump _start;\n\
               .section .text\n_start: r0 = dm(x); dm(out) = r0; idle;\n\
               .section .ext\nx: .word 0x12345678\n.section .data\nout: .word 0\n";
    // HWR 4-37..4-38 refresh example: 133 MHz, tRAS 6, tRP 3, RDIV 1030.
    let init = "sdctl 0x2a042362\nsdrrc 0x30406\nepctl 0xf1\n";
    let (_, words) = build(app, sharc_ld::memory::ADSP21489, init);
    let (mut core, mut bus) = boot_stream_on(Cpu::Adsp21489, &words, &[]);
    assert!(bus.0.sdram_ready());
    assert!(bus.2.is_empty(), "premature accesses: {:?}", bus.2);
    assert_eq!(
        bus.3,
        [
            (0x1801, Some(0xf1)),
            (0x1802, Some(0x30406)),
            (0x1800, Some(0x2a056362)),
            (0x200000, None),
            (0x1803, Some(4)),
            (0x1803, Some(0)),
            (0x200000, Some(0x12345678)),
        ]
    );
    let end = core.run(&mut bus, 100_000, None).reason;
    let out = core.read_dm32(0xb2000);
    assert_eq!((end, out), (sharc::Stop::Idle, Some(0x12345678)));
}

/// A program with more zeroed data than the SPI receive buffer bridges.
const APP_ZEROS: &str = r#"
.global _start
.section .ivt
            nop; nop; nop; nop; nop;
            jump _start;
            .space 0x100 - 6
.section .text
_start:     r0 = dm(val);
            dm(out) = r0;
done:       jump done;
.section .bss
zbuf:       .space 5000                 // the host sends on while the kernel stores this
.section .data
val:        .word 21
out:        .space 1
            .space 40                   // room for the DDR2 power-up padding of the stream
            .word 4
"#;

// TRLC-LINKS: REQ-TC-030, REQ-TC-031
/// The SPI host does not wait while the kernel stores zeros: no word of the next block is lost.
#[test]
fn boot_stream_with_many_zeros_loses_no_word() {
    let (exe, words) = build(APP_ZEROS, sharc_ld::memory::ADSP21469, DDR2);
    let (mut core, mut bus) = boot_stream(&words, &[]);
    core.run(&mut bus, 200_000, None);
    let sym = |n: &str| exe.symbols.iter().find(|s| s.name == n).unwrap().value;
    assert_eq!(core.core.pc, sym("done"));
    assert_eq!(core.read_dm32(sym("out")), Some(21));
    let zeros = (0..5000).map(|k| core.read_dm32(sym("zbuf") + k));
    assert!(zeros.into_iter().all(|v| v == Some(0)));
}

/// The last instructions and events of a core, kept by its trace hook.
type TraceLog = std::sync::Arc<std::sync::Mutex<std::collections::VecDeque<String>>>;

/// A program with 16-bit (VISA) code in DDR2: two sections with odd sizes, one with a run of
/// zeros that becomes a ZERO block.
const APP_EXT_VISA: &str = r#"
.global _start
.section .ivt
            nop; nop; nop; nop;
            nop;                        // reset vector: overwritten by the FINAL_INIT patch
            jump _start;
            .space 0x30 - 6
            nop;                        // P1I vector: saved in the FINAL_INIT header
            .space 0x100 - 0x31
.section .text
_start:     r7 = 1;
            call xv1;
            call xv2;
            dm(out) = r7;
done:       jump done;
.section .xvtext.a, "ax", visa
xv1:        r7 = 0x12345678;
            r8 = 9;
            r7 = r7 + r8;
            rts;
            nop;
.section .xvtext.b, "ax", visa
            .space 40
xv2:        r7 = r7 + r8;
            rts;
.section .data
val:        .word 21
out:        .space 1
            .space 40                   // room for the DDR2 power-up padding of the stream
            .word 4
"#;

// TRLC-LINKS: REQ-TC-030, REQ-TC-031
/// VISA code in external memory is stored by the kernel's core writes at its own place, and runs.
#[test]
fn boot_stream_loads_and_runs_visa_code_in_external_memory() {
    let map = sharc_ld::memory::ADSP21469
        .replace("pm48 0x200000 .. 0x2FFFFF", "pm48 0x200000 .. 0x27FFFF")
        + "region XVC DDR2 sw16 0x780000 .. 0x781FFF\nplace .xvtext.a .xvtext.b XVC\n";
    let (exe, words) = build(APP_EXT_VISA, &map, DDR2);
    let sym = |n: &str| exe.symbols.iter().find(|s| s.name == n).unwrap().value;
    assert!((0x78_0000..0x78_2000).contains(&sym("xv2")));
    let (mut core, mut bus) = boot_stream(&words, &[]);
    let e = core.run(&mut bus, 200_000, None);
    assert!(matches!(e.reason, sharc::Stop::Budget), "{:?}", e.reason);
    check_sections(&exe, (&core, &bus), true);
    assert_eq!(core.core.pc, sym("done"));
    assert_eq!(core.read_dm32(sym("out")), Some(0x1234_5678 + 18));
    assert!(bus.2.is_empty(), "{:x?}", bus.2);
}

fn traced(core: &mut Sharc) -> TraceLog {
    let log: TraceLog = Default::default();
    let l2 = log.clone();
    core.trace = Some(Box::new(move |ev| {
        let mut q = l2.lock().unwrap();
        let s = match ev {
            sharc::TraceEvent::Insn { pc, insn, .. } => format!("{pc:#x}: {insn}"),
            e => format!("{e:?}"),
        };
        q.push_back(s);
        if q.len() > 60 {
            q.pop_front();
        }
    }));
    log
}

/// Host pacing of the board (specs/03-dsp-subsystem.md 3.3): 10 ms after the kernel,
/// count/10 us after zero-fill headers; word index -> pause.
fn pauses(words: &[u32]) -> std::collections::HashMap<usize, Ps> {
    let s = sharc_ldr::stream::walk(words, sharc_ldr::stream::KERNEL_WORDS).unwrap();
    let mut pause_after: std::collections::HashMap<usize, Ps> = std::collections::HashMap::new();
    pause_after.insert(383, 10_000_000_000);
    for b in s.blocks.iter().filter(|b| b.tag.is_zero()) {
        pause_after.insert(b.offset / 4 + 2, b.count as Ps / 10 * 1_000_000);
    }
    pause_after
}

/// The stream shifted in word by word at the board's pace, until the core stops.
fn feed((core, bus): (&mut Sharc, &mut Bus), words: &[u32]) {
    let pause_after = pauses(words);
    let mut t = core.side.now();
    for (k, &w) in words.iter().enumerate() {
        t += 1_600_000;
        let e = core.run(bus, 1 << 40, Some(t));
        if !matches!(e.reason, sharc::Stop::Budget | sharc::Stop::Idle) {
            break;
        }
        bus.0
            .spi_slave_xfer(0, (w.reverse_bits(), 32), &mut Link(&mut core.side));
        t += pause_after.get(&k).copied().unwrap_or(0);
    }
}

/// Debug aid: boot any stream given in `SHARC_LDR` and print the last instructions before a
/// halt. `SHARC_LDR=x.ldr cargo test -p sharc-ldr --test boot_sim boot_file -- --ignored --nocapture`
#[test]
#[ignore = "debug aid, needs SHARC_LDR"]
fn boot_file() {
    let Ok(path) = std::env::var("SHARC_LDR") else {
        return;
    };
    let words = sharc_ldr::stream::words_from_bytes(&std::fs::read(&path).unwrap()).unwrap();
    let mut core = Sharc::new(150_000_000);
    let mut bus = Bus(
        Adsp2146x::new(Config::default()),
        Default::default(),
        Vec::new(),
        Vec::new(),
    );
    core.reset(ResetKind::Hard);
    bus.0
        .reset(adsp2146x::ResetKind::PowerOn, &mut Link(&mut core.side));
    bus.0.spi_set_ds(0, true, &mut Link(&mut core.side));
    bus.0.spi_set_ds(0, false, &mut Link(&mut core.side));
    let log = traced(&mut core);
    feed((&mut core, &mut bus), &words);
    let e = core.run(&mut bus, 5_000_000, None);
    eprintln!("stop: {:?} pc {:#x}", e.reason, core.core.pc);
    for l in log.lock().unwrap().iter() {
        eprintln!("{l}");
    }
}
