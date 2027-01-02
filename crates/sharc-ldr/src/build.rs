// ENGMODEL-OWNER-UNIT: FU-TC-LDR
//! Build an SPI-slave boot stream from a linked executable.
//!
//! Layout (manual 5-23..5-32, HWR 24-15..24-27): kernel (384 words), one block per run of
//! section words, FINAL_INIT with the interrupt vector table. Block choice per section width:
//! 48-bit (code or 40-bit data) -> INIT_L48 / ZERO_L48, 32-bit -> INIT_L32, 16-bit ->
//! INIT_L16, 64-bit -> INIT_L64, zeros (NOBITS or long zero runs) -> ZERO_LDATA / ZERO_L48.
//! Addresses and counts are logical (the section's own view), as the "L" tags require.

use crate::stream::*;
use sharc_isa::chip::{Boot, BootMemory};
use sharc_isa::target::Cpu;
use sharc_obj::{Object, Width};
use std::fmt;

/// First instruction address of the interrupt vector table on the ADSP-2146x
/// (HWR 24-27: IVT_Start_Addr = 0x8C000, IVT_End_Addr = 0x8C0FF).
pub const IVT_START: u32 = 0x8C000;

// TRLC-LINKS: REQ-TC-030
/// First instruction address of the interrupt vector table of the processor in the ELF
/// `e_flags` of an executable; the boot DMA loads the kernel there.
pub fn ivt_start(e_flags: u32) -> u32 {
    boot(e_flags).map_or(IVT_START, |b| b.ivt)
}

// TRLC-LINKS: REQ-TC-030
/// How the processor of an executable's `e_flags` boots.
fn boot(e_flags: u32) -> Option<Boot> {
    Cpu::from_elf_flags(e_flags).and_then(|c| c.chip().boot)
}

/// Largest payload (in 32-bit words) we put in one INIT block; keeps every DMA count of our
/// kernel within 15 bits. Our choice, not a format limit.
pub const MAX_PAYLOAD_WORDS: usize = 0x7FFE;
/// Largest count of one ZERO block (our choice; multiple of 4). The SPI host does not wait
/// while the kernel stores the zeros, so one block has to be done before the receive buffer
/// overruns: a few hundred core cycles.
pub const MAX_ZERO_COUNT: u32 = 0x80;

#[derive(Clone, Debug)]
pub struct Options {
    /// Zero runs of at least this many words inside initialised sections become ZERO
    /// blocks (0 = never split).
    pub min_zero_run: usize,
    /// External memory controller set-up, emitted as the first blocks ([`crate::ext`]).
    pub ext_init: Option<crate::ext::ExtInit>,
}

impl Default for Options {
    // TRLC-LINKS: REQ-TC-030
    fn default() -> Self {
        Options {
            min_zero_run: 16,
            ext_init: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildError(pub String);
impl fmt::Display for BuildError {
    // TRLC-LINKS: REQ-TC-030
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for BuildError {}

pub struct Built {
    pub words: Vec<u32>,
    pub warnings: Vec<String>,
}

/// Where a run of words goes: the section's width (view) and the address.
type At = (Width, u32);

// TRLC-LINKS: REQ-TC-030
/// The INIT tag of a width and the most words of one block.
fn init_tag(width: Width) -> (Tag, usize) {
    match width {
        Width::W48 | Width::W40 => (Tag::InitL48, MAX_PAYLOAD_WORDS / 3 * 2),
        Width::W32 => (Tag::InitL32, MAX_PAYLOAD_WORDS),
        Width::W16 => (Tag::InitL16, MAX_PAYLOAD_WORDS * 2),
        Width::W64 => (Tag::InitL64, MAX_PAYLOAD_WORDS / 2),
        Width::W8 => unreachable!("byte sections are never allocated"),
    }
}

// TRLC-LINKS: REQ-TC-030
/// The payload of an INIT block.
fn payload(tag: Tag, chunk: &[u64]) -> Vec<u32> {
    match tag {
        Tag::InitL48 => pack48(chunk),
        Tag::InitL16 => pack16(chunk),
        Tag::InitL64 => pack64(chunk),
        _ => chunk.iter().map(|&w| w as u32).collect(),
    }
}

// TRLC-LINKS: REQ-TC-030
/// The words of an overlay stored packed at its load address.
fn packed(s: &sharc_obj::Section) -> Vec<u64> {
    let payload = match s.width {
        Width::W48 | Width::W40 => pack48(&s.data),
        Width::W16 => pack16(&s.data),
        Width::W64 => pack64(&s.data),
        _ => s.data.iter().map(|&w| w as u32).collect(),
    };
    payload.into_iter().map(u64::from).collect()
}

// TRLC-LINKS: REQ-TC-030
/// The end of the run of zero words from `i`.
fn zero_run_end(data: &[u64], mut i: usize) -> usize {
    while i < data.len() && data[i] == 0 {
        i += 1;
    }
    i
}

// TRLC-LINKS: REQ-TC-030
/// The internal section (not in the IVT) whose memory receives the DDR2 power-up padding of
/// `n` normal words (a later block of the section overwrites it).
fn padding_target(exe: &Object, n: u32) -> Result<u32, BuildError> {
    exe.sections
        .iter()
        .filter(|s| s.flags.alloc && s.addr < 0x20_0000 && s.width != Width::W8)
        .filter(|s| !(s.width == Width::W48 && s.addr < ivt_start(exe.flags) + IVT_WORDS))
        .find_map(|s| {
            let (nw, words) = normal_view(s.width, s.addr, s.size)?;
            (words >= n).then_some(nw)
        })
        .ok_or_else(|| {
            BuildError(format!(
                "no internal section of at least {n} normal words to receive the DDR2 power-up padding"
            ))
        })
}

/// The stream being built.
struct Stream {
    out: Vec<u32>,
    warnings: Vec<String>,
    /// The IVT instructions, sent by FINAL_INIT.
    ivt: Vec<u64>,
    /// Their first address ([`ivt_start`]).
    ivt_start: u32,
    min_zero: usize,
    ext_ready: bool,
}

impl Stream {
    // TRLC-LINKS: REQ-TC-030
    fn header(&mut self, tag: Tag, count: u32, addr: u32) {
        self.out.extend([tag.code(), count, addr]);
    }

    // TRLC-LINKS: REQ-TC-030
    fn init(&mut self, (width, addr): At, words: &[u64]) {
        // 48-bit runs start at an even instruction offset so that each payload triple maps onto
        // three normal words of one instruction pair (HWR 24-27) and the kernel can receive it
        // by DMA in place; an odd first instruction gets a block of its own.
        if matches!(width, Width::W48 | Width::W40) && addr % 2 == 1 && words.len() > 1 {
            self.init_raw((width, addr), &words[..1]);
            self.init_raw((width, addr + 1), &words[1..]);
            return;
        }
        self.init_raw((width, addr), words);
    }

    // TRLC-LINKS: REQ-TC-030
    fn init_raw(&mut self, (width, addr): At, words: &[u64]) {
        let (tag, per) = init_tag(width);
        for (k, chunk) in words.chunks(per).enumerate() {
            self.header(tag, chunk.len() as u32, addr + (k * per) as u32);
            self.out.extend(payload(tag, chunk));
        }
    }

    // TRLC-LINKS: REQ-TC-030
    fn zero(&mut self, (width, addr): At, count: u32) {
        let tag = if matches!(width, Width::W48 | Width::W40) {
            Tag::ZeroL48
        } else {
            Tag::ZeroLdata
        };
        let mut done = 0;
        while done < count {
            let n = (count - done).min(MAX_ZERO_COUNT);
            self.header(tag, n, addr + done);
            done += n;
        }
    }

    // TRLC-LINKS: REQ-TC-030
    /// INIT blocks of the words `start..end` of a run at `addr`, if any.
    fn init_between(&mut self, (width, addr): At, data: &[u64], (start, end): (usize, usize)) {
        if end > start {
            self.init((width, addr + start as u32), &data[start..end]);
        }
    }

    // TRLC-LINKS: REQ-TC-030
    /// Emit the blocks of one section's words starting at `addr`.
    fn section_words(&mut self, (width, addr): At, data: &[u64]) {
        let mut i = 0;
        let mut start = 0;
        while i < data.len() {
            if self.min_zero == 0 || data[i] != 0 {
                i += 1;
                continue;
            }
            let z0 = i;
            i = zero_run_end(data, i);
            if i - z0 >= self.min_zero {
                self.init_between((width, addr), data, (start, z0));
                self.zero((width, addr + z0 as u32), (i - z0) as u32);
                start = i;
            }
        }
        self.init_between((width, addr), data, (start, data.len()));
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-031
    /// External memory controller first: one INIT_L32 block per register (IOP addresses are
    /// stored by the kernel's core-store path), then the power-up padding.
    fn ext_init(&mut self, exe: &Object, x: &crate::ext::ExtInit) -> Result<(), BuildError> {
        for &(a, v) in &x.writes {
            self.header(Tag::InitL32, 1, a);
            self.out.push(v);
        }
        if x.delay_words == 0 {
            return Ok(());
        }
        // padding received by DMA while the DDR2 controller powers up
        let n = x.delay_words;
        let target = padding_target(exe, n)?;
        self.header(Tag::InitL32, n, target);
        self.out.extend(std::iter::repeat_n(0, n as usize));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-030
    /// Words of a 48-bit section inside the IVT go to FINAL_INIT; the words before `lo` are
    /// there.
    fn ivt_part(&mut self, s: &sharc_obj::Section) -> Result<usize, BuildError> {
        let ivt_start = self.ivt_start;
        let ivt_end = ivt_start + IVT_WORDS;
        let w48 = matches!(s.width, Width::W48 | Width::W40);
        if !(w48 && s.addr < ivt_end && s.end() > ivt_start) {
            return Ok(0);
        }
        if s.addr < ivt_start {
            return Err(BuildError(format!(
                "section {} starts below the IVT",
                s.name
            )));
        }
        let n = ((ivt_end.min(s.end())) - s.addr) as usize;
        let base = (s.addr - ivt_start) as usize;
        for k in 0..n {
            self.ivt[base + k] = if s.flags.nobits { 0 } else { s.data[k] };
        }
        Ok(n)
    }

    // TRLC-LINKS: REQ-TC-030
    /// External memory without its controller set-up (warning) and data over the IVT/kernel
    /// (error); whether the section is in external memory.
    fn check_place(&mut self, s: &sharc_obj::Section) -> Result<bool, BuildError> {
        let ext_width = matches!(s.width, Width::W32 | Width::W48 | Width::W16);
        let external = s.addr >= 0x20_0000 && ext_width;
        if external && !self.ext_ready {
            self.warnings.push(format!(
                "section {} is in external memory but no external memory init is given (--ext-init)",
                s.name
            ));
        }
        let w48 = matches!(s.width, Width::W48 | Width::W40);
        if !w48 && overlaps_ivt_physically(self.ivt_start, (s.width, s.addr), s.size) {
            return Err(BuildError(format!(
                "section {} overlaps the IVT/kernel area",
                s.name
            )));
        }
        Ok(external)
    }

    // TRLC-LINKS: REQ-TC-030
    /// ISA code in external memory: instruction L occupies 16-bit locations 3L..3L+2, so a
    /// pair at even L is the data words 3L/2 .. 3L/2+2 packed like INIT_L48 payload (HWR
    /// table 4-9 / 4-44). The linker gives such sections even start and size.
    fn external_code(
        &mut self,
        s: &sharc_obj::Section,
        (addr, lo, hi): (u32, usize, usize),
    ) -> Result<(), BuildError> {
        if addr % 2 == 1 || (hi - lo) % 2 == 1 {
            return Err(BuildError(format!(
                "section {}: external code must be whole instruction pairs",
                s.name
            )));
        }
        let data = if s.flags.nobits {
            vec![0; hi - lo]
        } else {
            s.data[lo..hi].to_vec()
        };
        let words: Vec<u64> = pack48(&data).into_iter().map(u64::from).collect();
        self.section_words((Width::W32, addr / 2 * 3), &words);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-030
    /// VISA code in external memory: short word S is a half of the data word S/2, the lower
    /// half for an even S (HWR 4-46 to 4-47: the port passes these addresses as they are), so
    /// it goes out as data words. INIT_L16 has only the short-word views of internal memory.
    /// The linker gives such sections even start and size.
    fn external_visa(&mut self, s: &sharc_obj::Section) -> Result<(), BuildError> {
        if s.addr % 2 == 1 {
            return Err(BuildError(format!(
                "section {}: external 16-bit code must start at an even address",
                s.name
            )));
        }
        let at = (Width::W32, s.addr / 2);
        if s.flags.nobits {
            self.zero(at, s.size.div_ceil(2));
        } else {
            let words: Vec<u64> = pack16(&s.data).into_iter().map(u64::from).collect();
            self.section_words(at, &words);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-030
    /// The words `lo..hi` of a section at `addr`.
    fn contents(&mut self, s: &sharc_obj::Section, (addr, lo, hi): (u32, usize, usize)) {
        if s.flags.nobits {
            self.zero((s.width, addr), (hi - lo) as u32);
        } else {
            let hi = hi.min(s.data.len());
            self.section_words((s.width, addr), &s.data[lo..hi]);
        }
    }

    // TRLC-LINKS: REQ-TC-030
    fn section(&mut self, s: &sharc_obj::Section) -> Result<(), BuildError> {
        let lo = self.ivt_part(s)?;
        let external = self.check_place(s)?;
        let hi = s.size as usize;
        if lo >= hi {
            return Ok(());
        }
        let addr = s.addr + lo as u32;
        if let Some(lma) = s.lma {
            // overlay: stored packed at its load address; the program copies it to `addr`
            self.section_words((Width::W32, lma), &packed(s));
            return Ok(());
        }
        if external && s.width == Width::W48 {
            return self.external_code(s, (addr, lo, hi));
        }
        if external && s.width == Width::W16 {
            return self.external_visa(s);
        }
        self.contents(s, (addr, lo, hi));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-031
    /// FINAL_INIT (manual 5-29): save the instruction at the SPI vector in the header, put
    /// RTI there and the self-modifying patch at the reset vector.
    fn final_init(mut self) -> Built {
        let saved = self.ivt[SPI_VECTOR];
        let rv = self.ivt[RESET_VECTOR];
        if rv != 0 && rv != OPC_IDLE {
            self.warnings.push(format!(
                "IVT+{RESET_VECTOR:#x} holds {rv:#014x}; it is overwritten by the FINAL_INIT patch (use NOP or IDLE)"
            ));
        }
        let top = self.ivt[FINAL_LOOP_TOP];
        // the RTI that ends an unused vector is no loss
        if top != 0 && top != OPC_RTI {
            self.warnings.push(format!(
                "IVT+{FINAL_LOOP_TOP:#x} holds {top:#014x}; it runs with the FINAL_INIT patch and becomes a NOP"
            ));
        }
        self.ivt[FINAL_LOOP_TOP] = 0;
        self.ivt[SPI_VECTOR] = OPC_RTI;
        self.ivt[RESET_VECTOR] = OPC_FINAL_PATCH;
        self.header(
            Tag::FinalInit,
            ((saved & 0xFFFF) as u32) << 16,
            (saved >> 16) as u32,
        );
        let ivt = pack48(&self.ivt);
        self.out.extend(ivt);
        Built {
            words: self.out,
            warnings: self.warnings,
        }
    }
}

// TRLC-LINKS: REQ-TC-030
/// The external memory set-up must describe the memory that this processor's boot can start.
fn check_ext_init(memory: BootMemory, init: &crate::ext::ExtInit) -> Result<(), BuildError> {
    let described = if init.sdram {
        BootMemory::Sdram
    } else {
        BootMemory::Ddr2
    };
    if memory != described {
        return Err(BuildError(format!(
            "--ext-init describes {described:?}, and the boot of this processor can start \
             {memory:?} (ADSP-2146x: DDR2, ADSP-21489: SDRAM)"
        )));
    }
    Ok(())
}

/// Start of SDRAM bank 0 in normal and instruction words.
const SDRAM_START: u32 = 0x20_0000;

// TRLC-LINKS: REQ-TC-030
/// The part of SDRAM bank 0 that the section's load address must stay in (start, end) and the
/// addresses it takes (ADSP-2148x data sheet rev I, tables 7–8). Overlays have packed
/// normal-word load addresses, even for code in another view.
fn sdram_extent(s: &sharc_obj::Section) -> Option<((u32, u64), u64)> {
    let size = u64::from(s.size);
    Some(match (s.lma, s.width) {
        (Some(_), Width::W48 | Width::W40) => ((SDRAM_START, 0x400_0000), size.div_ceil(2) * 3),
        (Some(_), _) => (
            (SDRAM_START, 0x400_0000),
            (size * u64::from(s.width.units())).div_ceil(2),
        ),
        (None, Width::W32) => ((SDRAM_START, 0x400_0000), size),
        (None, Width::W48) => ((SDRAM_START, 0x60_0000), size),
        (None, Width::W16) => ((0x60_0000, 0x100_0000), size),
        _ => return None,
    })
}

// TRLC-LINKS: REQ-TC-030
/// A section loaded to SDRAM needs the controller's set-up and must fit in bank 0.
fn check_sdram(s: &sharc_obj::Section, ready: bool) -> Result<(), BuildError> {
    let load = s.lma.unwrap_or(s.addr);
    if load < SDRAM_START {
        return Ok(());
    }
    if !ready {
        return Err(BuildError(format!("{} needs SDRAM --ext-init", s.name)));
    }
    let ((start, end), count) = sdram_extent(s)
        .ok_or_else(|| BuildError(format!("{}: unsupported SDRAM width", s.name)))?;
    if load < start || u64::from(load) + count > end {
        return Err(BuildError(format!("{} is outside SDRAM bank 0", s.name)));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-030
/// Whether section `s` of an executable is sent.
fn is_loaded(s: &sharc_obj::Section) -> bool {
    s.flags.alloc && s.size > 0 && s.width != Width::W8
}

/// Build the stream. `kernel` must be 384 words (the packed 256-instruction kernel), or
/// empty to build a stream without kernel.
// TRLC-LINKS: REQ-TC-030
// ENGMODEL-LINKS: IF-TC-BOOT-STREAM, DO-TC-BOOT-STREAM
pub fn build(exe: &Object, kernel: &[u32], opts: &Options) -> Result<Built, BuildError> {
    let memory = boot(exe.flags).map_or(BootMemory::None, |b| b.memory);
    if let Some(init) = &opts.ext_init {
        check_ext_init(memory, init)?;
    }
    if !kernel.is_empty() && kernel.len() != KERNEL_WORDS {
        return Err(BuildError(format!(
            "kernel is {} words, expected {KERNEL_WORDS}",
            kernel.len()
        )));
    }
    let mut st = Stream {
        out: kernel.to_vec(),
        warnings: Vec::new(),
        ivt: vec![0u64; IVT_INSNS],
        ivt_start: ivt_start(exe.flags),
        min_zero: opts.min_zero_run,
        ext_ready: opts.ext_init.is_some(),
    };
    if let Some(x) = &opts.ext_init {
        st.ext_init(exe, x)?;
    }
    for s in exe.sections.iter().filter(|s| is_loaded(s)) {
        if memory == BootMemory::Sdram {
            check_sdram(s, st.ext_ready)?;
        }
        st.section(s)?;
    }
    Ok(st.final_init())
}

// TRLC-LINKS: REQ-TC-030
/// Normal-word address and size (whole normal words) of a section's memory (data sheet table 3
/// views; block bases are multiples of 0x20000).
fn normal_view(w: Width, addr: u32, size: u32) -> Option<(u32, u32)> {
    match w {
        Width::W32 => Some((addr, size)),
        Width::W64 => Some((addr * 2, size * 2)),
        Width::W16 => Some((addr.div_ceil(2), size / 2)),
        Width::W48 | Width::W40 => {
            let b = addr & !0x1_FFFF;
            let off = addr - b;
            let start = b + (off * 3).div_ceil(2);
            Some((start, size * 3 / 2 - 1))
        }
        Width::W8 => None,
    }
}

/// The instructions of the vector table as an address distance.
const IVT_WORDS: u32 = IVT_INSNS as u32;

/// IDLE opcode (PGR type 22, `IDLE;`): bits 47..40 = 0x02, bit 39 set.
pub const OPC_IDLE: u64 = 0x0280_0000_0000;

// TRLC-LINKS: REQ-TC-030
/// The IVT's 256 instructions occupy 384 normal words of block 0, on the ADSP-2146x
/// 0x92000..0x9217F (= short words 0x124000..0x1242FF, long words 0x49000..0x490BF), on the
/// ADSP-2137x 0x98000..0x9817F.
fn overlaps_ivt_physically(ivt_start: u32, (w, addr): At, size: u32) -> bool {
    let Some((nw, _)) = normal_view(Width::W48, ivt_start, IVT_WORDS) else {
        return false;
    };
    let nw = u64::from(nw);
    let (s, e) = (addr as u64, addr as u64 + size as u64);
    let (a, b) = match w {
        Width::W32 => (nw, nw + 0x180),
        Width::W16 => (nw * 2, nw * 2 + 0x300),
        Width::W64 => (nw / 2, nw / 2 + 0xC0),
        _ => return false,
    };
    s < b && a < e
}

// TRLC-LINKS: REQ-TC-031
/// Pack a linked kernel executable into the 384 kernel words: the 256 instructions at
/// [`ivt_start`] (HWR 24-25: the boot DMA loads 256 x 48-bit words at IVT_START_ADDRESS).
/// The kernel must not have contents outside that range.
pub fn kernel_from_exe(k: &Object) -> Result<Vec<u32>, BuildError> {
    let mut img = vec![0u64; IVT_INSNS];
    let ivt_start = ivt_start(k.flags);
    let end = ivt_start + IVT_WORDS;
    for s in k.sections.iter().filter(|s| s.flags.alloc && s.size > 0) {
        if !matches!(s.width, Width::W48) || s.addr < ivt_start || s.end() > end {
            return Err(BuildError(format!(
                "kernel section {} ({} words at {:#x}) is outside the 256 instructions at {ivt_start:#x}",
                s.name, s.size, s.addr
            )));
        }
        for (k, &w) in s.data.iter().enumerate() {
            img[(s.addr - ivt_start) as usize + k] = w;
        }
    }
    Ok(pack48(&img))
}

#[cfg(test)]
mod tests {
    use super::*;
    use sharc_obj::{SecFlags, Section};

    fn section((name, width): (&str, Width), flags: SecFlags, addr: u32) -> Section {
        Section {
            addr,
            ..Section::new(name, width, flags)
        }
    }

    const CODE: SecFlags = SecFlags {
        alloc: true,
        exec: true,
        write: false,
        pm: false,
        nobits: false,
    };
    const DATA: SecFlags = SecFlags {
        alloc: true,
        exec: false,
        write: false,
        pm: false,
        nobits: false,
    };

    /// The IVT: two jumps (at the reset+1 and SPI vectors).
    fn ivt() -> Section {
        let mut ivt = section((".ivt", Width::W48), CODE, IVT_START);
        for k in 0..0x40 {
            ivt.push(match k {
                5 => 0x063E_0008_C100,
                0x30 => 0x063E_0008_CB43,
                _ => 0,
            });
        }
        ivt
    }

    /// Code with a zero run inside.
    fn text() -> Section {
        let mut text = section((".text", Width::W48), CODE, 0x8C100);
        for k in 0..41u64 {
            text.push(if (10..30).contains(&k) { 0 } else { k + 1 });
        }
        text
    }

    fn exe() -> Object {
        let mut data = section((".data", Width::W32), DATA, 0xB2000);
        data.push(0xDEAD_BEEF);
        let bss = Section {
            size: 70000,
            ..section(
                (".bss", Width::W32),
                SecFlags {
                    nobits: true,
                    ..DATA
                },
                0xB2001,
            )
        };
        let mut sw = section((".sw", Width::W16), DATA, 0x164000);
        for k in 0..3 {
            sw.push(0x1111 * (k + 1));
        }
        Object {
            kind: sharc_obj::ObjKind::Executable,
            sections: vec![ivt(), text(), data, bss, sw],
            ..Default::default()
        }
    }

    #[test]
    // TRLC-LINKS: REQ-TC-030
    fn adsp21489_external_boot_requires_sdram() {
        let mut image = exe();
        image.flags = sharc_obj::EF_SHARC_21489;
        let opts = Options {
            ext_init: Some(
                crate::ext::ExtInit::parse(
                    "ddr2_banks 0\nddr2rrc 0x60C\nddr2ctl0 0x18018\ndelay_words 32\n",
                )
                .unwrap(),
            ),
            ..Default::default()
        };
        assert!(matches!(build(&image, &[], &opts), Err(e) if e.0.contains("DDR2")));
        image.sections[1].lma = Some(0x20_0000);
        assert!(matches!(build(&image, &[], &Options::default()), Err(e) if e.0.contains("SDRAM")));
        let init = Options {
            ext_init: Some(
                crate::ext::ExtInit::parse("epctl 0xf1\nsdrrc 1030\nsdctl 0x2a042362").unwrap(),
            ),
            ..Default::default()
        };
        assert!(build(&exe(), &[], &init).is_err());
        // pack48 pads 41 instructions to 21 pairs of three normal words.
        image.sections[1].lma = Some(0x400_0000 - 63);
        assert!(build(&image, &[], &init).is_ok());
        image.sections[1].lma = Some(0x400_0000 - 62);
        assert!(build(&image, &[], &init).is_err());
    }

    #[test]
    // TRLC-LINKS: REQ-TC-030
    fn builds_and_walks() {
        let k: Vec<u32> = (0..KERNEL_WORDS as u32).collect();
        let b = build(&exe(), &k, &Options::default()).unwrap();
        assert!(b.warnings.is_empty(), "{:?}", b.warnings);
        let s = walk(&b.words, KERNEL_WORDS).unwrap();
        assert!(s.problems.is_empty(), "{:?}", s.problems);
        assert_eq!(s.kernel, k);
        let mut tags: Vec<(Tag, u32, u32)> = Vec::new();
        for b in &s.blocks {
            match tags.last_mut() {
                // a zeroed run comes in full blocks that follow each other, then the rest
                Some((Tag::ZeroLdata, n, at)) if b.tag == Tag::ZeroLdata => {
                    assert_eq!((*n % MAX_ZERO_COUNT, *at + *n), (0, b.addr));
                    assert!(b.count <= MAX_ZERO_COUNT);
                    *n += b.count;
                }
                _ => tags.push((b.tag, b.count, b.addr)),
            }
        }
        assert_eq!(
            tags,
            vec![
                (Tag::InitL48, 10, 0x8C100),
                (Tag::ZeroL48, 20, 0x8C10A),
                (Tag::InitL48, 11, 0x8C11E),
                (Tag::InitL32, 1, 0xB2000),
                (Tag::ZeroLdata, 70000, 0xB2001),
                (Tag::InitL16, 3, 0x164000),
                (Tag::FinalInit, 0xCB43_0000, 0x063E_0008),
            ]
        );
        assert_eq!(s.blocks[2].words(), (31..=41).collect::<Vec<u64>>());
        assert_eq!(
            s.blocks[s.blocks.len() - 2].words(),
            vec![0x1111, 0x2222, 0x3333]
        );
        let f = s.final_block().unwrap();
        assert_eq!(f.saved_instruction(), 0x063E_0008_CB43);
        let ivt = f.words();
        assert_eq!(ivt[4], OPC_FINAL_PATCH);
        assert_eq!(ivt[5], 0x063E_0008_C100);
        assert_eq!(ivt[0x30], OPC_RTI);
        assert!(describe(&s).contains("(RTI)"));
    }

    // TRLC-LINKS: REQ-TC-030
    #[test]
    fn warns_on_reset_vector_code() {
        let mut e = exe();
        e.sections[0].data[4] = 0x1234;
        let b = build(&e, &[], &Options::default()).unwrap();
        assert_eq!(b.warnings.len(), 1);
    }

    // TRLC-LINKS: REQ-TC-030
    #[test]
    fn rejects_data_over_ivt() {
        let mut e = exe();
        e.sections[2].addr = 0x92100;
        assert!(build(&e, &[], &Options::default()).is_err());
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-032
    #[test]
    fn large_init_is_split() {
        let mut e = exe();
        e.sections[2].data = vec![7; 70000];
        e.sections[2].size = 70000;
        e.sections[3].addr = 0xB2000 + 70000;
        let b = build(&e, &[], &Options::default()).unwrap();
        let s = walk(&b.words, 0).unwrap();
        let l32: Vec<_> = s
            .blocks
            .iter()
            .filter(|b| b.tag == Tag::InitL32)
            .map(|b| (b.count, b.addr))
            .collect();
        assert_eq!(
            l32,
            vec![
                (0x7FFE, 0xB2000),
                (0x7FFE, 0xB2000 + 0x7FFE),
                (70000 - 2 * 0x7FFE, 0xB2000 + 2 * 0x7FFE)
            ]
        );
    }
}
