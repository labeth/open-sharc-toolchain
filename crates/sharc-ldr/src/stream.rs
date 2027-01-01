// ENGMODEL-OWNER-UNIT: FU-TC-LDR
//! Boot stream format: block headers, tags, payload packing, walker/verifier.
//!
//! Source: Loader and Utilities Manual (VisualDSP++ 4.5), chapter 5 ("ADSP-2126x/2136x/2137x
//! Processor Boot Streams", 5-23..5-32), the boot-stream layout shared by the later SHARC
//! parts, and the ADSP-214xx HWR chapter 24 ("SPI Boot Packing", 24-16..24-20).
//!
//! A stream is a sequence of 32-bit words (sent LSB first; stored in files as little-endian
//! 32-bit words). It starts with the boot kernel: 256 instructions packed into 384 words
//! (HWR 24-15: SPI DMA count 0x180). Then blocks, each a three-word header
//! (tag, count, address; manual 5-23) followed by the packed payload, ending with FINAL_INIT,
//! whose header holds a saved IVT instruction and is followed by 384 words (256 instructions)
//! for the interrupt vector table.

use std::fmt;

/// Words in the kernel and in the FINAL_INIT payload: 256 x 48-bit = 384 x 32-bit (HWR 24-15).
pub const KERNEL_WORDS: usize = 0x180;
/// Instructions in the IVT / kernel image.
pub const IVT_INSNS: usize = 256;

/// The tags by code and their names.
const TAGS: [(Tag, &str); 12] = [
    (Tag::FinalInit, "FINAL_INIT"),
    (Tag::ZeroLdata, "ZERO_LDATA"),
    (Tag::ZeroL48, "ZERO_L48"),
    (Tag::InitL16, "INIT_L16"),
    (Tag::InitL32, "INIT_L32"),
    (Tag::InitL48, "INIT_L48"),
    (Tag::InitL64, "INIT_L64"),
    (Tag::ZeroExt8, "ZERO_EXT8"),
    (Tag::ZeroExt16, "ZERO_EXT16"),
    (Tag::InitExt8, "INIT_EXT8"),
    (Tag::InitExt16, "INIT_EXT16"),
    (Tag::MultiProc, "MULTI_PROC"),
];

/// Block tags, manual Table 5-12 (5-23, 5-24).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Tag {
    FinalInit,
    ZeroLdata,
    ZeroL48,
    InitL16,
    InitL32,
    InitL48,
    InitL64,
    ZeroExt8,
    ZeroExt16,
    InitExt8,
    InitExt16,
    MultiProc,
}

impl Tag {
    // TRLC-LINKS: REQ-TC-030, REQ-TC-032
    pub fn from_word(w: u32) -> Option<Tag> {
        TAGS.get(w as usize).map(|t| t.0)
    }
    // TRLC-LINKS: REQ-TC-030
    pub fn code(self) -> u32 {
        self as u32
    }
    // TRLC-LINKS: REQ-TC-032
    pub fn name(self) -> &'static str {
        TAGS[self as usize].1
    }
    // TRLC-LINKS: REQ-TC-030, REQ-TC-032
    /// Number of 32-bit payload words after the header for a given count (Table 5-12 and
    /// the packing rules 5-26..5-28: INIT_L48 and INIT_L16 pad to an even count; the header
    /// keeps the original count).
    pub fn payload_words(self, count: u32) -> usize {
        let c = count as usize;
        match self {
            Tag::FinalInit => KERNEL_WORDS,
            Tag::ZeroLdata | Tag::ZeroL48 | Tag::ZeroExt8 | Tag::ZeroExt16 | Tag::MultiProc => 0,
            Tag::InitL16 => c.div_ceil(2),
            Tag::InitL32 | Tag::InitExt8 | Tag::InitExt16 => c,
            Tag::InitL48 => c.div_ceil(2) * 3,
            Tag::InitL64 => 2 * c,
        }
    }
    // TRLC-LINKS: REQ-TC-030
    pub fn is_zero(self) -> bool {
        matches!(
            self,
            Tag::ZeroLdata | Tag::ZeroL48 | Tag::ZeroExt8 | Tag::ZeroExt16
        )
    }
}

/// Pack 48-bit words two per three 32-bit words (manual Table 5-13, HWR Figure 24-4):
/// `111122223333, 444455556666` -> `22223333, 66661111, 44445555`. An odd count is padded
/// with a zero instruction.
// TRLC-LINKS: REQ-TC-030
pub fn pack48(insns: &[u64]) -> Vec<u32> {
    let mut out = Vec::with_capacity(insns.len().div_ceil(2) * 3);
    for p in insns.chunks(2) {
        let a = p[0] & 0xFFFF_FFFF_FFFF;
        let b = p.get(1).copied().unwrap_or(0) & 0xFFFF_FFFF_FFFF;
        out.push(a as u32);
        out.push(((b & 0xFFFF) << 16 | (a >> 32)) as u32);
        out.push((b >> 16) as u32);
    }
    out
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-032
/// Inverse of [`pack48`]: `words.len()` must be a multiple of 3; returns 2 per triple.
pub fn unpack48(words: &[u32]) -> Vec<u64> {
    let mut out = Vec::with_capacity(words.len() / 3 * 2);
    for t in words.chunks_exact(3) {
        let (w0, w1, w2) = (t[0] as u64, t[1] as u64, t[2] as u64);
        out.push(w0 | (w1 & 0xFFFF) << 32);
        out.push(w1 >> 16 | w2 << 16);
    }
    out
}

// TRLC-LINKS: REQ-TC-030
/// 16-bit words, two per 32-bit word, first in the low half (Table 5-14: `1122, 3344` ->
/// `33441122`); odd count padded with zero.
pub fn pack16(v: &[u64]) -> Vec<u32> {
    v.chunks(2)
        .map(|p| (p[0] & 0xFFFF) as u32 | ((p.get(1).copied().unwrap_or(0) & 0xFFFF) as u32) << 16)
        .collect()
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-032
pub fn unpack16(words: &[u32]) -> Vec<u64> {
    words
        .iter()
        .flat_map(|&w| [(w & 0xFFFF) as u64, (w >> 16) as u64])
        .collect()
}

// TRLC-LINKS: REQ-TC-030
/// 64-bit words, low half first (Table 5-15: `1111222233334444` -> `33334444, 11112222`).
pub fn pack64(v: &[u64]) -> Vec<u32> {
    v.iter()
        .flat_map(|&x| [x as u32, (x >> 32) as u32])
        .collect()
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-032
pub fn unpack64(words: &[u32]) -> Vec<u64> {
    words
        .chunks_exact(2)
        .map(|p| p[0] as u64 | (p[1] as u64) << 32)
        .collect()
}

/// One block as found in a stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    /// Byte offset of the header in the stream file.
    pub offset: usize,
    pub tag_word: u32,
    pub tag: Tag,
    pub count: u32,
    pub addr: u32,
    /// Packed payload words.
    pub payload: Vec<u32>,
}

impl Block {
    // TRLC-LINKS: REQ-TC-032
    /// FINAL_INIT: the IVT instruction saved in the header (manual Listing 5-2:
    /// count = 16 LSBs << 16, address = 32 MSBs).
    pub fn saved_instruction(&self) -> u64 {
        (self.addr as u64) << 16 | (self.count >> 16) as u64
    }
    // TRLC-LINKS: REQ-TC-032
    /// Unpacked payload words in the block's own width (48-bit for L48 / FINAL).
    pub fn words(&self) -> Vec<u64> {
        let c = self.count as usize;
        match self.tag {
            Tag::InitL48 => unpack48(&self.payload)[..c].to_vec(),
            Tag::FinalInit => unpack48(&self.payload),
            Tag::InitL16 => unpack16(&self.payload)[..c].to_vec(),
            Tag::InitL64 => unpack64(&self.payload),
            _ => self.payload.iter().map(|&w| w as u64).collect(),
        }
    }
}

/// A parsed stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stream {
    pub kernel: Vec<u32>,
    pub blocks: Vec<Block>,
    /// Words after the FINAL_INIT payload (should be none).
    pub trailing_words: usize,
    /// Format violations found while walking (fatal ones stop the walk).
    pub problems: Vec<String>,
    /// Deviations from what our builder emits that the format tolerates (e.g. non-zero
    /// padding: the manual says the loader pads with zero, 5-26/5-27, but a kernel ignores it).
    pub notes: Vec<String>,
}

impl Stream {
    // TRLC-LINKS: REQ-TC-032
    pub fn final_block(&self) -> Option<&Block> {
        self.blocks.iter().find(|b| b.tag == Tag::FinalInit)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalkError(pub String);
impl fmt::Display for WalkError {
    // TRLC-LINKS: REQ-TC-032
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for WalkError {}

// TRLC-LINKS: REQ-TC-032
/// Little-endian 32-bit words of a stream file (trailing partial word reported as error).
pub fn words_from_bytes(b: &[u8]) -> Result<Vec<u32>, WalkError> {
    if !b.len().is_multiple_of(4) {
        return Err(WalkError(format!(
            "file length {:#x} is not a multiple of 4",
            b.len()
        )));
    }
    Ok(b.chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect())
}

// TRLC-LINKS: REQ-TC-030
pub fn words_to_bytes(w: &[u32]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_le_bytes()).collect()
}

// ENGMODEL-LINKS: SM-TC-LDR-WALK, STATE-LDR-KERNEL, STATE-LDR-BLOCKS, STATE-LDR-FINAL, STATE-LDR-DEFECTIVE, STATE-LDR-REJECTED, TR-LDR-KERNEL-READ, TR-LDR-SHORT, TR-LDR-BLOCK, TR-LDR-FINAL, EVT-SM-LDR-KERNEL-READ, EVT-SM-LDR-SHORT, EVT-SM-LDR-BLOCK, EVT-SM-LDR-FINAL-INIT
/// Walk a stream. `kernel_words` is the kernel length in words (384 normally, 0 for a
/// stream built without a kernel). Stops at FINAL_INIT, an unknown tag or truncation.
// TRLC-LINKS: REQ-TC-032
pub fn walk(words: &[u32], kernel_words: usize) -> Result<Stream, WalkError> {
    if words.len() < kernel_words {
        return Err(WalkError("stream shorter than the kernel".into()));
    }
    let mut s = Stream {
        kernel: words[..kernel_words].to_vec(),
        blocks: Vec::new(),
        trailing_words: 0,
        problems: Vec::new(),
        notes: Vec::new(),
    };
    let mut i = kernel_words;
    loop {
        let b = match next_block(words, i) {
            Ok(b) => b,
            Err(p) => {
                s.problems.push(p);
                break;
            }
        };
        verify_block(&b, &mut s.problems, &mut s.notes);
        i += 3 + b.payload.len();
        let last = b.tag == Tag::FinalInit;
        s.blocks.push(b);
        if last {
            s.trailing(words.len() - i);
            break;
        }
    }
    Ok(s)
}

// ENGMODEL-LINKS: TR-LDR-BROKEN, EVT-SM-LDR-BROKEN
// TRLC-LINKS: REQ-TC-032
/// The block at word `i` (Err: the problem that ends the walk).
fn next_block(words: &[u32], i: usize) -> Result<Block, String> {
    if i + 3 > words.len() {
        return Err(format!(
            "truncated: no FINAL_INIT before end of stream at {:#x}",
            i * 4
        ));
    }
    let (tw, count, addr) = (words[i], words[i + 1], words[i + 2]);
    let tag = Tag::from_word(tw)
        .ok_or_else(|| format!("unknown block tag {tw:#010x} at {:#x}", i * 4))?;
    let n = tag.payload_words(count);
    let start = i + 3;
    if start + n > words.len() {
        return Err(format!(
            "{} at {:#x}: payload of {n} words runs past end of stream",
            tag.name(),
            i * 4
        ));
    }
    Ok(Block {
        offset: i * 4,
        tag_word: tw,
        tag,
        count,
        addr,
        payload: words[start..start + n].to_vec(),
    })
}

impl Stream {
    // ENGMODEL-LINKS: TR-LDR-FINAL-TRAILING, EVT-SM-LDR-FINAL-TRAILING
    // TRLC-LINKS: REQ-TC-032
    /// The words after FINAL_INIT (a problem if any).
    fn trailing(&mut self, n: usize) {
        self.trailing_words = n;
        if n != 0 {
            self.problems.push(format!("{n} words after FINAL_INIT"));
        }
    }
}

// TRLC-LINKS: REQ-TC-032
/// A non-zero pad of an odd INIT_L48 or INIT_L16 count.
fn pad_note(b: &Block) -> Option<String> {
    let at = b.offset;
    let last = b.payload.len();
    match b.tag {
        Tag::InitL48 if b.count % 2 == 1 => {
            let nonzero = b.payload[last - 1] != 0 || b.payload[last - 2] >> 16 != 0;
            nonzero.then(|| format!("INIT_L48 at {at:#x}: pad instruction not zero"))
        }
        Tag::InitL16 if b.count % 2 == 1 => (b.payload[last - 1] >> 16 != 0)
            .then(|| format!("INIT_L16 at {at:#x}: pad word not zero")),
        _ => None,
    }
}

// ENGMODEL-LINKS: TR-LDR-BLOCK-DEFECT, EVT-SM-LDR-BLOCK-DEFECT
// TRLC-LINKS: REQ-TC-032
fn verify_block(b: &Block, p: &mut Vec<String>, notes: &mut Vec<String>) {
    notes.extend(pad_note(b));
    if b.count == 0 && b.tag != Tag::FinalInit && b.tag != Tag::MultiProc {
        p.push(format!("{} at {:#x}: count 0", b.tag.name(), b.offset));
    }
}

/// FINAL_INIT conventions (manual 5-29): RTI at the boot peripheral's vector, the
/// self-modifying multifunction instruction at IVT+4.
pub const OPC_RTI: u64 = 0x0B3E_0000_0000;
pub const OPC_FINAL_PATCH: u64 = 0x3973_2D80_2000;
/// Vector offset of P1I (SPIHI at reset; PGR Table B-2, HWR 24-21).
pub const SPI_VECTOR: usize = 0x30;
pub const RESET_VECTOR: usize = 0x04;
/// First instruction of the loop around the patch: a NOP (EE-345 listing 7).
pub const FINAL_LOOP_TOP: usize = 0x03;

// TRLC-LINKS: REQ-TC-032
/// The IVT words FINAL_INIT patches.
fn describe_final(o: &mut String, ivt: &[u64]) {
    use std::fmt::Write as _;
    let _ = writeln!(
        o,
        "final: ivt[{:#x}]={:#014x}{} ivt[{:#x}]={:#014x}{}",
        RESET_VECTOR,
        ivt[RESET_VECTOR],
        if ivt[RESET_VECTOR] == OPC_FINAL_PATCH {
            " (patch)"
        } else {
            " (NOT the FINAL_INIT patch)"
        },
        SPI_VECTOR,
        ivt[SPI_VECTOR],
        if ivt[SPI_VECTOR] == OPC_RTI {
            " (RTI)"
        } else {
            " (NOT RTI)"
        }
    );
}

// TRLC-LINKS: REQ-TC-032
/// Human-readable block list (the `sharc-ldr --walk` output).
pub fn describe(s: &Stream) -> String {
    use std::fmt::Write as _;
    let mut o = String::new();
    let _ = writeln!(o, "kernel: {} words", s.kernel.len());
    for b in &s.blocks {
        let _ = write!(
            o,
            "{:06x} {:<10} tag={:#04x} count={:>6} addr={:#010x} payload={:>6} words",
            b.offset,
            b.tag.name(),
            b.tag_word,
            b.count,
            b.addr,
            b.payload.len()
        );
        if b.tag == Tag::FinalInit {
            let _ = write!(o, " saved_insn={:#014x}", b.saved_instruction());
        }
        o.push('\n');
    }
    if let Some(f) = s.final_block() {
        describe_final(&mut o, &f.words());
    }
    let _ = writeln!(o, "blocks: {}", s.blocks.len());
    for n in &s.notes {
        let _ = writeln!(o, "note: {n}");
    }
    for p in &s.problems {
        let _ = writeln!(o, "problem: {p}");
    }
    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    // TRLC-LINKS: REQ-TC-030
    fn pack48_matches_manual_table_5_13() {
        let w = pack48(&[0x1111_2222_3333, 0x4444_5555_6666, 0xAAAA_BBBB_CCCC]);
        assert_eq!(
            w,
            vec![
                0x2222_3333,
                0x6666_1111,
                0x4444_5555,
                0xBBBB_CCCC,
                0x0000_AAAA,
                0
            ]
        );
        assert_eq!(
            &unpack48(&w)[..3],
            &[0x1111_2222_3333, 0x4444_5555_6666, 0xAAAA_BBBB_CCCC]
        );
    }

    #[test]
    // TRLC-LINKS: REQ-TC-030
    fn pack48_matches_hwr_figure_24_4() {
        let w = pack48(&[0x1122_3344_5566, 0x7788_AABB_CCDD]);
        assert_eq!(w, vec![0x3344_5566, 0xCCDD_1122, 0x7788_AABB]);
    }

    #[test]
    // TRLC-LINKS: REQ-TC-030
    fn pack16_and_64_match_manual() {
        assert_eq!(
            pack16(&[0x1122, 0x3344, 0x5566]),
            vec![0x3344_1122, 0x0000_5566]
        );
        assert_eq!(
            pack64(&[0x1111_2222_3333_4444]),
            vec![0x3333_4444, 0x1111_2222]
        );
        assert_eq!(
            unpack64(&[0x3333_4444, 0x1111_2222]),
            vec![0x1111_2222_3333_4444]
        );
    }

    // TRLC-LINKS: REQ-TC-030
    #[test]
    fn payload_sizes() {
        let cases = [
            (Tag::InitL48, 18, 27),
            (Tag::InitL48, 5163, 5164 / 2 * 3),
            (Tag::InitL16, 1813, 907),
            (Tag::InitL32, 11, 11),
            (Tag::InitL64, 3, 6),
            (Tag::ZeroLdata, 1000, 0),
        ];
        for (tag, count, words) in cases {
            assert_eq!(tag.payload_words(count), words, "{tag:?} {count}");
        }
    }

    #[test]
    // TRLC-LINKS: REQ-TC-032
    fn walk_minimal_stream() {
        let mut w = vec![0u32; KERNEL_WORDS];
        w.extend([4, 2, 0xB2000, 7, 8]);
        w.extend([1, 100, 0xB2002]);
        w.extend([5, 3, 0x8C100]);
        w.extend(pack48(&[1, 2, 3]));
        w.extend([0, 0xCB43_0000, 0x063E_0008]);
        w.extend(vec![0u32; KERNEL_WORDS]);
        let s = walk(&w, KERNEL_WORDS).unwrap();
        assert_eq!(s.blocks.len(), 4);
        assert!(s.problems.is_empty(), "{:?}", s.problems);
        assert_eq!(s.blocks[2].words(), vec![1, 2, 3]);
        let last = &s.blocks[3];
        assert_eq!(
            (last.saved_instruction(), last.offset),
            (0x063E_0008_CB43, (KERNEL_WORDS + 5 + 3 + 3 + 6) * 4)
        );
    }

    #[test]
    // TRLC-LINKS: REQ-TC-032
    fn walk_reports_problems() {
        let mut w = vec![0u32; KERNEL_WORDS];
        w.extend([0x55, 1, 2]);
        let s = walk(&w, KERNEL_WORDS).unwrap();
        assert!(s.problems[0].contains("unknown block tag"));
        let mut w = vec![0u32; KERNEL_WORDS];
        w.extend([4, 10, 0xB2000, 1]);
        let s = walk(&w, KERNEL_WORDS).unwrap();
        assert!(s.problems[0].contains("runs past end"));
        let mut w = vec![0u32; KERNEL_WORDS];
        w.extend([5, 1, 0x8C100]);
        w.extend(pack48(&[1]));
        w[KERNEL_WORDS + 5] = 9;
        w.extend([0, 0, 0]);
        w.extend(vec![0u32; KERNEL_WORDS + 1]);
        let s = walk(&w, KERNEL_WORDS).unwrap();
        assert!(s.notes.iter().any(|p| p.contains("pad instruction")));
        assert!(s.problems.iter().any(|p| p.contains("after FINAL_INIT")));
    }
}
