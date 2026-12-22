// ENGMODEL-OWNER-UNIT: FU-TC-LDR
//! ADSP-2156x boot ROM loader streams (SHARC+, `-mcpu=adsp-2156x`): the 16-byte block-header
//! format of the ADSP-2156x Hardware Reference ("HWR") ch. 40, pp. 40-37..40-47, built from a
//! linked executable and walked back.
//!
//! The on-chip boot ROM loads the stream; no kernel of ours runs (unlike the 2146x, crate
//! [`crate::build`]). Each block is a header of four little-endian 32-bit words (block code,
//! target address, byte count, argument; HWR figure 40-15 p. 40-38) and its payload.
//! Targets are byte addresses: a normal word `n` is at byte `4 n`, a short word `s` at `2 s`,
//! a long word `l` at `8 l` (DS-2156x Tables 2-3 pp. 8-9), and the 48-bit words of an L1
//! block with base `B` lie contiguously, six little-endian bytes each, from byte `4 B`
//! (SHARC+ Core Programming Reference Table 6-6 p. 6-23), so 48-bit word `A` is at
//! `4 B + 6 (A - B)`. BFLAG_AUX is not used (docs/open-questions.md #sp-aux).
//!
//! A stream: a first block (BFLAG_FIRST | BFLAG_IGNORE, no payload) whose target is the entry
//! point (HWR 40-40, 40-65; #sp-boot-entry) and whose argument is the stream length (the
//! offset to whatever follows, HWR Table 40-29), then one block per run of initialised bytes
//! (normal blocks) and per NOBITS section (fill blocks with value 0, HWR Table 40-33); the
//! last block carries BFLAG_FINAL (HWR Table 40-30).

use crate::build::BuildError;
use sharc_obj::{Object, Width};
use std::collections::BTreeMap;

/// Block code flags (HWR Table 40-27 pp. 40-38..40-39).
pub const BFLAG_SAVE: u32 = 1 << 4;
pub const BFLAG_AUX: u32 = 1 << 5;
pub const BFLAG_FILL: u32 = 1 << 8;
pub const BFLAG_CALLBACK: u32 = 1 << 10;
pub const BFLAG_INIT: u32 = 1 << 11;
pub const BFLAG_IGNORE: u32 = 1 << 12;
pub const BFLAG_INDIRECT: u32 = 1 << 13;
pub const BFLAG_FIRST: u32 = 1 << 14;
pub const BFLAG_FINAL: u32 = 1 << 15;
/// HDRSIGN of a block for core 0 (bits 31-24).
pub const HDRSIGN_CORE0: u32 = 0xAD;

/// One block header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub code: u32,
    pub target: u32,
    pub count: u32,
    pub arg: u32,
}

impl Header {
    // TRLC-LINKS: REQ-TC-093
    /// A core-0 header with `flags` (BCODE and BFLAG_* bits) and a correct HDRCHK.
    pub fn new(flags: u32, place: (u32, u32), arg: u32) -> Header {
        Header {
            code: HDRSIGN_CORE0 << 24 | (flags & 0xFFFF),
            target: place.0,
            count: place.1,
            arg,
        }
        .sealed()
    }

    // TRLC-LINKS: REQ-TC-093
    /// The header with HDRCHK recomputed.
    pub fn sealed(mut self) -> Header {
        self.code = self.code & 0xFF00_FFFF | (self.xor() as u32) << 16;
        self
    }

    // TRLC-LINKS: REQ-TC-093
    pub fn bytes(&self) -> [u8; 16] {
        let mut b = [0u8; 16];
        for (k, w) in [self.code, self.target, self.count, self.arg]
            .iter()
            .enumerate()
        {
            b[4 * k..4 * k + 4].copy_from_slice(&w.to_le_bytes());
        }
        b
    }

    // TRLC-LINKS: REQ-TC-093
    pub fn from_bytes(b: &[u8; 16]) -> Header {
        let w = |k: usize| u32::from_le_bytes([b[4 * k], b[4 * k + 1], b[4 * k + 2], b[4 * k + 3]]);
        Header {
            code: w(0),
            target: w(1),
            count: w(2),
            arg: w(3),
        }
    }

    // TRLC-LINKS: REQ-TC-093
    /// XOR of the header bytes other than HDRCHK (#sp-hdrchk).
    fn xor(&self) -> u8 {
        let b = self.bytes();
        b.iter()
            .enumerate()
            .filter(|(k, _)| *k != 2)
            .fold(0, |a, (_, x)| a ^ x)
    }

    // TRLC-LINKS: REQ-TC-093
    /// HDRCHK (bits 23-16) matches the other header bytes.
    pub fn checksum_ok(&self) -> bool {
        self.code.to_le_bytes()[2] == self.xor()
    }

    // TRLC-LINKS: REQ-TC-093
    pub fn has(&self, flag: u32) -> bool {
        self.code & flag != 0
    }

    // TRLC-LINKS: REQ-TC-093
    /// The block has a payload of `count` bytes in the stream (fill and ignore blocks do not
    /// carry one, HWR Tables 40-32, 40-33).
    pub fn payload_len(&self) -> usize {
        if self.has(BFLAG_FILL) {
            0
        } else {
            self.count as usize
        }
    }
}

/// One block of a stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RomBlock {
    pub header: Header,
    pub payload: Vec<u8>,
}

/// Options of [`build`].
#[derive(Clone, Copy, Debug, Default)]
pub struct RomOptions {
    /// BCODE (bits 3-0), specific to the boot mode (HWR Table 40-27).
    pub bcode: u32,
}

// TRLC-LINKS: REQ-TC-093
/// Byte address of word `a` of a section of width `w` (the module documentation).
pub fn byte_address(w: Width, a: u32) -> Option<u32> {
    let a = a as u64;
    let b = match w {
        Width::W16 => 2 * a,
        Width::W32 => 4 * a,
        Width::W64 => 8 * a,
        Width::W48 | Width::W40 => {
            let base = a & !0xFFFF;
            4 * base + 6 * (a - base)
        }
        Width::W8 => return None,
    };
    u32::try_from(b).ok()
}

// TRLC-LINKS: REQ-TC-093
/// The little-endian bytes of one word of width `w`.
fn word_bytes(w: Width, v: u64) -> impl Iterator<Item = u8> {
    v.to_le_bytes().into_iter().take(w.bytes().min(8))
}

/// Initialised bytes and zero-filled ranges of an executable.
type Image = (BTreeMap<u32, u8>, Vec<(u32, u32)>);

// TRLC-LINKS: REQ-TC-093
fn image(exe: &Object) -> Result<Image, BuildError> {
    let mut bytes = BTreeMap::new();
    let mut zero = Vec::new();
    let loaded = exe
        .sections
        .iter()
        .filter(|s| s.flags.alloc && s.size > 0 && s.width != Width::W8);
    for s in loaded {
        let start = byte_address(s.width, s.addr)
            .ok_or_else(|| BuildError(format!("{}: no byte address", s.name)))?;
        if s.flags.nobits {
            let end = start + s.size * len32(s.width.bytes());
            zero.extend(fill_range(&mut bytes, (start, end)));
            continue;
        }
        let all = s.data.iter().flat_map(|&v| word_bytes(s.width, v));
        for (k, b) in all.enumerate() {
            bytes.insert(start + len32(k), b);
        }
    }
    Ok((bytes, zero))
}

// TRLC-LINKS: REQ-TC-093
/// The zero-filled bytes `start..end` as a fill block (target, count), both divisible by 4 (HWR
/// 40-39). Sections of 48-bit words may start or end between: those bytes go into the image
/// `bytes` as zeros, so that a fill never covers a neighbour's bytes.
fn fill_range(bytes: &mut BTreeMap<u32, u8>, (start, end): (u32, u32)) -> Option<(u32, u32)> {
    let (lo, hi) = (start.next_multiple_of(4).min(end), end & !3);
    let edges = if lo < hi {
        (start..lo).chain(hi..end)
    } else {
        (start..end).chain(end..end)
    };
    bytes.extend(edges.map(|a| (a, 0)));
    (lo < hi).then(|| (lo, hi - lo))
}

// TRLC-LINKS: REQ-TC-093
/// Runs of consecutive byte addresses, widened to multiples of 4 (HWR 40-39: target and
/// count divisible by 4); bytes the image does not define are zero.
fn runs(bytes: &BTreeMap<u32, u8>) -> Vec<(u32, Vec<u8>)> {
    let mut out: Vec<(u32, Vec<u8>)> = Vec::new();
    for (&a, &b) in bytes {
        let a4 = a & !3;
        match out.last_mut() {
            Some((s, v)) if *s + len32(v.len()) >= a4 => {
                v.resize((a - *s) as usize, 0);
                v.push(b);
            }
            _ => out.push((a4, {
                let mut v = vec![0; (a - a4) as usize];
                v.push(b);
                v
            })),
        }
    }
    for (_, v) in &mut out {
        v.resize(v.len().div_ceil(4) * 4, 0);
    }
    out
}

/// The boot ROM stream of a linked SHARC+ executable.
// TRLC-LINKS: REQ-TC-093
pub fn build(exe: &Object, opts: &RomOptions) -> Result<Vec<RomBlock>, BuildError> {
    if !exe.entry.is_multiple_of(4) {
        return Err(BuildError(format!(
            "entry {:#x} is not divisible by 4 (HWR 40-39)",
            exe.entry
        )));
    }
    let (bytes, zero) = image(exe)?;
    let mut blocks: Vec<RomBlock> = runs(&bytes)
        .into_iter()
        .map(|(t, payload)| RomBlock {
            header: Header::new(0, (t, len32(payload.len())), 0),
            payload,
        })
        .collect();
    blocks.extend(zero.into_iter().map(|(t, n)| RomBlock {
        header: Header::new(BFLAG_FILL, (t, n), 0),
        payload: Vec::new(),
    }));
    let Some(last) = blocks.last_mut() else {
        return Err(BuildError("nothing to load".into()));
    };
    last.header.code |= BFLAG_FINAL;
    last.header = last.header.sealed();
    let len: usize = blocks.iter().map(|b| 16 + b.payload.len()).sum::<usize>() + 16;
    let first = Header::new(BFLAG_FIRST | BFLAG_IGNORE, (exe.entry, 0), len32(len));
    blocks.insert(
        0,
        RomBlock {
            header: first,
            payload: Vec::new(),
        },
    );
    for b in &mut blocks {
        b.header.code = b.header.code & !15 | (opts.bcode & 15);
        b.header = b.header.sealed();
    }
    Ok(blocks)
}

// TRLC-LINKS: REQ-TC-093
/// The bytes of a stream.
pub fn to_bytes(blocks: &[RomBlock]) -> Vec<u8> {
    let each = blocks.iter().flat_map(|b| {
        b.header
            .bytes()
            .into_iter()
            .chain(b.payload.iter().copied())
    });
    each.collect()
}

/// Read a stream back, checking HDRSIGN, HDRCHK, the 4-byte rules and the FIRST/FINAL order.
// TRLC-LINKS: REQ-TC-093
pub fn walk(bytes: &[u8]) -> Result<Vec<RomBlock>, String> {
    let mut blocks = Vec::new();
    let mut p = 0;
    while p < bytes.len() {
        let hb: &[u8; 16] = bytes
            .get(p..p + 16)
            .and_then(|s| s.try_into().ok())
            .ok_or_else(|| format!("truncated header at byte {p}"))?;
        let header = Header::from_bytes(hb);
        check(&header, p, blocks.is_empty())?;
        let n = header.payload_len();
        let payload = bytes
            .get(p + 16..p + 16 + n)
            .ok_or_else(|| format!("truncated payload at byte {p}"))?
            .to_vec();
        p += 16 + n;
        blocks.push(RomBlock { header, payload });
        if header.has(BFLAG_FINAL) {
            break;
        }
    }
    match blocks.last() {
        Some(b) if b.header.has(BFLAG_FINAL) => Ok(blocks),
        _ => Err("no BFLAG_FINAL block".into()),
    }
}

// TRLC-LINKS: REQ-TC-093
fn check(h: &Header, at: usize, first: bool) -> Result<(), String> {
    let e = |m: &str| Err(format!("block at byte {at}: {m}"));
    if h.code >> 24 != HDRSIGN_CORE0 {
        return e("HDRSIGN is not 0xAD (core 0)");
    }
    if !h.checksum_ok() {
        return e("HDRCHK does not match");
    }
    if !h.target.is_multiple_of(4) || !h.count.is_multiple_of(4) {
        return e("target and byte count must be divisible by 4 (HWR 40-39)");
    }
    if first != h.has(BFLAG_FIRST) {
        return e("BFLAG_FIRST only on the first block");
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-093
/// The bytes one block writes: (byte address, value).
fn block_bytes(b: &RomBlock) -> Vec<(u32, u8)> {
    let h = b.header;
    let fill = h.arg.to_le_bytes();
    (0..h.count)
        .map(|k| {
            let v = if h.has(BFLAG_FILL) {
                fill[k as usize % 4]
            } else {
                b.payload[k as usize]
            };
            (h.target + k, v)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-093
/// The memory image a stream loads: byte address -> value (fill blocks included).
pub fn loaded(blocks: &[RomBlock]) -> BTreeMap<u32, u8> {
    let real = blocks.iter().filter(|b| !b.header.has(BFLAG_IGNORE));
    real.flat_map(block_bytes).collect()
}

// TRLC-LINKS: REQ-TC-093
/// A byte count or offset within a boot image (the byte address space is 32 bits).
fn len32(n: usize) -> u32 {
    u32::try_from(n).expect("boot image beyond the 32-bit byte address space")
}

#[cfg(test)]
mod tests;
