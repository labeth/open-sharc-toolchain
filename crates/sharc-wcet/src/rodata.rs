// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Read-only initialised data as known constants: a single-word DM load from one word of a
//! section the toolchain marks read-only reads that section's initial word.
//!
//! The compiler's constant pools (`F.cpool`, sharc-cc `cpool.rs`) and C `const` objects go to
//! `.rodata`, which the assembler gives no write flag; the linker merges input sections into an
//! output section and ORs their write flags (sharc-ld `link.rs` `merged_attrs`), so an output
//! section without the write flag holds only read-only input sections. A section counts when
//! the executable says: allocated, not writable, not code, not program memory, 32-bit words,
//! contents in the file, loaded where it runs (no overlay load address) and overlapping no
//! other allocated section (an overlay sharing its run addresses could replace the words).
//!
//! A load uses the word only when its address is exactly one word of such a section (a single
//! absolute address, or a single offset from a data section's start) and it is a plain DM
//! access of one word: no `(LW)`, no long-word space address, no PM access. The assumption
//! (no store, DMA or loader writes those words) is printed with each result that used one.

use std::cell::RefCell;
use std::collections::BTreeSet;

/// One read-only section: name, first word address and its initial words.
#[derive(Clone, Debug)]
pub struct RoSection {
    pub name: String,
    pub start: u32,
    pub words: Vec<u32>,
}

impl RoSection {
    // TRLC-LINKS: REQ-TC-115
    /// The section if its flags and form make it read-only data (module comment).
    pub fn of(s: &sharc_obj::Section) -> Option<RoSection> {
        (read_only(s.flags) && plain_words(s)).then(|| RoSection {
            name: s.name.clone(),
            start: s.addr,
            words: s.data.iter().map(|w| *w as u32).collect(),
        })
    }

    // TRLC-LINKS: REQ-TC-115
    /// One past the last word.
    fn end(&self) -> u64 {
        self.start as u64 + self.words.len() as u64
    }

    // TRLC-LINKS: REQ-TC-115
    /// Whether the section shares a word with the allocated range `[start, end)`.
    fn overlaps(&self, (start, end): (u32, u32)) -> bool {
        (start as u64) < self.end() && (end as u64) > self.start as u64
    }
}

// TRLC-LINKS: REQ-TC-115
/// Allocated data that nothing may write: no write flag, not code, not program memory, with
/// contents in the file.
fn read_only(f: sharc_obj::SecFlags) -> bool {
    let data = f.alloc && !f.exec && !f.pm;
    data && !f.write && !f.nobits
}

// TRLC-LINKS: REQ-TC-115
/// 32-bit words loaded where they run (no overlay load address), all present.
fn plain_words(s: &sharc_obj::Section) -> bool {
    let w32 = s.width == sharc_obj::Width::W32 && s.lma.is_none();
    w32 && s.size > 0 && s.data.len() == s.size as usize
}

// TRLC-LINKS: REQ-TC-115
/// The read-only sections of `ro` that share no word with another allocated section of
/// `placed` (`[start, end)` ranges of all allocated sections, `ro` included once each).
pub fn alone(ro: Vec<RoSection>, placed: &[(u32, u32)]) -> Vec<RoSection> {
    ro.into_iter()
        .filter(|r| {
            let own = (r.start, r.end() as u32);
            placed.iter().filter(|p| r.overlaps(**p)).all(|p| *p == own)
                && placed.iter().filter(|p| **p == own).count() == 1
        })
        .collect()
}

/// The read-only words an analysis may read, and the sections it read (for the report).
#[derive(Debug, Default)]
pub struct RoWords {
    secs: Vec<RoSection>,
    used: RefCell<BTreeSet<usize>>,
}

impl Clone for RoWords {
    // TRLC-LINKS: REQ-TC-115
    fn clone(&self) -> Self {
        RoWords {
            secs: self.secs.clone(),
            used: RefCell::new(self.used.borrow().clone()),
        }
    }
}

impl RoWords {
    // TRLC-LINKS: REQ-TC-115
    pub fn new(secs: Vec<RoSection>) -> RoWords {
        RoWords {
            secs,
            used: RefCell::default(),
        }
    }

    // TRLC-LINKS: REQ-TC-115
    /// The initial word at absolute word address `a`, if `a` is a word of a read-only section.
    pub fn word(&self, a: i64) -> Option<u32> {
        let k = self
            .secs
            .iter()
            .position(|s| a >= s.start as i64 && (a as u64) < s.end())?;
        let s = &self.secs[k];
        self.used.borrow_mut().insert(k);
        Some(s.words[(a - s.start as i64) as usize])
    }

    // TRLC-LINKS: REQ-TC-115, REQ-TC-112
    /// The assumption line for the report, if a load used a read-only word.
    pub fn assumption(&self) -> Option<String> {
        let used = self.used.borrow();
        if used.is_empty() {
            return None;
        }
        let names: Vec<String> = used
            .iter()
            .map(|&k| {
                let s = &self.secs[k];
                format!("{} {:#x}..{:#x}", s.name, s.start, s.end())
            })
            .collect();
        Some(format!(
            "read-only data keeps its initial words (loads from it are constants): {}",
            names.join(", ")
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sharc_obj::{SecFlags, Section, Width};

    fn sec(flags: SecFlags, data: &[u64]) -> Section {
        let mut s = Section::new(".rodata", Width::W32, flags);
        s.addr = 0xB_2000;
        s.data = data.to_vec();
        s.size = data.len() as u32;
        s
    }

    const RO: SecFlags = SecFlags {
        alloc: true,
        write: false,
        exec: false,
        pm: false,
        nobits: false,
    };

    // TRLC-LINKS: REQ-TC-115
    #[test]
    fn only_plain_read_only_sections_count() {
        assert!(RoSection::of(&sec(RO, &[1, 2])).is_some());
        let w = SecFlags { write: true, ..RO };
        assert!(RoSection::of(&sec(w, &[1, 2])).is_none());
        let pm = SecFlags { pm: true, ..RO };
        assert!(RoSection::of(&sec(pm, &[1, 2])).is_none());
        let mut ov = sec(RO, &[1, 2]);
        ov.lma = Some(0x20_0000);
        assert!(RoSection::of(&ov).is_none());
        let mut wide = sec(RO, &[1, 2]);
        wide.width = Width::W48;
        assert!(RoSection::of(&wide).is_none());
        let unalloc = SecFlags { alloc: false, ..RO };
        assert!(RoSection::of(&sec(unalloc, &[1])).is_none());
    }

    // TRLC-LINKS: REQ-TC-115
    #[test]
    fn only_words_inside_are_constants() {
        let r = RoSection::of(&sec(RO, &[7, 0x20])).unwrap();
        let ro = RoWords::new(alone(vec![r], &[(0xB_2000, 0xB_2002), (0, 9)]));
        assert_eq!(ro.assumption(), None);
        assert_eq!(ro.word(0xB_2001), Some(0x20));
        assert_eq!(ro.word(0xB_2002), None);
        assert_eq!(ro.word(0xB_1FFF), None);
        let line = ro.assumption().unwrap();
        assert!(line.contains(".rodata 0xb2000..0xb2002"), "{line}");
    }

    // TRLC-LINKS: REQ-TC-115
    #[test]
    fn overlapped_sections_are_not_constant() {
        // another section on the same words (an overlay) or a duplicate
        let r = RoSection::of(&sec(RO, &[7, 0x20])).unwrap();
        let ov = [(0xB_2000, 0xB_2002), (0xB_2001, 0xB_2003)];
        assert!(alone(vec![r.clone()], &ov).is_empty());
        let dup = [(0xB_2000, 0xB_2002), (0xB_2000, 0xB_2002)];
        assert!(alone(vec![r], &dup).is_empty());
    }
}
