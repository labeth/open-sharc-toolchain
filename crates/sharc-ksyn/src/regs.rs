// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The data register file of a modulo schedule (docs/design/ksyn.md 5.2).
//!
//! A value written by the instruction at time `w` and last read at time `e` holds its
//! register over the times `w+1 ..= e` (all parts of an instruction read before any part
//! writes, PGR 3-34), and so over the same times shifted by every multiple of II. An open
//! value (uses still to place) may grow up to its cap: the first time another value's copy
//! claims the register. At most one value per register is open.

/// One value's hold on a register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hold {
    /// Value instance it belongs to.
    pub vi: usize,
    pub w: i32,
    /// Last read so far (`w` while unread).
    pub e: i32,
    pub open: bool,
    /// Latest time an open hold may grow to.
    pub cap: i32,
}

/// A read of a register by value instance `vi` at time `t`; `close`: its last one.
#[derive(Clone, Copy, Debug)]
pub struct Read {
    pub vi: usize,
    pub t: i32,
    pub close: bool,
}

/// The register file state of one attempt.
#[derive(Clone, Debug)]
pub struct Regs {
    ii: i32,
    held: [Vec<Hold>; 16],
    /// Registers no value may take (pins).
    pub fixed: u16,
}

// TRLC-LINKS: REQ-TC-781
/// Whether the times `a+1..=b` and `c+1..=d` meet, shifted by any multiple of `ii`.
fn meets((a, b): (i32, i32), (c, d): (i32, i32), ii: i32) -> bool {
    (-3..=3).any(|k| {
        let s = k * ii;
        a.max(c + s) < b.min(d + s)
    })
}

impl Regs {
    // TRLC-LINKS: REQ-TC-781
    pub fn new(ii: i32, fixed: u16) -> Regs {
        Regs {
            ii,
            held: Default::default(),
            fixed,
        }
    }
    // TRLC-LINKS: REQ-TC-781
    /// The holds of register `r`.
    pub fn holds(&self, r: u8) -> &[Hold] {
        &self.held[r as usize]
    }
    // TRLC-LINKS: REQ-TC-781
    /// The latest end a new value written at `w` may have in `r` (`None`: `r` is taken at
    /// `w + 1`, or `open` is asked and `r` already has an open value).
    pub fn cap(&self, r: u8, w: i32, open: bool) -> Option<i32> {
        if self.fixed >> r & 1 != 0 {
            return None;
        }
        let hs = &self.held[r as usize];
        if open && hs.iter().any(|h| h.open && h.w >= w) {
            return None;
        }
        hs.iter().try_fold(w + self.ii, |cap, h| {
            let free = !meets((w, w + 1), (h.w, self.reach(h, w)), self.ii);
            free.then(|| cap.min(next_start(h.w, w, self.ii)))
        })
    }
    // TRLC-LINKS: REQ-TC-781
    /// The latest time hold `h` may occupy as seen by a value written at `w`: its cap if it
    /// is open and written no later, else its last read.
    fn reach(&self, h: &Hold, w: i32) -> i32 {
        if h.open && h.w <= w {
            h.cap
        } else {
            h.e
        }
    }
    // TRLC-LINKS: REQ-TC-781
    /// Whether a closed hold `(w, e]` fits in `r`: it meets no hold's reads so far, and no
    /// open hold's room to grow in the same iteration (an open hold it precedes by a full
    /// iteration gets a lower cap from [`Regs::take`] instead).
    pub fn fits(&self, r: u8, w: i32, e: i32) -> bool {
        if self.fixed >> r & 1 != 0 {
            return false;
        }
        self.held[r as usize].iter().all(|h| {
            let hi = if h.open { h.e.max(h.w + 1) } else { h.e };
            let clash = meets((w, e), (h.w, hi), self.ii);
            let grow = h.open && w.max(h.w) < e.min(h.cap);
            let cut = h.open && next_start(w, h.w, self.ii) < h.e;
            !clash && !grow && !cut
        })
    }

    // TRLC-LINKS: REQ-TC-781
    /// Record a hold; an open hold of `r` gets its cap lowered below the new hold's copies.
    pub fn take(&mut self, r: u8, h: Hold) {
        let ii = self.ii;
        for o in self.held[r as usize].iter_mut().filter(|o| o.open) {
            o.cap = o.cap.min(next_start(h.w, o.w, ii));
        }
        self.held[r as usize].push(h);
    }
    // TRLC-LINKS: REQ-TC-781
    /// Extend the reading instance's hold in `r` to the read's time and close it if asked.
    pub fn read(&mut self, r: u8, rd: Read) {
        if let Some(h) = self.held[r as usize].iter_mut().find(|h| h.vi == rd.vi) {
            h.e = h.e.max(rd.t);
            h.open &= !rd.close;
        }
    }
    // TRLC-LINKS: REQ-TC-781
    /// The hold of value instance `vi` in `r`.
    pub fn hold(&self, r: u8, vi: usize) -> Option<Hold> {
        self.held[r as usize].iter().find(|h| h.vi == vi).copied()
    }
}

// TRLC-LINKS: REQ-TC-781
/// The first time after `after` at which a copy of a hold written at `w` is written again
/// (a value that ends there may still be read then: reads come before writes).
fn next_start(w: i32, after: i32, ii: i32) -> i32 {
    w + ((after - w).div_euclid(ii) + 1) * ii
}
