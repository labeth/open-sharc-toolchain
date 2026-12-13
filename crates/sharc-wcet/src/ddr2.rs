// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Worst-case time of a core access to external DDR2 (ADSP-214xx Hardware Reference rev 1.1,
//! chapter 4 "External Port", DDR2 controller 4-45..4-100, registers A-42..A-53).
//!
//! Per access, in DDR2 clock cycles, assuming nothing about the open rows or the previous
//! access:
//!
//! - the bank's row may have to close: the row must have been open tRAS (DDR2CTL1, A-44)
//!   before the precharge, which takes tRP (+1 clock for 8-bank parts, table A-18),
//! - the new row opens: tRCD,
//! - a read waits a write-to-read turnaround tWTR, then CAS latency CL plus additive latency
//!   AL (DDR2CTL2/3, A-46..A-49) and the burst/controller pipeline: 7 clocks for a data read,
//!   8 for an instruction fetch (calibration of HWR tables 4-32..4-37, the same constants
//!   the simulator's external port model uses), a posted write 1 clock,
//! - other masters of the external port (the external-port DMA) are not charged per access:
//!   each DMA word can delay the core by at most one access and close at most the two rows
//!   the core's streams have open; the preset check charges [`Ddr2::dma_word_cost`] per DMA
//!   word of the period (`ddr2dma =`), `dma_ahead` per access only if set.
//!
//! Open rows (sequential streams, `timing.rs`): inside a loop whose only external access is
//! one load or store stepping by a constant stride, the row stays open between accesses
//! except at a row boundary (rows have at least 256 16-bit columns, DDR2CTL0 A-42), after a
//! refresh (charged with the refresh) and after a DMA access (charged per DMA word): such an
//! access costs a row hit, plus one row opening per loop entry and per row crossed.
//!
//! Two-word accesses (SIMD pairs, long words; HWR 4-122..4-124): one request reads N and N + 1,
//! the explicit word first. Each word is charged as an access of its own, except that in a
//! stream a pair at an even offset in its bank reads N + 1 from N's BL = 4 burst (table 4-23):
//! one DDR2 clock ([`Ddr2::access_words`], `streams.rs`).
//!
//! Read optimisation (DDR2CTL0 DDR2OPT, DDR2MODIFY; HWR 4-99..4-101, 4-150..4-152), the
//! simulator's rule (open-sharc-sim adsp2146x `ddr2_cost`): a read issued in the
//! instruction right after the previous read's data returned, with no other DDR2 access in
//! between and in the same row, takes one DDR2 clock when the controller predicted it (the
//! previous address + DDR2MODIFY); a read it did not predict takes one clock more than without
//! the optimisation (Listing 4-10), an interrupted one half a clock more. With DDR2OPT on every
//! read here is charged that clock more, and only the back-to-back streams of `timing.rs` take
//! the one-clock credit: an innermost hardware loop whose every instruction reads DDR2 once,
//! through one index register stepping by DDR2MODIFY, with no stall of its own. A refresh or
//! an external-port DMA word in between makes the next read a full one: with DDR2OPT on,
//! [`Ddr2::dma_word_cost`] includes it, and a stream's loop pays it for every refresh that can
//! fall into one of its runs.
//!
//! Banks (DDR2CTL0 DDR2BANK, DDR2CAW, DDR2ADDRMODE; HWR 4-92, 4-93): with page interleaving
//! consecutive pages go to consecutive internal banks, and each bank keeps its own row open.
//! Streams of one loop that step together and are a known distance apart, that distance
//! between one and (banks - 1) pages modulo a bank cycle, never meet in one bank: each keeps
//! its row open as a lone stream would (`timing.rs`).
//!
//! Refresh (DDR2RRC, A-52): an auto-refresh is issued every RDIV DDR2 clocks and holds the
//! device for tRFC. It is not charged per access but per refresh interval that can elapse
//! during the analysed code: at most `ceil(T / (RDIV clocks)) + 1` refreshes delay a run of
//! length T, each by at most tRFC (+ tRP to close the rows first).

/// DDR2 controller timing (in DDR2 clock cycles) and the clock ratio.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ddr2 {
    /// CCLK cycles per DDR2 clock (HWR: PMCTL DDR2CKR, CCLK/2, /3 or /4).
    pub ratio: u64,
    pub tras: u64,
    pub trp: u64,
    pub trcd: u64,
    pub twtr: u64,
    pub cl: u64,
    pub al: u64,
    pub trfc: u64,
    pub rdiv: u64,
    /// External DMA accesses the core may wait behind.
    pub dma_ahead: u64,
    /// DDR2CTL0 DDR2OPT: the read optimisation may be on (its penalty is charged).
    pub opt: bool,
    /// DDR2MODIFY when the optimisation is known to be on with it (0: no prediction credit).
    pub modify: u64,
    /// Page interleaving geometry (DDR2ADDRMODE 0): words per page and internal banks;
    /// `None` when not known (no bank-aware credit).
    pub pages: Option<(u64, u64)>,
}

/// The DDR2 controller registers the timing derives from.
#[derive(Clone, Copy, Debug)]
pub struct Ddr2Regs {
    pub ctl0: u32,
    pub ctl1: u32,
    pub ctl2: u32,
    pub ctl3: u32,
    pub rrc: u32,
}

impl Ddr2 {
    // TRLC-LINKS: REQ-TC-110
    /// From the controller registers: DDR2CTL0 (bank count), DDR2CTL1 (tRAS, tRP, tWTR,
    /// tRCD), DDR2CTL2 (CL), DDR2CTL3 (AL), DDR2RRC (RDIV, tRFC). Field positions per HWR
    /// figures A-18..A-23 (A-42..A-53).
    pub fn from_regs(regs: Ddr2Regs, ratio: u64) -> Ddr2 {
        let Ddr2Regs {
            ctl0,
            ctl1,
            ctl2,
            ctl3,
            rrc,
        } = regs;
        let eight = (ctl0 >> 2) & 3 != 1;
        let opt = ctl0 >> 27 & 1 != 0;
        // DDR2CAW (bits 5-7): 256 << n 16-bit columns per row, two per word; DDR2ADDRMODE
        // (bit 14) 0: page interleaving
        let page_words = (256u64 << ((ctl0 >> 5) & 7).min(4)) / 2;
        let pages = (ctl0 >> 14 & 1 == 0).then_some((page_words, if eight { 8 } else { 4 }));
        Ddr2 {
            ratio,
            tras: (ctl1 & 0x1F) as u64,
            trp: ((ctl1 >> 5) & 0xF) as u64 + eight as u64,
            twtr: ((ctl1 >> 9) & 7) as u64,
            trcd: ((ctl1 >> 12) & 0xF) as u64,
            cl: ((ctl2 >> 4) & 7) as u64,
            al: ((ctl3 >> 3) & 7) as u64,
            rdiv: (rrc & 0x3FFF) as u64,
            trfc: ((rrc >> 21) & 0xFF) as u64,
            dma_ahead: 0,
            opt,
            modify: if opt { (ctl0 >> 28) as u64 } else { 0 },
            pages,
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-112
    /// The read optimisation on with DDR2MODIFY `m` (`ddr2opt = M` annotation: the image sets
    /// it before the analysed code runs).
    pub fn with_opt(mut self, m: u64) -> Ddr2 {
        self.opt = true;
        self.modify = m;
        self
    }

    // TRLC-LINKS: REQ-TC-110
    /// A reference board (DDR2CTL0 0x18018, DDR2RRC 0x60C,
    /// the other registers at their reset values, HWR table A-17..A-23) at CCLK/2. Its
    /// RRC has no tRFC field: the reset value's tRFC (20 clocks) is used, never less.
    pub fn engine_board() -> Ddr2 {
        let regs = Ddr2Regs {
            ctl0: 0x0001_8018,
            ctl1: 0x9452_3466,
            ctl2: 0x0000_0422,
            ctl3: 0x0000_4780,
            rrc: 0x060C,
        };
        let mut d = Ddr2::from_regs(regs, 2);
        d.trfc = d.trfc.max(20);
        d
    }

    // TRLC-LINKS: REQ-TC-110
    /// Every timing field at its largest encodable value, the slowest clock ratio: a bound
    /// for any controller set-up.
    pub fn any_setup() -> Ddr2 {
        Ddr2 {
            ratio: 4,
            tras: 31,
            trp: 16,
            trcd: 15,
            twtr: 7,
            cl: 7,
            al: 7,
            trfc: 255,
            rdiv: 1,
            dma_ahead: 0,
            opt: true,
            modify: 0,
            pages: None,
        }
    }

    // TRLC-LINKS: REQ-TC-110
    fn row(&self) -> u64 {
        self.tras + self.trp + self.trcd
    }
    // TRLC-LINKS: REQ-TC-110
    /// DDR2 clocks of one core read, without refresh.
    pub fn read_clk(&self) -> u64 {
        self.row() + self.twtr + self.cl + self.al + 7 + self.opt as u64
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn write_clk(&self) -> u64 {
        self.row() + 1
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn fetch_clk(&self) -> u64 {
        self.row() + self.twtr + self.cl + self.al + 8
    }
    // TRLC-LINKS: REQ-TC-110
    fn core(&self, clk: u64) -> u64 {
        // the access itself plus the accesses ahead of it, each at most as long as a read
        (clk + self.dma_ahead * self.read_clk().max(self.fetch_clk())) * self.ratio
    }
    // TRLC-LINKS: REQ-TC-110
    /// Extra core cycles (beyond the instruction's cycle) of a data read / write / fetch.
    pub fn read(&self) -> u64 {
        self.core(self.read_clk())
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn write(&self) -> u64 {
        self.core(self.write_clk())
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn fetch(&self) -> u64 {
        self.core(self.fetch_clk())
    }
    // TRLC-LINKS: REQ-TC-110
    /// Core cycles one refresh can delay the core: tRFC (+ tRP to close the rows first), and
    /// the row it closed must be opened again by the next access.
    pub fn refresh_cost(&self) -> u64 {
        (self.trfc + self.trp + self.row()) * self.ratio
    }
    // TRLC-LINKS: REQ-TC-110
    /// With DDR2OPT on, what breaking a back-to-back stream costs its next read: a row-hit
    /// read instead of one clock.
    pub fn b2b_break_clk(&self) -> u64 {
        if self.opt {
            self.twtr + self.cl + self.al + 7 + 1
        } else {
            0
        }
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-113
    /// What one interrupt arrival can add to the interrupted code's DDR2 reads: a
    /// back-to-back stream it breaks (DDR2OPT on; handlers do not access DDR2).
    pub fn isr_break(&self) -> u64 {
        self.b2b_break_clk() * self.ratio
    }
    // TRLC-LINKS: REQ-TC-110
    /// Extra core cycles of one data access: in a stream (`streams.rs`) or not.
    pub fn access(&self, stream: Option<crate::streams::Charge>, write: bool) -> u64 {
        use crate::streams::Charge;
        match (stream, write) {
            (Some(_), true) => self.write_hit(),
            (Some(Charge::B2b), false) => self.read_b2b(),
            (Some(Charge::Hit | Charge::Burst), false) => self.read_hit(),
            (None, true) => self.write(),
            (None, false) => self.read(),
        }
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-117
    /// Extra core cycles of a data access of `words` words: one, or two for a SIMD pair or a
    /// long word (N then N + 1, issued right after each other; HWR 4-122..4-124). The second
    /// word costs what the first does, except the second word of a read in the first one's
    /// burst ([`crate::streams::Charge::Burst`]): one DDR2 clock.
    pub fn access_words(
        &self,
        stream: Option<crate::streams::Charge>,
        write: bool,
        words: u64,
    ) -> u64 {
        let first = self.access(stream, write);
        match (stream, write) {
            (Some(crate::streams::Charge::Burst), false) if words > 1 => {
                first + (words - 1) * self.read_burst()
            }
            _ => first * words,
        }
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-117
    /// Extra core cycles of the second word of a two-word read at an even offset in its bank:
    /// the same BL = 4 burst of the x16 part (one read command, HWR table 4-23), one DDR2 clock.
    pub fn read_burst(&self) -> u64 {
        self.ratio
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-117
    /// What a refresh between the two words of a burst read adds: the second word becomes a
    /// read of its own (the row reopening is in [`Ddr2::refresh_cost`]).
    pub fn burst_break(&self) -> u64 {
        self.read_hit() - self.read_burst()
    }
    // TRLC-LINKS: REQ-TC-110
    /// Extra core cycles of a predicted back-to-back read (one DDR2 clock).
    pub fn read_b2b(&self) -> u64 {
        self.ratio
    }
    // TRLC-LINKS: REQ-TC-110
    /// Extra core cycles of a row hit (open row, any column): read CAS latency and burst,
    /// posted write one clock.
    pub fn read_hit(&self) -> u64 {
        (self.twtr + self.cl + self.al + 7 + self.opt as u64) * self.ratio
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn write_hit(&self) -> u64 {
        self.ratio
    }
    // TRLC-LINKS: REQ-TC-110
    /// Core cycles to open a row (close the open one first).
    pub fn row_open(&self) -> u64 {
        self.row() * self.ratio
    }
    /// 16-bit columns per row: the smallest DDR2CTL0 setting (A-42), safe for any part.
    pub const ROW_UNITS: u64 = 256;
    // TRLC-LINKS: REQ-TC-110, REQ-TC-113
    /// Core cycles one external-port DMA word can cost the core: one access ahead of it on the
    /// port, and two row openings (the DMA's row closes one the core had open, twice per
    /// stream pair at most).
    pub fn dma_word_cost(&self) -> u64 {
        (self.read_clk().max(self.fetch_clk()) + 2 * self.row() + self.b2b_break_clk()) * self.ratio
    }
    // TRLC-LINKS: REQ-TC-110
    /// Refreshes that can start during `cycles` core cycles.
    pub fn refreshes_in(&self, cycles: u64) -> u64 {
        let per = (self.rdiv * self.ratio).max(1);
        cycles.div_ceil(per) + 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn board_values() {
        let d = Ddr2::engine_board();
        assert_eq!(
            (d.tras, d.trp, d.trcd, d.twtr, d.cl, d.al),
            (6, 4, 3, 2, 2, 0)
        );
        assert_eq!(d.rdiv, 0x60C);
        assert!(d.read() > d.write());
        assert_eq!(d.refreshes_in(0), 1);
    }

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn board_geometry() {
        // DDR2CTL0 0x18018: 8 banks, pages of 128 words, page interleaving, no DDR2OPT
        let d = Ddr2::engine_board();
        assert_eq!((d.pages, d.opt), (Some((128, 8)), false));
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-112
    #[test]
    fn read_optimisation() {
        let d = Ddr2::engine_board();
        let o = d.with_opt(1);
        // a read it did not predict: one clock more; a predicted one: one clock
        assert_eq!(o.read(), d.read() + d.ratio);
        assert_eq!(o.read_hit(), d.read_hit() + d.ratio);
        assert_eq!(o.read_b2b(), d.ratio);
        let breaks = (d.isr_break(), o.isr_break());
        // what breaks a run costs a row-hit read, only with DDR2OPT on
        assert_eq!(breaks, (0, o.read_hit()));
        // (the access ahead is the longer of a read and a fetch: a fetch either way here)
        assert_eq!(o.dma_word_cost(), d.dma_word_cost() + o.read_hit());
        // from the register: DDR2OPT (bit 27) and DDR2MODIFY (bits 28-31)
        let regs = Ddr2Regs {
            ctl0: 0x1801_8018,
            ctl1: 0x9452_3466,
            ctl2: 0x422,
            ctl3: 0x4780,
            rrc: 0x60C,
        };
        let r = Ddr2::from_regs(regs, 2);
        assert!(r.opt && r.modify == 1);
    }
}
