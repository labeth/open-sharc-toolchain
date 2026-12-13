// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Preset check: per DSP, the bounds of the graph's blocks, the engine's per-node and
//! per-block overhead, the interrupts and the DMA block conflicts must fit one audio block
//! period with the required margin.
//!
//! ```text
//! period = 300000            # core cycles per audio block (450 MHz, 32 samples at 48 kHz)
//! margin = 10                # percent of the period that must stay free
//! dsp 1 = engine node*4 gate drive amp cab
//! dsp 2 = engine node*2 delay reverb
//! isr = audio*1 spi*8        # interrupt entries and their arrivals per period (all DSPs)
//! dma = 4096                 # DMA words into internal memory per period (PGR 7-20 rule 3)
//! ddr2dma = 128              # external-port DMA words to DDR2 per period (ddr2.rs)
//! ```
//!
//! Every name is an annotation entry (or a function symbol), bounded with `crate::analyze`;
//! `name*k` counts it k times. Each interrupt arrival costs its handler's bound, the entry
//! (5 cycles: PGR 4-29..4-33 latency, 1 more for IRQ pins), and the instruction-cache reload it
//! can cause in the interrupted code (32 entries, one cycle each: PGR 4-81). Each DMA word into
//! internal memory can delay one core access by one cycle (PGR 7-20 rule 3).

use crate::annot::{strip_comment, Annotations};
use crate::image::{parse_num, Image};
use crate::{analyze, Config};
use std::collections::BTreeMap;
use std::fmt::Write;

/// Result of a preset check.
#[derive(Clone, Debug)]
pub struct GraphReport {
    pub fits: bool,
    pub text: String,
}

/// Cycles one interrupt arrival adds besides its handler.
pub const ISR_ENTRY: u64 = 6;
pub const CACHE_RELOAD: u64 = 32;

// TRLC-LINKS: REQ-TC-113
/// What an interrupt arrival can add to the DDR2 reads it interrupts (the global `ddr2opt`
/// line holds for the interrupts charged here too).
fn isr_break(ann: &Annotations, cfg: &Config) -> u64 {
    ann.config(cfg).ddr2.isr_break()
}

// TRLC-LINKS: REQ-TC-113
fn items(s: &str) -> Result<Vec<(String, u64)>, String> {
    s.split_whitespace()
        .map(|w| match w.split_once('*') {
            Some((n, k)) => Ok((
                n.to_string(),
                parse_num(k)
                    .filter(|&k| k >= 0)
                    .ok_or(format!("bad count in {w}"))? as u64,
            )),
            None => Ok((w.to_string(), 1)),
        })
        .collect()
}

/// A preset: the period, the margin, the blocks per DSP, the interrupts and the DMA.
struct Preset {
    period: u64,
    margin: u64,
    dsps: BTreeMap<String, Vec<(String, u64)>>,
    isrs: Vec<(String, u64)>,
    dma: u64,
    ddr2dma: u64,
}

impl Preset {
    // TRLC-LINKS: REQ-TC-113
    /// One `key = value` line (line number `ln`).
    fn line(&mut self, (l, r): (&str, &str), ln: usize) -> Result<(), String> {
        let num = || {
            parse_num(r)
                .filter(|&v| v >= 0)
                .map(|v| v as u64)
                .ok_or(format!("graph line {}: bad number", ln + 1))
        };
        match l.split_whitespace().collect::<Vec<_>>().as_slice() {
            ["period"] => self.period = num()?,
            ["margin"] => self.margin = num()?,
            ["dma"] => self.dma = num()?,
            ["ddr2dma"] => self.ddr2dma = num()?,
            ["isr"] => self.isrs = items(r)?,
            ["dsp", n] => {
                self.dsps.insert(n.to_string(), items(r)?);
            }
            _ => return Err(format!("graph line {}: unknown key `{l}`", ln + 1)),
        }
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-113
fn parse_preset(g: &str) -> Result<Preset, String> {
    let mut p = Preset {
        period: 300_000,
        margin: 10,
        dsps: BTreeMap::new(),
        isrs: vec![],
        dma: 0,
        ddr2dma: 0,
    };
    for (ln, raw) in g.lines().enumerate() {
        let line = strip_comment(raw);
        if line.is_empty() {
            continue;
        }
        let (l, r) = line
            .split_once('=')
            .ok_or(format!("graph line {}: expected `key = value`", ln + 1))?;
        p.line((l.trim(), r.trim()), ln)?;
    }
    Ok(p)
}

/// The bounds of the graph's names (each analysed once) and the report text.
struct Bounds<'a> {
    im: &'a Image,
    ann: &'a Annotations,
    cfg: &'a Config,
    cache: BTreeMap<String, Option<u64>>,
    text: String,
}

impl Bounds<'_> {
    // TRLC-LINKS: REQ-TC-113
    fn bound(&mut self, n: &str) -> Result<Option<u64>, String> {
        if let Some(b) = self.cache.get(n) {
            return Ok(*b);
        }
        let r = analyze((self.im, self.ann), n, self.cfg)?;
        if r.wcet.is_none() {
            let _ = writeln!(self.text, "  {n}: UNBOUNDED");
            for u in &r.unbounded {
                let _ = writeln!(self.text, "    {u}");
            }
        }
        self.cache.insert(n.to_string(), r.wcet);
        Ok(r.wcet)
    }

    // TRLC-LINKS: REQ-TC-113
    /// The interrupts' cycles per period (None: one is unbounded).
    fn isr_total(&mut self, isrs: &[(String, u64)]) -> Result<Option<u64>, String> {
        let per = ISR_ENTRY + CACHE_RELOAD + isr_break(self.ann, self.cfg);
        let mut isr_total = Some(0u64);
        for (n, k) in isrs {
            let b = self.bound(n)?;
            isr_total = isr_total.zip(b).map(|(t, b)| t + k * (b + per));
        }
        Ok(isr_total)
    }

    // TRLC-LINKS: REQ-TC-113
    /// The report of one DSP; whether it fits.
    fn dsp(
        &mut self,
        (d, its): (&str, &[(String, u64)]),
        p: &Preset,
        isr_total: Option<u64>,
    ) -> Result<bool, String> {
        let _ = writeln!(self.text, "DSP {d}:");
        let mut total = Some(0u64);
        for (n, k) in its {
            let b = self.bound(n)?;
            let each = b.map_or("UNBOUNDED".to_string(), |b| format!("{b} cycles each"));
            let _ = writeln!(self.text, "  {n} x{k}: {each}");
            total = total.zip(b).map(|(t, b)| t + k * b);
        }
        let Some((t, i)) = total.zip(isr_total) else {
            let _ = writeln!(self.text, "  UNBOUNDED: no proof");
            return Ok(false);
        };
        Ok(self.verdict((t, i), p))
    }

    // TRLC-LINKS: REQ-TC-113
    /// Blocks `t` and interrupts `i` with the DMA against the limit.
    fn verdict(&mut self, (t, i): (u64, u64), p: &Preset) -> bool {
        let (period, margin, dma) = (p.period, p.margin, p.dma);
        let limit = period - period * margin / 100;
        let ext = p.ddr2dma * self.ann.config(self.cfg).ddr2.dma_word_cost();
        let all = t + i + dma + ext;
        let ok = all <= limit;
        let _ = writeln!(
            self.text,
            "  blocks {t} + interrupts {i} + DMA conflicts {dma} + external-port DMA {ext} = {all} of {period} ({:.1} %), limit {limit} ({margin} % margin): {}",
            100.0 * all as f64 / period as f64,
            if ok { "FITS" } else { "DOES NOT FIT" }
        );
        ok
    }
}

// TRLC-LINKS: REQ-TC-113
pub fn check(
    (im, ann): (&Image, &Annotations),
    g: &str,
    cfg: &Config,
) -> Result<GraphReport, String> {
    let p = parse_preset(g)?;
    let mut b = Bounds {
        im,
        ann,
        cfg,
        cache: BTreeMap::new(),
        text: String::new(),
    };
    let isr_total = b.isr_total(&p.isrs)?;
    let mut fits = true;
    for (d, its) in &p.dsps {
        fits &= b.dsp((d, its), &p, isr_total)?;
    }
    Ok(GraphReport { fits, text: b.text })
}
