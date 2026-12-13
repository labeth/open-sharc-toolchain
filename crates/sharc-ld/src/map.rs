// ENGMODEL-OWNER-UNIT: FU-TC-LD
//! The text map file of a link (`-Map`; docs in the crate README and docs/architecture.md).
//!
//! Parts, in this order: the entry; `## Memory` (the memories of the memory file); `## Regions`
//! (each region's use and free 16-bit units); `## Blocks` (each memory's size, the units its
//! sections and overlay load images cover, the free units, and every free range with its
//! region); `## Sections` (output sections with their input sections); `## Symbols` (all
//! symbols by address); `## Section symbols` (each output section's symbols with their sizes).
//!
//! The text depends only on the link's inputs (their names, contents and order), the memory
//! description and the options: every list is in placement or input order or sorted by a key
//! that includes that order, so the same link writes the same bytes.

use super::*;
use std::fmt::Write as _;

/// A range [start, end) of 16-bit units of one memory.
type Span = (u64, u64);

/// What the map file describes.
pub(crate) struct MapFile<'a> {
    pub(crate) inputs: &'a [&'a Input],
    pub(crate) mem: &'a MemoryMap,
    pub(crate) outs: &'a [OutSec],
}

impl OutSec {
    // TRLC-LINKS: REQ-TC-370, REQ-TC-371
    /// The units the section and its overlay load image cover: (region, start, end).
    fn spans(&self) -> impl Iterator<Item = (usize, u64, u64)> {
        let end = self.ustart + u64::from(self.sec.size) * u64::from(self.sec.width.units());
        std::iter::once((self.region, self.ustart, end)).chain(self.load)
    }
}

// TRLC-LINKS: REQ-TC-371
/// Sorted, merged spans.
fn merged(mut spans: Vec<Span>) -> Vec<Span> {
    spans.sort_unstable();
    let mut out: Vec<Span> = Vec::new();
    for (s, e) in spans.into_iter().filter(|(s, e)| s < e) {
        match out.last_mut() {
            Some(last) if s <= last.1 => last.1 = last.1.max(e),
            _ => out.push((s, e)),
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-371
/// The units of `range` that no span of `covered` (sorted, merged) covers.
fn gaps(range: Span, covered: &[Span]) -> Vec<Span> {
    let mut out = Vec::new();
    let mut at = range.0;
    for &(s, e) in covered {
        if s > at {
            out.push((at, s.min(range.1)));
        }
        at = at.max(e);
    }
    if at < range.1 {
        out.push((at, range.1));
    }
    out.retain(|(s, e)| s < e);
    out
}

// TRLC-LINKS: REQ-TC-371
/// Units of `covered` inside `range`.
fn units_in(range: Span, covered: &[Span]) -> u64 {
    covered
        .iter()
        .map(|&(s, e)| e.min(range.1).saturating_sub(s.max(range.0)))
        .sum()
}

// TRLC-LINKS: REQ-TC-371
/// Whole words of `view` inside `span` of memory `m`: (first, last address, count).
fn whole_words(m: &memory::Memory, view: Width, span: Span) -> Option<(u32, u32, u64)> {
    let (vs, ve) = m.view_units(view);
    let span = (span.0.max(vs), span.1.min(ve));
    let first = m.align_unit(view, span.0, 1)?;
    let n = span.1.checked_sub(first)? / u64::from(view.units());
    let last = first + (n.checked_sub(1)?) * u64::from(view.units());
    Some((m.from_unit(view, first)?, m.from_unit(view, last)?, n))
}

impl MapFile<'_> {
    // ENGMODEL-LINKS: IF-TC-LINK-MAP, DO-TC-LINK-MAP
    // TRLC-LINKS: REQ-TC-370, REQ-TC-371, REQ-TC-372
    /// The text map file of a link (module docs).
    pub(crate) fn text(&self, exe: &Object) -> String {
        let mut m = String::new();
        let _ = writeln!(m, "# sharc-ld map");
        let _ = writeln!(m, "\nentry {:#07x}", exe.entry);
        self.memories(&mut m);
        self.regions(&mut m);
        self.blocks(&mut m);
        self.sections(&mut m);
        map_symbols(&mut m, exe);
        section_symbols(&mut m, exe);
        m
    }

    // TRLC-LINKS: REQ-TC-370
    /// `## Memory`: each memory of the memory file.
    fn memories(&self, m: &mut String) {
        let _ = writeln!(m, "\n## Memory\n");
        for x in &self.mem.memories {
            let _ = writeln!(
                m,
                "{:<8} {:<8} normal {:#09x} .. {:#09x}",
                x.name,
                if x.external { "external" } else { "internal" },
                x.start,
                x.end
            );
        }
    }

    // TRLC-LINKS: REQ-TC-370, REQ-TC-371
    /// The merged spans of memory `mi` that sections and load images cover.
    fn covered(&self, mi: usize) -> Vec<Span> {
        let spans = self
            .outs
            .iter()
            .flat_map(OutSec::spans)
            .filter(|&(r, _, _)| self.mem.regions[r].memory == mi)
            .map(|(_, s, e)| (s, e))
            .collect();
        merged(spans)
    }

    // TRLC-LINKS: REQ-TC-370, REQ-TC-371
    /// `## Regions`: each region with its use (up to the end of its last section or load
    /// image) and its free units (covered by none).
    fn regions(&self, m: &mut String) {
        let _ = writeln!(m, "\n## Regions (used / size in 16-bit units, free)\n");
        for r in &self.mem.regions {
            let covered = self.covered(r.memory);
            let range = (r.ustart, r.uend);
            let used = covered
                .iter()
                .filter(|&&(s, e)| s < range.1 && e > range.0)
                .map(|&(_, e)| e.min(range.1) - range.0)
                .max()
                .unwrap_or(0);
            let _ = writeln!(
                m,
                "{:<8} {:<8} {} {:#09x} .. {:#09x}  used {:>8} / {:>8}  free {:>8}",
                r.name,
                self.mem.memories[r.memory].name,
                r.view.name(),
                r.vstart,
                r.vend,
                used,
                r.uend - r.ustart,
                r.uend - r.ustart - units_in(range, &covered)
            );
        }
    }

    // TRLC-LINKS: REQ-TC-371
    /// `## Blocks`: each memory's size, used and free units with the free words of the
    /// 48-bit and the 32-bit view, then its free ranges.
    fn blocks(&self, m: &mut String) {
        let _ = writeln!(
            m,
            "\n## Blocks (16-bit units: 3 per 48-bit, 2 per 32-bit word; free = no section or load image)\n"
        );
        for (mi, x) in self.mem.memories.iter().enumerate() {
            let covered = self.covered(mi);
            let range = (x.ustart(), x.uend());
            let free = gaps(range, &covered);
            let words = |w: Width| -> u64 {
                free.iter()
                    .filter_map(|&g| whole_words(x, w, g))
                    .map(|(_, _, n)| n)
                    .sum()
            };
            let _ = writeln!(
                m,
                "{:<8} size {:>9} used {:>9} free {:>9}  = {} pm48 / {} nw32 words",
                x.name,
                range.1 - range.0,
                units_in(range, &covered),
                range.1 - range.0 - units_in(range, &covered),
                words(Width::W48),
                words(Width::W32)
            );
            for g in free {
                self.free_ranges(m, mi, g);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-371
    /// The free range `g` of memory `mi`, one line per region it crosses (and per part
    /// outside every region).
    fn free_ranges(&self, m: &mut String, mi: usize, g: Span) {
        let regions: Vec<&memory::Region> =
            self.mem.regions.iter().filter(|r| r.memory == mi).collect();
        let mut cuts: Vec<u64> = vec![g.0, g.1];
        for r in &regions {
            cuts.extend(
                [r.ustart, r.uend]
                    .into_iter()
                    .filter(|&c| g.0 < c && c < g.1),
            );
        }
        cuts.sort_unstable();
        cuts.dedup();
        for p in cuts.windows(2) {
            let region = regions.iter().find(|r| r.ustart <= p[0] && p[0] < r.uend);
            self.free_line(m, (mi, region.copied()), (p[0], p[1]));
        }
    }

    // TRLC-LINKS: REQ-TC-371
    /// One free range: its whole words in the region's view (normal words outside every
    /// region), its units and its region.
    fn free_line(&self, m: &mut String, (mi, region): (usize, Option<&memory::Region>), g: Span) {
        let view = region.map_or(Width::W32, |r| r.view);
        let words = whole_words(&self.mem.memories[mi], view, g);
        let range = match words {
            Some((a, b, _)) => format!("{a:#09x} .. {b:#09x}"),
            None => format!("{:<22}", "(no whole word)"),
        };
        let _ = writeln!(
            m,
            "    free {} {range} {:>9} units  {}",
            view.name(),
            g.1 - g.0,
            region.map_or("(outside regions)", |r| r.name.as_str())
        );
    }

    // TRLC-LINKS: REQ-TC-370
    /// `## Sections`: each output section, its overlay load image and its input sections.
    fn sections(&self, m: &mut String) {
        let _ = writeln!(m, "\n## Sections\n");
        for o in self.outs {
            let s = &o.sec;
            let _ = writeln!(
                m,
                "{:<16} {} {:#09x} .. {:#09x} {:>7} words {}{} region {}",
                s.name,
                s.width.name(),
                s.addr,
                s.addr + s.size.max(1) - 1,
                s.size,
                if s.flags.nobits { "nobits" } else { "progbits" },
                if s.flags.exec { " exec" } else { "" },
                self.mem.regions[o.region].name
            );
            if let Some(l) = s.lma {
                let _ = writeln!(m, "    overlay: load image at normal word {l:#09x}");
            }
            for &(i, j, a) in &o.inputs {
                let is = &self.inputs[i].obj.sections[j];
                let _ = writeln!(
                    m,
                    "    {:#09x} {:>7} {}({})",
                    a, is.size, self.inputs[i].name, is.name
                );
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-370
/// The section name of a symbol (`*ABS*`, `*UND*` for the others).
fn section_name<'a>(exe: &'a Object, s: &Symbol) -> &'a str {
    match s.section {
        SymSection::Sec(k) => exe.sections[k].name.as_str(),
        SymSection::Abs => "*ABS*",
        SymSection::Undef => "*UND*",
    }
}

// TRLC-LINKS: REQ-TC-370
/// The binding letter of a symbol: `l`ocal, `g`lobal, `w`eak.
fn bind_letter(s: &Symbol) -> char {
    match s.bind {
        Bind::Local => 'l',
        Bind::Global => 'g',
        Bind::Weak => 'w',
    }
}

// TRLC-LINKS: REQ-TC-370, REQ-TC-372
/// `## Symbols`: the executable's symbols by address (then name, then output order).
fn map_symbols(m: &mut String, exe: &Object) {
    let _ = writeln!(m, "\n## Symbols\n");
    let mut syms: Vec<&Symbol> = exe.symbols.iter().collect();
    syms.sort_by(|a, b| (a.value, &a.name).cmp(&(b.value, &b.name)));
    for s in syms {
        let (b, sec) = (bind_letter(s), section_name(exe, s));
        let _ = writeln!(m, "{:#09x} {} {:<12} {}", s.value, b, sec, s.name);
    }
}

// TRLC-LINKS: REQ-TC-371, REQ-TC-372
/// `## Section symbols`: per allocated output section its symbols by address with their size
/// in words: the declared size (`=`), or the words up to the next symbol or the section end
/// (`~`) when the symbol declares none.
fn section_symbols(m: &mut String, exe: &Object) {
    let _ = writeln!(
        m,
        "\n## Section symbols (address, words: = declared size, ~ up to the next symbol)\n"
    );
    for (k, sec) in exe.sections.iter().enumerate() {
        if !sec.flags.alloc {
            continue;
        }
        let _ = writeln!(m, "{} {} {:#09x}", sec.name, sec.width.name(), sec.addr);
        let mut syms: Vec<&Symbol> = exe
            .symbols
            .iter()
            .filter(|s| s.section == SymSection::Sec(k))
            .collect();
        syms.sort_by_key(|s| s.value);
        for (i, s) in syms.iter().enumerate() {
            let (size, how) = symbol_size(s, &syms[i + 1..], sec.addr + sec.size);
            let b = bind_letter(s);
            let _ = writeln!(m, "    {:#09x} {size:>7} {how} {b} {}", s.value, s.name);
        }
    }
}

// TRLC-LINKS: REQ-TC-371
/// A symbol's size in words and how it is known: declared (`=`), or up to the first later
/// symbol at a higher address (`later`, sorted by address) or to `end` (`~`).
fn symbol_size(s: &Symbol, later: &[&Symbol], end: u32) -> (u32, char) {
    if s.size > 0 {
        return (s.size, '=');
    }
    let next = later
        .iter()
        .map(|x| x.value)
        .find(|&v| v > s.value)
        .unwrap_or(end);
    (next.saturating_sub(s.value), '~')
}
