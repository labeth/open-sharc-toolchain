// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! `sharc-size`: memory use of an executable per memory block and region, so firmware authors
//! see their budget. Sizes are counted in 16-bit physical units (a 48-bit instruction is 3, a
//! normal word 2, data sheet table 3) and shown in KiB; sections also in their own words.

use sharc_ld::memory::MemoryMap;
use sharc_obj::*;
use std::fmt::Write as _;

// TRLC-LINKS: REQ-TC-040
/// Physical 16-bit units occupied by a section in a memory, if it lies there.
fn units_in(m: &sharc_ld::memory::Memory, s: &Section) -> Option<(u64, u64)> {
    let u0 = m.to_unit(s.width, s.addr)?;
    let u1 = u0 + s.size as u64 * s.width.units() as u64;
    (u0 >= m.ustart() && u1 <= m.uend()).then_some((u0, u1))
}

// TRLC-LINKS: REQ-TC-040
fn kib(units: u64) -> String {
    format!("{:.1}", units as f64 * 2.0 / 1024.0)
}

// TRLC-LINKS: REQ-TC-040
/// The words of a section's load image (packed into 32-bit words).
fn packed_words(s: &Section) -> u64 {
    (match s.width {
        Width::W48 | Width::W40 => s.size / 2 * 3,
        Width::W16 => s.size / 2,
        Width::W64 => s.size * 2,
        _ => s.size,
    }) as u64
}

// TRLC-LINKS: REQ-TC-040
/// The physical units an overlay's load image occupies in memory `m`, if it lies there.
fn load_image_in(m: &sharc_ld::memory::Memory, s: &Section) -> Option<(u64, u64)> {
    let l = s.lma?;
    let u0 = m.to_unit(Width::W32, l)?;
    (u0 >= m.ustart() && u0 < m.uend()).then(|| (u0, u0 + packed_words(s) * 2))
}

// TRLC-LINKS: REQ-TC-040
/// The size of the union of unit ranges.
fn union_size(mut iv: Vec<(u64, u64)>) -> u64 {
    iv.sort();
    let mut used = 0u64;
    let mut cur: Option<(u64, u64)> = None;
    for (a, b) in iv {
        match cur {
            Some((ca, cb)) if a <= cb => cur = Some((ca, cb.max(b))),
            Some((ca, cb)) => {
                used += cb - ca;
                cur = Some((a, b));
            }
            None => cur = Some((a, b)),
        }
    }
    used + cur.map_or(0, |(a, b)| b - a)
}

// TRLC-LINKS: REQ-TC-040
/// One row: name, size and use (units).
fn usage_row(out: &mut String, (indent, name): (&str, &str), (size, used): (u64, u64)) {
    let _ = writeln!(
        out,
        "{indent}{:<w$} {:>10} {:>10} {:>10} {:>5.1}%",
        name,
        kib(size),
        kib(used),
        kib(size - used.min(size)),
        used as f64 * 100.0 / size as f64,
        w = 10 - indent.len()
    );
}

// TRLC-LINKS: REQ-TC-040
/// A memory and its regions.
fn memory_rows(
    out: &mut String,
    (mem, m): (&MemoryMap, &sharc_ld::memory::Memory),
    alloc: &[&Section],
) {
    // union of occupied unit ranges (overlays share their run area)
    let mut iv: Vec<(u64, u64)> = alloc.iter().filter_map(|s| units_in(m, s)).collect();
    iv.extend(alloc.iter().filter_map(|s| load_image_in(m, s)));
    let used = union_size(iv);
    usage_row(out, ("", &m.name), (m.uend() - m.ustart(), used));
    let regions = mem
        .regions
        .iter()
        .filter(|r| mem.memories[r.memory].name == m.name);
    for r in regions {
        let ru: u64 = alloc
            .iter()
            .filter_map(|s| units_in(m, s))
            .map(|(a, b)| b.min(r.uend).saturating_sub(a.max(r.ustart)))
            .sum();
        usage_row(out, ("  ", &r.name), (r.uend - r.ustart, ru));
    }
}

// TRLC-LINKS: REQ-TC-040
/// A section's row: view, address, words, memory, overlay and zero fill.
fn section_row(out: &mut String, s: &Section, mem: &MemoryMap) {
    let where_ = mem
        .memories
        .iter()
        .find(|m| units_in(m, s).is_some())
        .map(|m| m.name.as_str())
        .unwrap_or("?");
    let ovl = s
        .lma
        .map(|l| format!("  overlay, load image {l:#x}"))
        .unwrap_or_default();
    let zero = if s.flags.nobits {
        "  (zero-filled)"
    } else {
        ""
    };
    let _ = writeln!(
        out,
        "{:<20} {:<5} {:>#10x} {:>9} {:<8}{zero}{ovl}",
        s.name,
        s.width.name(),
        s.addr,
        s.size,
        where_,
    );
}

// TRLC-LINKS: REQ-TC-040
pub fn size_report(exe: &Object, mem: &MemoryMap) -> String {
    let mut out = String::new();
    let alloc: Vec<&Section> = exe
        .sections
        .iter()
        .filter(|s| s.flags.alloc && s.size > 0)
        .collect();
    let _ = writeln!(
        out,
        "{:<10} {:>10} {:>10} {:>10} {:>6}",
        "memory", "size KiB", "used KiB", "free KiB", "use"
    );
    for m in &mem.memories {
        memory_rows(&mut out, (mem, m), &alloc);
    }
    let _ = writeln!(
        out,
        "\n{:<20} {:<5} {:>10} {:>9} {:<8}",
        "section", "view", "address", "words", "memory"
    );
    for s in &alloc {
        section_row(&mut out, s, mem);
    }
    out
}
