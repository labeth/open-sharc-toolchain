// ENGMODEL-OWNER-UNIT: FU-TC-LD
//! The link proper, one method per phase (crate docs): global definitions, placement into
//! regions, overlays, linker-defined symbols, relocations, non-allocated sections and the
//! output object.

use super::*;

/// (input, section or symbol index)
type Ref = (usize, usize);
/// The non-allocated section in which the compiler lists the objects its long-word moves
/// address, one address a word ([`Linker::check_long_word`]).
pub const LW_SECTION: &str = ".sharc.lw";

/// A linker-defined symbol: name, value, output section (None: absolute).
type LinkerSym = (String, u32, Option<usize>);

pub(crate) struct Linker<'a> {
    inputs: &'a [&'a Input],
    mem: &'a MemoryMap,
    globals: HashMap<String, Ref>,
    placed: HashMap<Ref, Placed>,
    pub(crate) outs: Vec<OutSec>,
    cursor: Vec<u64>,
    /// (out index, load address, packed words)
    overlays: Vec<(usize, u32, u32)>,
    /// Linker-defined symbols in definition order, and by name.
    lsyms: Vec<LinkerSym>,
    lmap: HashMap<String, u32>,
    pub(crate) warnings: Vec<String>,
    /// SHARC+: end every code output section with [`BRANCH_PAD`] 48-bit NOPs.
    pub(crate) pad_branches: bool,
    /// SHARC+ code output sections (index in `outs`) that fill their region, so are not
    /// padded: code must follow them directly ([`Linker::check_unpadded`]).
    unpadded: Vec<usize>,
    /// The SYSCTL IMDW bits of the blocks with 40-bit data ([`Linker::check_wide_blocks`]);
    /// None in a link without such data.
    imdw: Option<u32>,
}

/// SHARC+: "After every branch there should be at least 12 48-bit valid instructions in the
/// code. This extra code should not cross a memory boundary" (PRM 4-13, restrictions related
/// to the branch predictor). The linker ends each code output section, and each overlay with
/// code, with twelve 48-bit NOPs (inside its region, so inside one memory block), so the last
/// branch of the code has them.
/// A section that fills its region (the IVT) is not padded; another code section must then
/// start right after it in the same memory.
pub(crate) const BRANCH_PAD: u32 = 12;

// TRLC-LINKS: REQ-TC-132
/// Appends the [`BRANCH_PAD`] 48-bit NOPs to code section `out` (ISA words, or VISA parcels:
/// a 48-bit NOP is three zero parcels, PGR 10-26 type 21).
/// Whether `out` ends at `end` (16-bit units) with room for the pad before `limit`; false
/// if it does not need one.
fn pad_after_branches(out: &mut Section, end: u64, limit: u64) -> bool {
    if !out.flags.exec || out.flags.nobits {
        return true;
    }
    let words = match out.width {
        Width::W48 => BRANCH_PAD,
        Width::W16 => 3 * BRANCH_PAD,
        _ => return true,
    };
    if end + (words * out.width.units()) as u64 > limit {
        return false;
    }
    for _ in 0..words {
        out.push(0);
    }
    true
}

/// A relocation site: input `i`'s section `s`, placed at `base` (an address, or the offset
/// in a merged non-allocated section).
struct Site<'s> {
    i: usize,
    s: &'s Section,
    base: usize,
}

// TRLC-LINKS: REQ-TC-020
/// Width, merged flags and alignment of the input sections merged into one output section.
fn merged_attrs(
    inputs: &[&Input],
    name: &str,
    members: &[Ref],
) -> Result<(Width, SecFlags, u32), LinkError> {
    let first = &inputs[members[0].0].obj.sections[members[0].1];
    let width = first.width;
    let mut flags = first.flags;
    flags.nobits = true;
    let mut align = 1;
    for &(i, j) in members {
        let s = &inputs[i].obj.sections[j];
        if s.width != width {
            return err(format!(
                "section {name}: width {} in {} differs from {}",
                s.width.name(),
                inputs[i].name,
                width.name()
            ));
        }
        flags.write |= s.flags.write;
        flags.exec |= s.flags.exec;
        flags.pm |= s.flags.pm;
        flags.nobits &= s.flags.nobits;
        align = align.max(s.align);
    }
    Ok((width, flags, align))
}

// TRLC-LINKS: REQ-TC-022
/// Words an overlay of `size` words of `width` takes packed into normal words.
fn packed_words(width: Width, size: u32) -> u32 {
    match width {
        Width::W48 | Width::W40 => size / 2 * 3,
        Width::W16 => size / 2,
        Width::W64 => size * 2,
        _ => size,
    }
}

// TRLC-LINKS: REQ-TC-020, REQ-TC-060
/// `__start_X`-style base name of an output section, if it is an identifier.
fn symbol_base(name: &str) -> Option<String> {
    let base = name.trim_start_matches('.').replace('.', "_");
    let ok = !base.is_empty() && base.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    ok.then_some(base)
}

/// The linker-defined absolute symbol with the SYSCTL IMDW bits of the blocks that hold
/// 40-bit data; the start-up code ORs it into SYSCTL (REQ-TC-1529). Defined only in a link
/// with such data.
pub const IMDW_SYMBOL: &str = "__sharc_imdw";
/// The start-up routine that sets those bits (libsharc-rt imdw.s): a link with 40-bit data
/// pulls it in from the lazy inputs and is an error without a definition of it.
pub const IMDW_INIT: &str = "__sharc_imdw_init";

/// Startup's additional normal-word BSS ranges, as (address, word count) pairs. The legacy
/// `.bss` range and its start/stop symbols keep their existing meaning for older startup.
const BSS_RANGES: &str = "__sharc_bss_ranges";
const BSS_RANGES_END: &str = "__sharc_bss_ranges_end";

// TRLC-LINKS: REQ-TC-058, REQ-TC-060
fn split_bss(s: &Section) -> bool {
    let zeroed = s.flags.alloc && s.flags.nobits;
    zeroed && s.width == Width::W32 && s.name.starts_with(".bss.")
}

/// Where a statement puts sections: the region, the patterns that order the groups of one
/// name, and whether it takes only what fits (`prefer`).
struct Destination<'p> {
    region: usize,
    patterns: &'p [String],
    prefer: bool,
}

// TRLC-LINKS: REQ-TC-058, REQ-TC-060
/// Reserve the table before placement, only for startup objects that request it. Ordinary
/// data placement rules apply, including overflow and custom memory descriptions.
pub(crate) fn bss_ranges_input(inputs: &[&Input], family: u32) -> Option<Input> {
    let requested = inputs.iter().any(|i| {
        i.obj.symbols.iter().any(|s| {
            s.section == SymSection::Undef && matches!(s.name.as_str(), BSS_RANGES | BSS_RANGES_END)
        })
    });
    if !requested {
        return None;
    }
    let count = inputs
        .iter()
        .flat_map(|i| &i.obj.sections)
        .filter(|s| split_bss(s))
        .count();
    let mut table = Section::new(
        ".rodata.__sharc_bss_ranges",
        Width::W32,
        SecFlags {
            alloc: true,
            ..Default::default()
        },
    );
    for _ in 0..count * 2 {
        table.push(0);
    }
    let symbols = [(BSS_RANGES, 0), (BSS_RANGES_END, table.size)]
        .map(|(n, value)| Symbol {
            bind: Bind::Global,
            ..Symbol::new(n, SymSection::Sec(0), value)
        })
        .to_vec();
    Some(Input {
        name: "<BSS ranges>".into(),
        obj: Object {
            sections: vec![table],
            symbols,
            flags: family,
            ..Default::default()
        },
    })
}

// TRLC-LINKS: REQ-TC-020, REQ-TC-060
/// The memory file's `symbol` statements (`end REGION` is one past the region's last word).
fn memory_file_symbols(mem: &MemoryMap) -> Vec<LinkerSym> {
    mem.symbols
        .iter()
        .map(|(name, d)| {
            let v = match d {
                SymDef::Value(v) => *v,
                SymDef::Start(r) => mem.regions[*r].vstart,
                SymDef::End(r) => mem.regions[*r].vend + 1,
            };
            (name.clone(), v, None)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-020
/// Appends input section `s` to `out` at its alignment; returns its address.
fn append_member(out: &mut Section, s: &Section) -> u32 {
    let a = s.align.max(1);
    while !(out.addr + out.size).is_multiple_of(a) {
        out.push(0);
    }
    let addr = out.addr + out.size;
    if !s.flags.nobits {
        out.data.extend_from_slice(&s.data);
    } else if !out.flags.nobits {
        out.data.extend(std::iter::repeat_n(0, s.size as usize));
    }
    out.size += s.size;
    addr
}

// TRLC-LINKS: REQ-TC-020, REQ-TC-021
/// The end (16-bit units) of `out` placed at `ustart`, or the region overflow error.
fn region_end(region: &memory::Region, out: &Section, ustart: u64) -> Result<u64, LinkError> {
    let uend = ustart + out.size as u64 * out.width.units() as u64;
    if uend > region.uend {
        return err(format!(
            "region {} overflow: section {} ({} words of {}) ends {} units past the region",
            region.name,
            out.name,
            out.size,
            out.width.name(),
            uend - region.uend
        ));
    }
    Ok(uend)
}

// TRLC-LINKS: REQ-TC-022, REQ-TC-021
/// An overlay's run image in region `mem.1` from `run0`: even 48-bit/16-bit starts and sizes,
/// so the packed image maps word for word onto the normal-word alias of the run area.
/// Returns the section, its start and its end (16-bit units).
fn overlay_run_image(
    mem: (&MemoryMap, usize),
    s: &Section,
    run0: u64,
) -> Result<(Section, u64, u64), LinkError> {
    let rr = &mem.0.regions[mem.1];
    let mem = mem.0;
    let rm = &mem.memories[rr.memory];
    let pair = matches!(s.width, Width::W48 | Width::W40 | Width::W16);
    let align = if pair { s.align.max(2) } else { s.align };
    let ustart = rm.align_unit(s.width, run0, align).ok_or_else(|| {
        LinkError(format!(
            "overlay {}: view {} not available in {}",
            s.name,
            s.width.name(),
            rr.name
        ))
    })?;
    let mut out = s.clone();
    out.relocs = Vec::new();
    out.addr = rm.from_unit(s.width, ustart).unwrap();
    out.align = align;
    if pair && out.size % 2 == 1 {
        out.push(0);
    }
    let uend = ustart + out.size as u64 * s.width.units() as u64;
    if uend > rr.uend {
        return err(format!(
            "overlay {} does not fit run region {}",
            s.name, rr.name
        ));
    }
    Ok((out, ustart, uend))
}

impl<'a> Linker<'a> {
    // TRLC-LINKS: REQ-TC-020
    pub(crate) fn new(inputs: &'a [&'a Input], mem: &'a MemoryMap) -> Self {
        Linker {
            inputs,
            mem,
            globals: HashMap::new(),
            placed: HashMap::new(),
            outs: Vec::new(),
            cursor: mem.regions.iter().map(|r| r.ustart).collect(),
            overlays: Vec::new(),
            lsyms: Vec::new(),
            lmap: HashMap::new(),
            warnings: Vec::new(),
            pad_branches: false,
            unpadded: Vec::new(),
            imdw: None,
        }
    }

    // TRLC-LINKS: REQ-TC-020
    /// Every (input, symbol index, symbol).
    fn all_symbols(&self) -> impl Iterator<Item = (Ref, &'a Symbol)> + 'a {
        let inputs = self.inputs;
        inputs.iter().enumerate().flat_map(|(i, inp)| {
            inp.obj
                .symbols
                .iter()
                .enumerate()
                .map(move |(j, s)| ((i, j), s))
        })
    }

    // TRLC-LINKS: REQ-TC-020
    /// Every (input, section index, section).
    fn all_sections(&self) -> impl Iterator<Item = (Ref, &'a Section)> + 'a {
        let inputs = self.inputs;
        inputs.iter().enumerate().flat_map(|(i, inp)| {
            inp.obj
                .sections
                .iter()
                .enumerate()
                .map(move |(j, s)| ((i, j), s))
        })
    }

    // TRLC-LINKS: REQ-TC-020
    /// Phase 1: global definitions; a strong definition replaces a weak one, two strong
    /// ones clash.
    pub(crate) fn collect_globals(&mut self) -> Result<(), LinkError> {
        let defs = self
            .all_symbols()
            .filter(|(_, s)| s.bind != Bind::Local && s.section != SymSection::Undef);
        for (r, s) in defs {
            self.add_global(r, s)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    fn add_global(&mut self, r: Ref, s: &Symbol) -> Result<(), LinkError> {
        let Some(&(pi, pj)) = self.globals.get(&s.name) else {
            self.globals.insert(s.name.clone(), r);
            return Ok(());
        };
        let prev = &self.inputs[pi].obj.symbols[pj];
        if prev.bind == Bind::Weak && s.bind == Bind::Global {
            self.globals.insert(s.name.clone(), r);
        } else if s.bind != Bind::Weak {
            return err(format!(
                "duplicate symbol {} (in {} and {})",
                s.name, self.inputs[pi].name, self.inputs[r.0].name
            ));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    /// Unplaced allocated sections matching `patterns`, in input order.
    fn unplaced_matching(&self, patterns: &[String]) -> Vec<Ref> {
        self.all_sections()
            .filter(|(r, s)| s.flags.alloc && !self.placed.contains_key(r))
            .filter(|(_, s)| patterns.iter().any(|p| glob(p, &s.name)))
            .map(|(r, _)| r)
            .collect()
    }

    // TRLC-LINKS: REQ-TC-020
    /// Phase 2: one `place` statement. Matching sections are grouped by name (groups ordered
    /// by the first pattern each matches, so `place .text .text.*` puts `.text` first, then
    /// by first appearance); each group becomes one output section.
    pub(crate) fn place(&mut self, pl: &memory::Place) -> Result<(), LinkError> {
        let refs = self.unplaced_matching(&pl.patterns);
        let to = Destination {
            region: pl.region,
            patterns: &pl.patterns,
            prefer: pl.prefer,
        };
        self.place_refs(&to, refs)
    }

    // TRLC-LINKS: REQ-TC-020
    /// Phase 2, after every `place` and `overlay`: one `orphan` statement places the allocated
    /// sections still unplaced, of its kind (executable or not), by name in order of
    /// appearance.
    pub(crate) fn place_orphans(&mut self, o: &memory::Orphan) -> Result<(), LinkError> {
        let refs: Vec<Ref> = self
            .all_sections()
            .filter(|(r, s)| s.flags.alloc && !self.placed.contains_key(r))
            .filter(|(_, s)| s.flags.exec == o.code)
            .map(|(r, _)| r)
            .collect();
        let to = Destination {
            region: o.region,
            patterns: &[],
            prefer: false,
        };
        self.place_refs(&to, refs)
    }

    // TRLC-LINKS: REQ-TC-020
    /// The sections `refs` grouped by name, in order of first appearance.
    fn by_name(&self, refs: Vec<Ref>) -> Vec<(String, Vec<Ref>)> {
        let mut groups: Vec<(String, Vec<Ref>)> = Vec::new();
        for (i, j) in refs {
            let name = &self.inputs[i].obj.sections[j].name;
            match groups.iter_mut().find(|g| &g.0 == name) {
                Some(g) => g.1.push((i, j)),
                None => groups.push((name.clone(), vec![(i, j)])),
            }
        }
        groups
    }

    // TRLC-LINKS: REQ-TC-020
    /// Places sections `refs`, grouped by name (groups ordered by the first pattern each
    /// matches, then by first appearance).
    fn place_refs(&mut self, to: &Destination, refs: Vec<Ref>) -> Result<(), LinkError> {
        let ri = to.region;
        let mut groups = self.by_name(refs);
        let rank = |n: &str| {
            to.patterns
                .iter()
                .position(|p| glob(p, n))
                .unwrap_or(usize::MAX)
        };
        groups.sort_by_key(|g| rank(&g.0));
        for (name, members) in groups {
            if !to.prefer {
                self.place_overflowing(ri, &name, members)?;
            } else if self.fits_data(ri, &name, &members)? {
                self.place_group(ri, &name, &members)?;
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-460
    /// Whether region `ri` holds normal words of internal memory and a group of `width` and
    /// `flags` is initialised data of them.
    fn plain_data(&self, ri: usize, (width, flags): (Width, SecFlags)) -> bool {
        let region = &self.mem.regions[ri];
        let normal = width == Width::W32 && region.view == width;
        let internal = !self.mem.memories[region.memory].external;
        let initialised_data = !flags.exec && !flags.nobits;
        normal && internal && initialised_data
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-460
    /// Simulate the group and member alignments without advancing the cursor. Leave
    /// zero-fill ranges, code and non-normal views to their mandatory rules.
    fn fits_data(&self, ri: usize, name: &str, members: &[Ref]) -> Result<bool, LinkError> {
        let (width, flags, align) = merged_attrs(self.inputs, name, members)?;
        if !self.plain_data(ri, (width, flags)) {
            return Ok(false);
        }
        let region = &self.mem.regions[ri];
        let m = &self.mem.memories[region.memory];
        let end_after = |at: u64, &(i, j): &Ref| {
            let s = &self.inputs[i].obj.sections[j];
            let start = m.align_unit(width, at, s.align)?;
            let end = start + u64::from(s.size) * u64::from(width.units());
            (end <= region.uend).then_some(end)
        };
        let end = m
            .align_unit(width, self.cursor[ri], align)
            .and_then(|start| members.iter().try_fold(start, end_after));
        Ok(end.is_some())
    }

    // TRLC-LINKS: REQ-TC-020
    /// Places group `name` in region `ri` and what does not fit in the regions of its
    /// `overflow` statements, there as section `name.REGION`: each input section, in order, in
    /// the first region with room for it. A zero-filled group stays whole and keeps its name
    /// so existing `__start_X`/`__stop_X` users, including legacy startup, keep one range.
    fn place_overflowing(
        &mut self,
        mut ri: usize,
        name: &str,
        mut members: Vec<Ref>,
    ) -> Result<(), LinkError> {
        let mut out = name.to_string();
        while let Some(next) = self.mem.overflow_of(ri) {
            let (width, flags, _) = merged_attrs(self.inputs, name, &members)?;
            let (fit, rest) = self.split_group(ri, width, &members);
            if rest.is_empty() {
                break;
            }
            if flags.nobits {
                ri = next;
                continue;
            }
            if !fit.is_empty() {
                self.place_group(ri, &out, &fit)?;
            }
            members = rest;
            ri = next;
            out = format!("{name}.{}", self.mem.regions[ri].name);
        }
        self.place_group(ri, &out, &members)
    }

    // TRLC-LINKS: REQ-TC-020
    /// The `members` that find room in what is left of region `ri`, and the others.
    fn split_group(&self, ri: usize, width: Width, members: &[Ref]) -> (Vec<Ref>, Vec<Ref>) {
        let unit = u64::from(width.units());
        let region = &self.mem.regions[ri];
        let m = &self.mem.memories[region.memory];
        let ext_code = m.external && matches!(width, Width::W48 | Width::W16);
        let mut align = if ext_code { 2 } else { 1 };
        let mut base = 0;
        let mut end = 0;
        let append = |at: u64, (i, j): Ref| {
            let s = &self.inputs[i].obj.sections[j];
            at.next_multiple_of(u64::from(s.align.max(1))) + u64::from(s.size)
        };
        let mut fit = Vec::new();
        let mut rest = Vec::new();
        for &member @ (i, j) in members {
            let next_align = align.max(self.inputs[i].obj.sections[j].align);
            let Some(start) = m.align_unit(width, self.cursor[ri], next_align) else {
                rest.push(member);
                continue;
            };
            // Only a change of base can invalidate the padding of earlier members.
            let next_base = u64::from(m.from_unit(width, start).unwrap());
            let prior = if next_base == base {
                end
            } else {
                fit.iter().copied().fold(next_base, append)
            };
            let next_end = append(prior, member);
            let mut size = next_end - next_base;
            if ext_code {
                size = size.next_multiple_of(2);
            }
            if start + size * unit <= region.uend {
                align = next_align;
                base = next_base;
                end = next_end;
                fit.push(member);
            } else {
                rest.push(member);
            }
        }
        (fit, rest)
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-132
    fn place_group(&mut self, ri: usize, name: &str, members: &[Ref]) -> Result<(), LinkError> {
        let (width, flags, mut align) = merged_attrs(self.inputs, name, members)?;
        let region = &self.mem.regions[ri];
        let m = &self.mem.memories[region.memory];
        // External code: whole instruction pairs (three 32-bit words each) or parcel pairs (one
        // word), so the loader can store it as data words (HWR table 4-9 and page 4-47).
        let ext_code = m.external && matches!(width, Width::W48 | Width::W16);
        if ext_code {
            align = align.max(2);
        }
        let ustart = m.align_unit(width, self.cursor[ri], align).ok_or_else(|| {
            LinkError(format!(
                "section {name}: view {} not available in region {}",
                width.name(),
                region.name
            ))
        })?;
        let mut out = Section::new(name, width, flags);
        out.addr = m.from_unit(width, ustart).unwrap();
        out.align = align;
        let ins = self.fill(&mut out, members);
        if self.pad_branches {
            self.pad(&mut out, ri, ustart);
        }
        if ext_code && out.size % 2 == 1 {
            // a NOP: all zeros, or the 16-bit form (PGR 10-26, types 21a and 21c)
            out.push(u64::from(width == Width::W16 && !flags.nobits));
        }
        self.cursor[ri] = region_end(region, &out, ustart)?;
        self.outs.push(OutSec {
            sec: out,
            region: ri,
            ustart,
            inputs: ins,
            load: None,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-132
    /// SHARC+: pads code section `out` (the next output section, at `ustart` in region `ri`)
    /// for the branch predictor, or records it as unpadded.
    fn pad(&mut self, out: &mut Section, ri: usize, ustart: u64) {
        let end = ustart + out.size as u64 * out.width.units() as u64;
        if !pad_after_branches(out, end, self.mem.regions[ri].uend) {
            self.unpadded.push(self.outs.len());
        }
    }

    // TRLC-LINKS: REQ-TC-132
    /// SHARC+: every code section that fills its region without the pad is followed directly
    /// by another code section in the same memory (PRM 4-13).
    pub(crate) fn check_unpadded(&self) -> Result<(), LinkError> {
        for &k in &self.unpadded {
            let o = &self.outs[k];
            let memory = self.mem.regions[o.region].memory;
            let end = o.ustart + o.sec.size as u64 * o.sec.width.units() as u64;
            let next = self.outs.iter().any(|x| {
                self.mem.regions[x.region].memory == memory && x.ustart == end && x.sec.flags.exec
            });
            if !next {
                return err(format!(
                    "section {} fills region {}: no room for the twelve instructions the SHARC+ branch predictor needs after a branch (PRM 4-13)",
                    o.sec.name, self.mem.regions[o.region].name
                ));
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    /// Appends the member sections to `out` (the next output section) at their alignments.
    fn fill(&mut self, out: &mut Section, members: &[Ref]) -> Vec<(usize, usize, u32)> {
        let oi = self.outs.len();
        let mut ins = Vec::new();
        for &(i, j) in members {
            let addr = append_member(out, &self.inputs[i].obj.sections[j]);
            self.placed.insert((i, j), Placed { out: oi, addr });
            ins.push((i, j, addr));
        }
        ins
    }

    // TRLC-LINKS: REQ-TC-022
    /// Phase 2b: overlays. Each matching section runs at the start of the run region (all at
    /// the same address) and is stored packed in the load region; the run region advances by
    /// the largest overlay.
    pub(crate) fn place_overlays(&mut self, ov: &memory::Overlay) -> Result<(), LinkError> {
        let run0 = self.cursor[ov.run];
        let mut run_end = run0;
        for r in self.unplaced_matching(&ov.patterns) {
            run_end = run_end.max(self.place_overlay(ov, r, run0)?);
        }
        self.cursor[ov.run] = run_end;
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-022
    /// One overlay section; returns the end of its run image (16-bit units).
    fn place_overlay(&mut self, ov: &memory::Overlay, r: Ref, run0: u64) -> Result<u64, LinkError> {
        let s = &self.inputs[r.0].obj.sections[r.1];
        self.check_overlay(r.0, s)?;
        let (mut out, ustart, mut uend) = overlay_run_image((self.mem, ov.run), s, run0)?;
        if self.pad_branches {
            // part of the image: what follows the overlay in the run area is of another one
            self.pad(&mut out, ov.run, ustart);
            uend = ustart + u64::from(out.size) * u64::from(out.width.units());
        }
        let packed = packed_words(s.width, out.size);
        let lma = self.load_image(ov.load, packed, &s.name)?;
        out.lma = Some(lma);
        let lu = u64::from(lma) * 2;
        let oi = self.outs.len();
        let a = out.addr;
        self.placed.insert(r, Placed { out: oi, addr: a });
        self.overlays.push((oi, lma, packed));
        self.outs.push(OutSec {
            sec: out,
            region: ov.run,
            ustart,
            inputs: vec![(r.0, r.1, a)],
            load: Some((ov.load, lu, lu + u64::from(packed) * 2)),
        });
        Ok(uend)
    }

    // TRLC-LINKS: REQ-TC-022
    fn check_overlay(&self, i: usize, s: &Section) -> Result<(), LinkError> {
        if s.flags.nobits {
            return err(format!(
                "{}({}): an overlay needs contents",
                self.inputs[i].name, s.name
            ));
        }
        if self.outs.iter().any(|o| o.sec.name == s.name) {
            return err(format!(
                "overlay section {} also placed elsewhere / twice",
                s.name
            ));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-022, REQ-TC-021
    /// Reserves `packed` normal words in load region `li`; returns their address.
    fn load_image(&mut self, li: usize, packed: u32, name: &str) -> Result<u32, LinkError> {
        let lr = &self.mem.regions[li];
        let lm = &self.mem.memories[lr.memory];
        let lu = lm
            .align_unit(Width::W32, self.cursor[li], 1)
            .ok_or_else(|| LinkError(format!("load region {} has no normal-word view", lr.name)))?;
        let lend = lu + packed as u64 * 2;
        if lend > lr.uend {
            return err(format!(
                "load region {} overflow with overlay {}",
                lr.name, name
            ));
        }
        self.cursor[li] = lend;
        Ok(lm.from_unit(Width::W32, lu).unwrap())
    }

    // TRLC-LINKS: REQ-TC-020
    /// Every allocated input section must have been placed.
    pub(crate) fn check_orphans(&self) -> Result<(), LinkError> {
        let orphans: Vec<String> = self
            .all_sections()
            .filter(|(r, s)| s.flags.alloc && !self.placed.contains_key(r))
            .map(|((i, _), s)| {
                let kind = if s.flags.exec { "code" } else { "data" };
                format!("{}({}, {kind})", self.inputs[i].name, s.name)
            })
            .collect();
        if orphans.is_empty() {
            return Ok(());
        }
        err(format!(
            "no place statement for section(s): {} (add `place NAME REGION`, or \
             `orphan code|data REGION` for every section of that kind, to the memory file)",
            orphans.join(", ")
        ))
    }

    // TRLC-LINKS: REQ-TC-1528, REQ-TC-1529
    /// After placement: every block with a section of 40-bit data holds no other data and
    /// not the stack, as SYSCTL IMDW makes every data-register access to the block 40 bits
    /// wide (PGR 7-20); an error names the sections and the block. Sets the IMDW bits of
    /// those blocks for [`IMDW_SYMBOL`]. Code may share the block: IMDW does not change an
    /// instruction fetch.
    pub(crate) fn check_wide_blocks(&mut self) -> Result<(), LinkError> {
        let mut mask = None;
        for (mi, m) in self.mem.memories.iter().enumerate() {
            let here = |o: &&OutSec| {
                self.mem.regions[o.region].memory == mi && o.sec.flags.alloc && !o.sec.flags.exec
            };
            let names = |wide: bool| -> Vec<String> {
                let of = |o: &&OutSec| (o.sec.width == Width::W40) == wide;
                let secs = self.outs.iter().filter(here).filter(of);
                secs.map(|o| o.sec.name.clone()).collect()
            };
            let (wide, mut narrow) = (names(true), names(false));
            if wide.is_empty() {
                continue;
            }
            let stack = self.mem.symbols.iter().any(|(n, d)| match d {
                SymDef::Start(r) | SymDef::End(r) => {
                    n.starts_with("__stack") && self.mem.regions[*r].memory == mi
                }
                SymDef::Value(_) => false,
            });
            if stack {
                narrow.push("the stack".into());
            }
            let Some(bit) = m.imdw_bit() else {
                return err(format!(
                    "40-bit data ({}) in {}: it needs an internal memory block",
                    wide.join(", "),
                    m.name
                ));
            };
            if !narrow.is_empty() {
                return err(format!(
                    "block {} holds 40-bit data ({}) and other data ({}): every data-register \
                     access to a block with 40-bit data moves 40 bits (SYSCTL IMDW), so such a \
                     block holds no other data; place them in different blocks of the memory file",
                    m.name,
                    wide.join(", "),
                    narrow.join(", ")
                ));
            }
            mask = Some(mask.unwrap_or(0) | bit);
        }
        self.imdw = mask;
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-060
    /// Phase 3: linker-defined symbols: the memory file's, `__start_X`/`__stop_X`, and the
    /// overlay load and run addresses.
    pub(crate) fn define_linker_symbols(&mut self) {
        let mut syms = memory_file_symbols(self.mem);
        if let Some(mask) = self.imdw {
            syms.push((IMDW_SYMBOL.to_string(), mask, None));
        }
        syms.extend(self.section_symbols());
        syms.extend(self.overlay_symbols());
        self.lmap = syms.iter().map(|(n, v, _)| (n.clone(), *v)).collect();
        self.lsyms = syms;
    }

    // TRLC-LINKS: REQ-TC-058, REQ-TC-060
    /// Fill the reserved table with final per-input addresses; no assumption that BSS
    /// sections (or their memory blocks) are contiguous, and no initialized data in gaps.
    pub(crate) fn fill_bss_ranges(&mut self, table_input: usize) {
        let ranges: Vec<u64> = self
            .all_sections()
            .filter(|(_, s)| split_bss(s))
            .flat_map(|(r, s)| [u64::from(self.placed[&r].addr), u64::from(s.size)])
            .collect();
        let p = self.placed[&(table_input, 0)];
        let out = &mut self.outs[p.out].sec;
        let offset = (p.addr - out.addr) as usize;
        out.data[offset..offset + ranges.len()].copy_from_slice(&ranges);
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-060
    fn section_symbols(&self) -> Vec<LinkerSym> {
        let mut syms = Vec::new();
        for (k, o) in self.outs.iter().enumerate() {
            if let Some(base) = symbol_base(&o.sec.name) {
                syms.push((format!("__start_{base}"), o.sec.addr, Some(k)));
                syms.push((format!("__stop_{base}"), o.sec.addr + o.sec.size, Some(k)));
            }
        }
        syms
    }

    // TRLC-LINKS: REQ-TC-022
    fn overlay_symbols(&self) -> Vec<LinkerSym> {
        let mut syms = Vec::new();
        for &(k, lma, packed) in &self.overlays {
            let o = &self.outs[k];
            let base = o.sec.name.trim_start_matches('.').replace('.', "_");
            let m = &self.mem.memories[self.mem.regions[o.region].memory];
            let nw = m.from_unit(Width::W32, o.ustart).unwrap_or(0);
            syms.push((format!("__load_start_{base}"), lma, None));
            syms.push((format!("__load_stop_{base}"), lma + packed, None));
            syms.push((format!("__run_nw_start_{base}"), nw, None));
        }
        syms
    }

    // TRLC-LINKS: REQ-TC-020
    fn sym_addr(&self, (i, j): Ref) -> Option<u32> {
        let s = &self.inputs[i].obj.symbols[j];
        match s.section {
            SymSection::Abs => Some(s.value),
            SymSection::Sec(k) => self.placed.get(&(i, k)).map(|p| p.addr + s.value),
            SymSection::Undef => None,
        }
    }

    // TRLC-LINKS: REQ-TC-020
    fn resolve(&self, (i, j): Ref) -> Result<u32, LinkError> {
        let s = &self.inputs[i].obj.symbols[j];
        if s.section != SymSection::Undef {
            return self.sym_addr((i, j)).ok_or_else(|| {
                LinkError(format!(
                    "{}: symbol {} in a non-allocated section",
                    self.inputs[i].name, s.name
                ))
            });
        }
        if let Some(&g) = self.globals.get(&s.name) {
            return self
                .sym_addr(g)
                .ok_or_else(|| LinkError(format!("symbol {} not allocated", s.name)));
        }
        if let Some(&v) = self.lmap.get(&s.name) {
            return Ok(v);
        }
        err(format!(
            "{}: undefined symbol {}",
            self.inputs[i].name, s.name
        ))
    }

    // TRLC-LINKS: REQ-TC-020
    /// Phase 4: relocations of the placed sections.
    pub(crate) fn relocate(&mut self) -> Result<(), LinkError> {
        let mut outs = std::mem::take(&mut self.outs);
        let r = outs.iter_mut().try_for_each(|o| self.relocate_out(o));
        self.outs = outs;
        r
    }

    // TRLC-LINKS: REQ-TC-020
    fn relocate_out(&self, o: &mut OutSec) -> Result<(), LinkError> {
        for &(i, j, addr) in &o.inputs {
            let site = Site {
                i,
                s: &self.inputs[i].obj.sections[j],
                base: addr as usize,
            };
            for r in &site.s.relocs {
                self.apply_reloc(&mut o.sec, &site, r)?;
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    fn apply_reloc(&self, out: &mut Section, site: &Site, r: &Reloc) -> Result<(), LinkError> {
        let (name, s) = (&self.inputs[site.i].name, site.s);
        if r.offset >= s.size {
            return err(format!(
                "{}({}): relocation offset {} out of range",
                name, s.name, r.offset
            ));
        }
        if out.flags.nobits || s.flags.nobits {
            return err(format!(
                "{}({}): relocation in NOBITS section",
                name, s.name
            ));
        }
        let addr = site.base as u32;
        let p = (addr + r.offset) as i64;
        let v =
            self.resolve((site.i, r.sym))? as i64 + r.addend - if r.rtype.pcrel { p } else { 0 };
        let idx = (addr - out.addr + r.offset) as usize;
        if r.rtype.parcels > 0 {
            return self.apply_visa(out, site, (r, idx, v));
        }
        let w = r
            .rtype
            .apply(out.data[idx], v)
            .map_err(|e| self.reloc_error(site, r, e))?;
        out.data[idx] = w & out.width.mask();
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    /// A VISA relocation (`fix`: relocation, word index, value): the field in the frame of the
    /// instruction's parcels.
    fn apply_visa(
        &self,
        out: &mut Section,
        site: &Site,
        fix: (&Reloc, usize, i64),
    ) -> Result<(), LinkError> {
        let (r, idx, v) = fix;
        let n = r.rtype.parcels as usize;
        if site.s.width != Width::W16 || idx + n > out.data.len() {
            return err(format!(
                "{}({}): {} outside a VISA instruction",
                self.inputs[site.i].name, site.s.name, r.rtype.name
            ));
        }
        r.rtype
            .apply_parcels(&mut out.data[idx..idx + n], v)
            .map_err(|e| self.reloc_error(site, r, e))
    }

    // TRLC-LINKS: REQ-TC-020
    fn reloc_error(&self, site: &Site, r: &Reloc, e: RelocError) -> LinkError {
        LinkError(format!(
            "{}({}+{:#x}): {} (symbol {})",
            self.inputs[site.i].name,
            site.s.name,
            r.offset,
            e,
            self.inputs[site.i].obj.symbols[r.sym].name
        ))
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-112
    /// Phase 4b: non-allocated sections (DWARF in byte sections, tool data such as
    /// `.wcet.loops` in word sections), concatenated per name in input order, relocations
    /// applied, not loaded.
    pub(crate) fn non_allocated(&self) -> Result<Vec<Section>, LinkError> {
        let mut debug: Vec<Section> = Vec::new();
        for ((i, _), s) in self.all_sections().filter(|(_, s)| !s.flags.alloc) {
            self.append_non_allocated(&mut debug, i, s)?;
        }
        Ok(debug)
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-112
    fn append_non_allocated(
        &self,
        debug: &mut Vec<Section>,
        i: usize,
        s: &Section,
    ) -> Result<(), LinkError> {
        let k = match debug.iter().position(|d| d.name == s.name) {
            Some(k) if debug[k].width != s.width => {
                return err(format!(
                    "{}({}): width differs from earlier inputs",
                    self.inputs[i].name, s.name
                ));
            }
            Some(k) => k,
            None => {
                debug.push(Section::new(&s.name, s.width, s.flags));
                debug.len() - 1
            }
        };
        let d = &mut debug[k];
        if s.flags.nobits {
            d.size += s.size;
            return Ok(());
        }
        let site = Site {
            i,
            s,
            base: d.data.len(),
        };
        d.data.extend_from_slice(&s.data);
        d.size = d.data.len() as u32;
        s.relocs
            .iter()
            .try_for_each(|r| self.apply_tool_reloc(d, &site, r))
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-112
    /// A relocation in a non-allocated section (absolute only; 32-bit little-endian in a byte
    /// section, the word's field otherwise).
    fn apply_tool_reloc(&self, d: &mut Section, site: &Site, r: &Reloc) -> Result<(), LinkError> {
        let (name, s) = (&self.inputs[site.i].name, site.s);
        let o = site.base + r.offset as usize;
        let v = self.resolve((site.i, r.sym))? as i64 + r.addend;
        if r.rtype.pcrel || r.rtype.parcels > 0 {
            return err(format!(
                "{}({}): {} in a non-allocated section",
                name, s.name, r.rtype.name
            ));
        }
        if s.width == Width::W8 {
            return self.apply_byte_reloc(d, site, (r, o, v));
        }
        if s.name == LW_SECTION {
            self.check_long_word(site, r, v)?;
        }
        let w =
            d.data.get(o).copied().ok_or_else(|| {
                LinkError(format!("{}({}): relocation past the end", name, s.name))
            })?;
        d.data[o] = r
            .rtype
            .apply(w, v)
            .map_err(|e| LinkError(format!("{}({}+{:#x}): {e}", name, s.name, r.offset)))?
            & s.width.mask();
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-1533
    /// An entry of `.sharc.lw`: the address `v` of an object that code of this input reads or
    /// writes with long-word moves (`PX = DM(a) (LW)`, the compiler's access to a 40-bit
    /// float). The modifier does not apply to external memory (ADSP-214xx Hardware Reference
    /// 4-170), so the object must be in an internal memory of the description.
    fn check_long_word(&self, site: &Site, r: &Reloc, v: i64) -> Result<(), LinkError> {
        let inside = |m: &&memory::Memory| {
            m.external && (i64::from(m.start)..=i64::from(m.end)).contains(&v)
        };
        let Some(m) = self.mem.memories.iter().find(inside) else {
            return Ok(());
        };
        err(format!(
            "{}: {} is at {v:#x} in external memory {}, and the code reads it with long-word \
             moves, which reach internal memory only: place its section in internal memory, \
             or name an external section in the source (a section named .ext*)",
            self.inputs[site.i].name,
            self.object_at(site.i, r.sym, v),
            m.name
        ))
    }

    // TRLC-LINKS: REQ-TC-1533
    /// The name of the object of input `i` at address `v` for a message: a symbol there
    /// that is not a section's own, else the relocation's symbol `sym`.
    fn object_at(&self, i: usize, sym: usize, v: i64) -> &str {
        let symbols = &self.inputs[i].obj.symbols;
        let at = |(k, s): &(usize, &Symbol)| {
            !s.name.starts_with('.') && self.resolve((i, *k)).is_ok_and(|a| i64::from(a) == v)
        };
        let found = symbols.iter().enumerate().find(at);
        &found.map_or(&symbols[sym], |(_, s)| s).name
    }

    // TRLC-LINKS: REQ-TC-020
    fn apply_byte_reloc(
        &self,
        d: &mut Section,
        site: &Site,
        fix: (&Reloc, usize, i64),
    ) -> Result<(), LinkError> {
        let (r, o, v) = fix;
        let (name, s) = (&self.inputs[site.i].name, site.s);
        if r.rtype != reloc::R_SHARC_BYTE32 {
            return err(format!(
                "{}({}): {} in a byte section",
                name, s.name, r.rtype.name
            ));
        }
        if o + 4 > d.data.len() {
            return err(format!("{}({}): relocation past the end", name, s.name));
        }
        for (b, x) in (v as u32).to_le_bytes().iter().enumerate() {
            d.data[o + b] = *x as u64;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-012
    /// True for an input symbol the output leaves out: undefined, file or section symbols,
    /// `.L` labels, and globals whose winning definition is in another input.
    fn hidden(&self, r: Ref, s: &Symbol) -> bool {
        if s.section == SymSection::Undef || matches!(s.kind, SymKind::File | SymKind::Section) {
            return true;
        }
        if s.name.starts_with(".L") || s.name.is_empty() {
            return true;
        }
        s.bind != Bind::Local && self.globals.get(&s.name) != Some(&r)
    }

    // TRLC-LINKS: REQ-TC-012
    /// The output symbol for input symbol `r`, if it is exported.
    fn output_symbol(&self, r: Ref, s: &Symbol) -> Option<Symbol> {
        if self.hidden(r, s) {
            return None;
        }
        let section = match s.section {
            SymSection::Sec(k) => SymSection::Sec(self.placed.get(&(r.0, k))?.out),
            x => x,
        };
        Some(Symbol {
            value: self.sym_addr(r).unwrap_or(s.value),
            section,
            ..s.clone()
        })
    }

    // ENGMODEL-LINKS: DO-TC-EXECUTABLE
    // TRLC-LINKS: REQ-TC-012, REQ-TC-020
    /// Phase 5: the output object: sections, symbols (the inputs', then the linker-defined
    /// ones no input defines) and the entry.
    pub(crate) fn output(
        &mut self,
        debug: Vec<Section>,
        opts: &Options,
    ) -> Result<Object, LinkError> {
        let mut exe = Object {
            kind: ObjKind::Executable,
            ..Default::default()
        };
        exe.sections = self.outs.iter().map(|o| o.sec.clone()).collect();
        exe.sections.extend(debug);
        exe.symbols = self
            .all_symbols()
            .filter_map(|(r, s)| self.output_symbol(r, s))
            .collect();
        self.add_linker_symbols(&mut exe.symbols);
        exe.entry = self.entry(&exe, opts)?;
        Ok(exe)
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-020
    fn add_linker_symbols(&self, out: &mut Vec<Symbol>) {
        for (n, v, k) in &self.lsyms {
            if out.iter().any(|s| &s.name == n && s.bind != Bind::Local) {
                continue;
            }
            out.push(Symbol {
                bind: Bind::Global,
                ..Symbol::new(n, k.map(SymSection::Sec).unwrap_or(SymSection::Abs), *v)
            });
        }
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-060
    /// The entry: `-e`, else the memory file's `entry`, else the first code section; an
    /// undefined memory-file entry falls back with a warning, an undefined `-e` is an error.
    fn entry(&mut self, exe: &Object, opts: &Options) -> Result<u32, LinkError> {
        let first_code = exe
            .sections
            .iter()
            .find(|s| s.flags.exec)
            .map(|s| s.addr)
            .unwrap_or(0);
        let Some(n) = opts.entry.clone().or_else(|| self.mem.entry.clone()) else {
            return Ok(first_code);
        };
        if let Some(s) = exe
            .symbols
            .iter()
            .find(|s| s.name == n && s.bind != Bind::Local)
        {
            return Ok(s.value);
        }
        if opts.entry.is_some() {
            return err(format!("entry symbol {n} undefined"));
        }
        self.warnings.push(format!(
            "entry symbol {n} undefined; entry = start of first code section"
        ));
        Ok(first_code)
    }
}
