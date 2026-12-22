// ENGMODEL-OWNER-UNIT: FU-TC-LD
//! `sharc-ld`: linker for the open SHARC toolchain.
//!
//! Inputs are our ELF32 relocatable objects (`sharc-obj`, docs/object-format.md); the memory
//! layout comes from a memory description file ([`memory`]). The linker places input
//! sections into regions in the order of the `place` statements, merging input sections of
//! the same name into one output section, resolves symbols, applies relocations (absolute
//! and PC-relative, with range checks) and writes an `ET_EXEC` object plus a text map file.
//!
//! Address arithmetic is done in 16-bit physical units so that sections of different widths
//! (48-bit code, 32/16/64-bit data) sharing a block never overlap; see [`memory`].
//!
//! Linker-defined symbols: `symbol` statements of the memory file (`end REGION` is one past
//! the region's last word, in the region's view), and `__start_X` / `__stop_X` for every
//! output section `.X` whose name is an identifier after replacing `.` with `_`.
//!
//! Code placed in external memory is padded to whole instruction pairs so the loader can store
//! it as data words (HWR table 4-9 layout; `link.rs`).
//!
//! Lazy inputs ([`link_lazy`]) have archive semantics: a lazy member is linked only when it
//! defines a global symbol that a linked input leaves undefined, repeated until no new
//! member is pulled in. A program that references none of them links exactly as without them.

mod link;
mod map;
pub mod memory;

use memory::{glob, MemoryMap, SymDef};
use sharc_obj::*;
use std::collections::{HashMap, HashSet};
use std::fmt;

pub struct Input {
    /// File name (for diagnostics and the map file).
    pub name: String,
    pub obj: Object,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkError(pub String);
impl fmt::Display for LinkError {
    // TRLC-LINKS: REQ-TC-020, REQ-TC-021
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for LinkError {}

// TRLC-LINKS: REQ-TC-020, REQ-TC-021
fn err<T>(m: impl Into<String>) -> Result<T, LinkError> {
    Err(LinkError(m.into()))
}

#[derive(Default)]
pub struct Options {
    /// Entry symbol (overrides the memory file's `entry`).
    pub entry: Option<String>,
}

pub struct Output {
    pub exe: Object,
    pub map: String,
    pub warnings: Vec<String>,
}

/// One input section's placement.
#[derive(Clone, Copy)]
struct Placed {
    out: usize,
    addr: u32,
}

struct OutSec {
    sec: Section,
    region: usize,
    ustart: u64,
    inputs: Vec<(usize, usize, u32)>, // (input, section, addr)
    /// Overlay load image: (load region, start, end) in 16-bit units.
    load: Option<(usize, u64, u64)>,
}

// TRLC-LINKS: REQ-TC-020, REQ-TC-021
pub fn link(inputs: &[Input], mem: &MemoryMap, opts: &Options) -> Result<Output, LinkError> {
    link_lazy((inputs, &[]), mem, opts)
}

/// Links `inputs` plus the members of `lazy` that resolve an undefined global symbol of a
/// linked input (archive semantics, closed under the members' own references). Selected
/// members follow `inputs` in the order of `lazy`, so the layout does not depend on the
/// order the references were found in. A weak definition in a member does not pull it in
/// by itself, and a member is not pulled in for a symbol a linked input already defines.
// ENGMODEL-LINKS: DO-TC-OBJECT, DO-TC-MEMORY-MAP, DO-TC-EXECUTABLE, DO-TC-LINK-MAP
// TRLC-LINKS: REQ-TC-020, REQ-TC-062
pub fn link_lazy(
    (inputs, lazy): (&[Input], &[Input]),
    mem: &MemoryMap,
    opts: &Options,
) -> Result<Output, LinkError> {
    if lazy.is_empty() {
        let all: Vec<&Input> = inputs.iter().collect();
        return link_selected(&all, mem, opts);
    }
    let mut take = pulled(inputs, lazy, &[]);
    // A member with 40-bit data needs the start-up code too.
    let all: Vec<&Input> = inputs.iter().chain(members(lazy, &take)).collect();
    if wide_data(&all) != (false, false) {
        take = pulled(inputs, lazy, &[link::IMDW_INIT]);
    }
    let mut all: Vec<&Input> = inputs.iter().collect();
    all.extend(members(lazy, &take));
    link_selected(&all, mem, opts)
}

// TRLC-LINKS: REQ-TC-062
/// The members of `lazy` marked in `take`.
fn members<'a>(lazy: &'a [Input], take: &'a [bool]) -> impl Iterator<Item = &'a Input> {
    lazy.iter().zip(take).filter(|(_, &t)| t).map(|(m, _)| m)
}

// TRLC-LINKS: REQ-TC-1528
/// Whether the inputs have a section of 40-bit data for data memory, and one for program
/// memory (the conditions `dm40` and `pm40` of the memory file).
fn wide_data(inputs: &[&Input]) -> (bool, bool) {
    let data = |s: &Section| s.flags.alloc && !s.flags.exec;
    let has = |pm: bool| {
        let wide = |s: &Section| s.width == Width::W40 && data(s) && s.flags.pm == pm;
        inputs.iter().any(|i| i.obj.sections.iter().any(wide))
    };
    (has(false), has(true))
}

// TRLC-LINKS: REQ-TC-062
/// Symbol -> first lazy member with a strong definition of it.
fn providers(lazy: &[Input]) -> HashMap<&str, usize> {
    let mut provider: HashMap<&str, usize> = HashMap::new();
    let strong = lazy.iter().enumerate().flat_map(|(k, m)| {
        m.obj
            .symbols
            .iter()
            .filter(|s| s.bind == Bind::Global && s.section != SymSection::Undef)
            .map(move |s| (s.name.as_str(), k))
    });
    for (name, k) in strong {
        provider.entry(name).or_insert(k);
    }
    provider
}

// TRLC-LINKS: REQ-TC-062
/// Which lazy members the inputs pull in: each that defines a symbol left undefined by the
/// inputs or by a member already pulled in.
fn pulled<'a>(inputs: &'a [Input], lazy: &'a [Input], wanted: &[&'a str]) -> Vec<bool> {
    let mut defined: HashSet<&str> = HashSet::new();
    let mut pending: Vec<&str> = wanted.to_vec();
    for i in inputs {
        note_symbols(&i.obj, &mut defined, &mut pending);
    }
    let provider = providers(lazy);
    let mut take: Vec<bool> = vec![false; lazy.len()];
    while let Some(n) = pending.pop() {
        if defined.contains(n) {
            continue;
        }
        let Some(&k) = provider.get(n) else {
            continue;
        };
        if !std::mem::replace(&mut take[k], true) {
            note_symbols(&lazy[k].obj, &mut defined, &mut pending);
        }
    }
    take
}

// TRLC-LINKS: REQ-TC-062
/// Records an object's global definitions and references.
fn note_symbols<'a>(obj: &'a Object, defined: &mut HashSet<&'a str>, undefined: &mut Vec<&'a str>) {
    for s in obj.symbols.iter().filter(|s| s.bind != Bind::Local) {
        if s.section == SymSection::Undef {
            undefined.push(s.name.as_str());
        } else {
            defined.insert(s.name.as_str());
        }
    }
}

// TRLC-LINKS: REQ-TC-1529
/// A link with 40-bit data needs the start-up code that makes the blocks 40 bits wide.
fn needs_imdw_init(inputs: &[&Input]) -> Result<(), LinkError> {
    let defines = |i: &&Input| {
        let init = |s: &Symbol| {
            s.name == link::IMDW_INIT && s.bind != Bind::Local && s.section != SymSection::Undef
        };
        i.obj.symbols.iter().any(init)
    };
    if inputs.iter().any(defines) {
        return Ok(());
    }
    err(format!(
        "the program has 40-bit data sections, whose block the start-up code makes 40 bits \
         wide: {} is not defined (the run-time library has it; without the library, define a \
         routine of that name that ORs {} into SYSCTL before the first access)",
        link::IMDW_INIT,
        link::IMDW_SYMBOL
    ))
}

// TRLC-LINKS: REQ-TC-092
/// The processor family (ELF e_flags low byte, sharc_obj::EF_SHARC_*) all inputs share:
/// objects built for the ADSP-2146x and for SHARC+ (-mcpu) do not mix.
fn one_family(inputs: &[&Input]) -> Result<u32, LinkError> {
    let family = inputs
        .first()
        .map_or(EF_SHARC_2146X, |i| i.obj.flags & 0xFF);
    match inputs.iter().find(|i| i.obj.flags & 0xFF != family) {
        Some(bad) => err(format!(
            "{} is built for processor family {} (e_flags), {} for {family}: objects for different processors (-mcpu) cannot be linked together",
            bad.name,
            bad.obj.flags & 0xFF,
            inputs[0].name
        )),
        None => Ok(family),
    }
}

// TRLC-LINKS: REQ-TC-1466
/// The `e_flags` floating-format bits all inputs agree on: for C `double` and for
/// `long double`, each input whose interface depends on the format (a nonzero field,
/// sharc_obj::float_abi_flags) must have the same one; an input that depends on neither links
/// with any. The error names both inputs and their formats.
fn one_float_abi(inputs: &[&Input]) -> Result<u32, LinkError> {
    let fields = [
        ("double", EF_SHARC_DOUBLE_SHIFT, "-fdouble"),
        ("long double", EF_SHARC_LONG_DOUBLE_SHIFT, "-flong-double"),
    ];
    let mut agreed = 0;
    for (what, shift, opt) in fields {
        let code = |i: &Input| i.obj.flags >> shift & 3;
        let Some(first) = inputs.iter().find(|i| code(i) != 0) else {
            continue;
        };
        let bits = |i: &Input| {
            let (d, ld) = float_abi_of(i.obj.flags);
            if shift == EF_SHARC_DOUBLE_SHIFT {
                d
            } else {
                ld
            }
        };
        if let Some(bad) = inputs
            .iter()
            .find(|i| code(i) != 0 && code(i) != code(first))
        {
            return err(format!(
                "{} uses {}-bit {what} and {} {}-bit {what} (e_flags): objects compiled with \
                 different {opt} cannot be linked together",
                bad.name,
                bits(bad),
                first.name,
                bits(first)
            ));
        }
        agreed |= code(first) << shift;
    }
    Ok(agreed)
}

// TRLC-LINKS: REQ-TC-020, REQ-TC-132
fn link_selected(inputs: &[&Input], mem: &MemoryMap, opts: &Options) -> Result<Output, LinkError> {
    let family = one_family(inputs)?;
    let float_abi = one_float_abi(inputs)?;
    let (dm40, pm40) = wide_data(inputs);
    let mem = mem.for_data(dm40, pm40).map_err(|e| {
        LinkError(format!(
            "memory file, statements of a link with 40-bit data: {e}"
        ))
    })?;
    if dm40 || pm40 {
        needs_imdw_init(inputs)?;
    }
    let mut l = link::Linker::new(inputs, mem);
    l.pad_branches = family == EF_SHARC_PLUS;
    l.collect_globals()?;
    place_all(&mut l, mem).map_err(|e| wide_note(e, mem, dm40 || pm40))?;
    l.check_unpadded()?;
    l.check_wide_blocks()?;
    l.define_linker_symbols();
    l.relocate()?;
    let debug = l.non_allocated()?;
    let mut exe = l.output(debug, opts)?;
    exe.flags = family | float_abi;
    let map = map::MapFile {
        inputs,
        mem,
        outs: &l.outs,
    }
    .text(&exe);
    Ok(Output {
        exe,
        map,
        warnings: l.warnings,
    })
}

// TRLC-LINKS: REQ-TC-020
/// The placement phases: the `place`, `overlay` and `orphan` statements in turn.
fn place_all(l: &mut link::Linker, mem: &MemoryMap) -> Result<(), LinkError> {
    for pl in &mem.places {
        l.place(pl)?;
    }
    for ov in &mem.overlays {
        l.place_overlays(ov)?;
    }
    for o in &mem.orphans {
        l.place_orphans(o)?;
    }
    l.check_orphans()
}

// TRLC-LINKS: REQ-TC-1528
/// A placement error of a link with 40-bit data (`wide`), with the reason the other data has
/// less room there: the blocks that 40-bit data has to itself.
fn wide_note(e: LinkError, mem: &MemoryMap, wide: bool) -> LinkError {
    if !wide {
        return e;
    }
    let mut blocks: Vec<&str> = mem
        .regions
        .iter()
        .filter(|r| r.view == Width::W40)
        .map(|r| mem.memories[r.memory].name.as_str())
        .collect();
    blocks.dedup();
    LinkError(format!(
        "{}\nnote: this program has native 40-bit objects (sections .data40, .bss40, .pmdata40, \
         .pmbss40). They have {} to themselves ({}), so the stack and the other data share the \
         remaining blocks: make the 40-bit or the other data smaller, or give the linker a \
         memory file",
        e.0,
        if blocks.len() == 1 {
            "a memory block"
        } else {
            "memory blocks"
        },
        if blocks.is_empty() {
            "none in this memory file".to_string()
        } else {
            blocks.join(", ")
        }
    ))
}

#[cfg(test)]
mod tests;
