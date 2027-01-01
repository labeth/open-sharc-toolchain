// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Final-link collection for the compiler's packed `.text`. Node zero represents
//! everything retained unconditionally, including assembly, vectors and data.

use sharc_isa::{decode, Kind, Space, Target};
use sharc_ld::Input;
use sharc_obj::{Bind, Object, Reloc, Section, SymKind, SymSection, Symbol, Width};
use std::collections::BTreeMap;

struct Text {
    section: SymSection,
    owner: Vec<usize>, // graph node per instruction
}

impl Text {
    // TRLC-LINKS: REQ-TC-1644
    fn node(&self, section: SymSection, offset: i64) -> usize {
        if section == self.section {
            return self.owner.get(offset as usize).copied().unwrap_or(0);
        }
        0
    }

    // TRLC-LINKS: REQ-TC-1644
    fn target(&self, obj: &Object, r: &Reloc) -> usize {
        let sym = &obj.symbols[r.sym];
        self.node(sym.section, i64::from(sym.value) + r.addend)
    }
}

/// Only a complete partition by sized functions is safe to move. Leave mixed
/// assembly, explicitly placed code, VISA and DWARF line programs intact.
// TRLC-LINKS: REQ-TC-1644
fn functions(input: &Input, edges: &mut Vec<Vec<usize>>) -> Option<Text> {
    let obj = &input.obj;
    let i = text_section(input)?;
    let words = &obj.sections[i].data;
    let section = SymSection::Sec(i);
    let funcs = function_symbols(obj, section);
    let mut owner = Vec::new();
    let mut handlers = Vec::new();
    for (n, f) in funcs.iter().enumerate() {
        let (start, end) = (owner.len(), f.value.checked_add(f.size)? as usize);
        if f.value as usize != start || f.size == 0 || end > words.len() {
            return None;
        }
        let node = edges.len() + n;
        if returns_from_interrupt(&words[start..end])? {
            handlers.push(node);
        }
        owner.resize(end, node);
    }
    if owner.len() != words.len() {
        return None;
    }
    edges.resize_with(edges.len() + funcs.len(), Vec::new);
    edges[0].extend(handlers);
    Some(Text { section, owner })
}

// TRLC-LINKS: REQ-TC-1644
/// The function symbols of `section` by address.
fn function_symbols(obj: &Object, section: SymSection) -> Vec<&Symbol> {
    let mut funcs: Vec<_> = obj
        .symbols
        .iter()
        .filter(|s| s.section == section && s.kind == SymKind::Func)
        .collect();
    funcs.sort_by_key(|s| s.value);
    funcs
}

// TRLC-LINKS: REQ-TC-1644
/// The index of the section `.text`, if the compiler wrote the object and its records are
/// whole.
fn text_section(input: &Input) -> Option<usize> {
    let sections = &input.obj.sections;
    let assembly = [".s", ".asm"].iter().any(|e| input.name.ends_with(e));
    if assembly || sections.iter().any(|s| s.name.starts_with(".debug")) {
        return None;
    }
    let i = sections.iter().position(|s| s.name == ".text")?;
    let sec = &sections[i];
    if !sec.flags.exec || sec.width != Width::W48 || sec.data.is_empty() {
        return None;
    }
    let broken = |s: &Section| {
        record_size(s).is_some_and(|width| !s.data.len().is_multiple_of(width))
            || s.relocs.iter().any(|r| r.offset >= s.size)
    };
    (!sections.iter().any(broken)).then_some(i)
}

// TRLC-LINKS: REQ-TC-1644
/// Whether the function `code` is an interrupt handler; `None` if it cannot move on its own.
fn returns_from_interrupt(code: &[u64]) -> Option<bool> {
    let mut handler = false;
    for (pc, &word) in code.iter().enumerate() {
        match decode(word, Space::Isa).ok()?.kind {
            Kind::Return { rti: true, .. } => handler = true,
            // Same-section relative branches are already encoded, not relocated.
            Kind::Branch {
                target: Target::Rel(d),
                ..
            }
            | Kind::Cjump(Target::Rel(d))
                if pc.wrapping_add_signed(d as isize) >= code.len() =>
            {
                return None;
            }
            _ => {}
        }
    }
    Some(handler)
}

// TRLC-LINKS: REQ-TC-1644
fn record_size(sec: &Section) -> Option<usize> {
    match sec.name.as_str() {
        ".wcet.loops" if !sec.flags.alloc => Some(3),
        ".wcet.guards" if !sec.flags.alloc => Some(4),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1644
pub(super) fn collect(inputs: &mut [Input], lazy: &[Input], entry: Option<&str>) {
    let mut edges = vec![Vec::new()];
    let texts: Vec<_> = inputs
        .iter()
        .map(|i| {
            functions(i, &mut edges).unwrap_or(Text {
                section: SymSection::Abs,
                owner: Vec::new(),
            })
        })
        .collect();
    let globals = global_nodes(inputs, &texts, &mut edges[0]);
    let Some(&root) = entry.and_then(|e| globals.get(e)) else {
        // The linker falls back to the first output code section in placement order.
        return;
    };
    edges[0].push(root);
    // A selected library member can call back into the program.
    let wanted = lazy
        .iter()
        .flat_map(|i| &i.obj.symbols)
        .filter(|s| s.section == SymSection::Undef);
    edges[0].extend(wanted.filter_map(|s| globals.get(s.name.as_str())));
    for (input, text) in inputs.iter().zip(&texts) {
        add_references(&input.obj, text, (&globals, &mut edges));
    }
    let live = reachable(&edges);
    for (input, text) in inputs.iter_mut().zip(texts) {
        if text.owner.iter().any(|&n| !live[n]) {
            compact(&mut input.obj, &text, &live);
        }
    }
}

// TRLC-LINKS: REQ-TC-1644
/// The node each global symbol is defined in. Duplicate definitions are all kept, for the
/// linker's weak/strong rules and errors.
fn global_nodes<'a>(
    inputs: &'a [Input],
    texts: &[Text],
    kept: &mut Vec<usize>,
) -> BTreeMap<&'a str, usize> {
    let mut globals = BTreeMap::new();
    let symbols = inputs
        .iter()
        .zip(texts)
        .flat_map(|(input, text)| input.obj.symbols.iter().map(move |s| (s, text)));
    let defined = |s: &Symbol| s.bind != Bind::Local && s.section != SymSection::Undef;
    for (s, text) in symbols.filter(|(s, _)| defined(s)) {
        let node = text.node(s.section, s.value.into());
        if let Some(other) = globals.insert(s.name.as_str(), node) {
            kept.extend([other, node]);
        }
    }
    globals
}

// TRLC-LINKS: REQ-TC-1644
/// An edge for each relocation of `obj` outside the records about functions.
fn add_references(
    obj: &Object,
    text: &Text,
    (globals, edges): (&BTreeMap<&str, usize>, &mut [Vec<usize>]),
) {
    let sections = obj.sections.iter().enumerate();
    let relocs = sections
        .filter(|(_, s)| record_size(s).is_none())
        .flat_map(|(i, s)| s.relocs.iter().map(move |r| (i, r)));
    for (i, r) in relocs {
        let from = text.node(SymSection::Sec(i), r.offset.into());
        let s = &obj.symbols[r.sym];
        if s.section == SymSection::Undef {
            edges[from].extend(globals.get(s.name.as_str()));
        } else {
            edges[from].push(text.target(obj, r));
        }
    }
}

// TRLC-LINKS: REQ-TC-1644
/// The nodes reached from node zero.
fn reachable(edges: &[Vec<usize>]) -> Vec<bool> {
    let mut live = vec![false; edges.len()];
    let mut pending = vec![0];
    while let Some(n) = pending.pop() {
        if !std::mem::replace(&mut live[n], true) {
            pending.extend(&edges[n]);
        }
    }
    live
}

/// Prefix counts map old word boundaries (including one-past-end) to new ones.
// TRLC-LINKS: REQ-TC-1644
fn retain_words(sec: &mut Section, owner: &[usize], live: &[bool]) -> Vec<u32> {
    let mut pos = vec![0u32];
    sec.data.retain(|_| {
        let i = pos.len() - 1;
        let keep = live[owner[i]];
        pos.push(pos[i] + u32::from(keep));
        keep
    });
    sec.size = sec.data.len() as u32;
    sec.relocs.retain_mut(|r| {
        let i = r.offset as usize;
        r.offset = pos[i];
        live[owner[i]]
    });
    pos
}

// TRLC-LINKS: REQ-TC-1644
fn compact(obj: &mut Object, text: &Text, live: &[bool]) {
    let SymSection::Sec(index) = text.section else {
        return;
    };
    let pos = retain_words(&mut obj.sections[index], &text.owner, live);
    for i in 0..obj.sections.len() {
        retain_records(obj, text, (i, live));
    }
    let used = move_addends(obj, text, &pos);
    // Lazy selection reads the undefined symbol table, not the relocation list.
    let kept = |(i, s): (usize, &Symbol)| {
        used[i]
            || if s.section == text.section && s.kind != SymKind::Section {
                live[text.node(s.section, s.value.into())]
            } else {
                s.section != SymSection::Undef
            }
    };
    let kept: Vec<bool> = obj.symbols.iter().enumerate().map(kept).collect();
    for s in &mut obj.symbols {
        if s.section == text.section && s.kind != SymKind::Section {
            s.value = moved(&pos, s.value.into()) as u32;
        }
    }
    retain_symbols(obj, &kept);
}

// TRLC-LINKS: REQ-TC-1644
/// Moves the targets of the relocations into `text`; the symbols that relocations use.
fn move_addends(obj: &mut Object, text: &Text, pos: &[u32]) -> Vec<bool> {
    let mut used = vec![false; obj.symbols.len()];
    for r in obj.sections.iter_mut().flat_map(|s| &mut s.relocs) {
        used[r.sym] = true;
        let s = &obj.symbols[r.sym];
        if s.section == text.section {
            let base = i64::from(s.value);
            r.addend = moved(pos, base + r.addend) - moved(pos, base);
        }
    }
    used
}

// TRLC-LINKS: REQ-TC-1644
/// Keeps the marked symbols and renumbers them in the relocations.
fn retain_symbols(obj: &mut Object, kept: &[bool]) {
    let mut remap = Vec::new();
    let mut count = 0;
    obj.symbols.retain(|_| {
        let keep = kept[remap.len()];
        remap.push(count);
        count += usize::from(keep);
        keep
    });
    for r in obj.sections.iter_mut().flat_map(|s| &mut s.relocs) {
        r.sym = remap[r.sym];
    }
}

// TRLC-LINKS: REQ-TC-1644
/// The new place of word `off`, by the prefix counts of [`retain_words`]. Local addresses
/// usually target the section symbol plus a word addend.
fn moved(pos: &[u32], off: i64) -> i64 {
    pos.get(off as usize).map_or(off, |&v| i64::from(v))
}

// TRLC-LINKS: REQ-TC-1644
/// Drops the records of section `i` about dead functions, if it holds records. The first word
/// identifies the owner; a guard's second address may be the exclusive end of the function.
fn retain_records(obj: &mut Object, text: &Text, (i, live): (usize, &[bool])) {
    let sec = &obj.sections[i];
    let Some(width) = record_size(sec) else {
        return;
    };
    let mut owner = vec![0; sec.data.len()];
    for r in &sec.relocs {
        let k = r.offset as usize;
        if k.is_multiple_of(width) {
            owner[k..k + width].fill(text.target(obj, r));
        }
    }
    retain_words(&mut obj.sections[i], &owner, live);
}
