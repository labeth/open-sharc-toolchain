// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Assembly emission of a compiled module to `sharc-as` text (docs/architecture.md,
//! docs/abi.md).

use crate::mir::{self, MFunc};
use crate::wcet;
use sir::{InitWord, Module, Space};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Default data sections in emission order: section name, memory space, and optional
/// read-only flag (`None` for uninitialised objects).
const DEFAULT_SECTIONS: [(&str, Space, Option<bool>); 6] = [
    (".data", Space::Dm, Some(false)),
    (".rodata", Space::Dm, Some(true)),
    (".bss", Space::Dm, None),
    (".pmdata", Space::Pm, Some(false)),
    (".pmdata", Space::Pm, Some(true)),
    (".pmdata", Space::Pm, None),
];

// TRLC-LINKS: REQ-TC-052
/// Emits a whole module as assembly.
pub fn emit(m: &Module, funcs: &[MFunc]) -> String {
    emit_with(m, funcs, Records::default())
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-223
/// [`emit`] with the options that change what is written besides the code.
pub fn emit_with(m: &Module, funcs: &[MFunc], records: Records) -> String {
    let mut e = Emitter {
        s: String::new(),
        m,
        files: collect_loc_files(funcs),
        records,
        cur_sec: ".text",
        wcet_entries: Vec::new(),
        guard_recs: Vec::new(),
    };
    e.emit_module(funcs);
    e.s
}

/// What [`emit_with`] writes besides the code.
#[derive(Clone, Copy, Debug, Default)]
pub struct Records {
    /// `-fwcet-info`: also the loop bounds the compiler found itself, in `.wcet.loops`
    /// (crate::wcet).
    pub wcet_info: bool,
    /// `-fdata-sections`: each object in a section of its own (`.bss.name`), so the linker can
    /// distribute the data of one source over the memory blocks.
    pub data_sections: bool,
}

/// Stateful assembly emitter for one module.
struct Emitter<'a> {
    s: String,
    m: &'a Module,
    files: Vec<String>,
    records: Records,
    cur_sec: &'a str,
    wcet_entries: Vec<wcet::Entry>,
    guard_recs: Vec<wcet::GuardRec>,
}

impl<'a> Emitter<'a> {
    // TRLC-LINKS: REQ-TC-052, REQ-TC-223
    fn emit_module(&mut self, funcs: &[MFunc]) {
        emit_externs(&mut self.s, &self.m.externs);
        let preferred = funcs.iter().flat_map(|f| &f.prefer_pm).collect();
        emit_default_sections(
            &mut self.s,
            &self.m.globals,
            (self.records.data_sections, &preferred),
        );
        emit_named_sections(&mut self.s, &self.m.globals);
        emit_file_table(&mut self.s, &self.files);
        if !funcs.is_empty() || !self.m.asm.is_empty() {
            let _ = writeln!(self.s, "    .section .text;");
        }
        let mut wrappers: Vec<&MFunc> = Vec::new();
        for f in funcs {
            let wrapper = self.is_wrapper(f);
            let same = wrappers.iter().find(|first| first.insts == f.insts);
            if let Some(first) = same.filter(|_| wrapper) {
                self.emit_jump_to(f, &first.name);
                continue;
            }
            wrappers.extend(wrapper.then_some(f));
            self.emit_function(f);
        }
        self.emit_file_asm(funcs);
        emit_wcet_loops(&mut self.s, &self.wcet_entries);
        emit_wcet_guards(&mut self.s, &self.guard_recs);
        emit_lw_objects(&mut self.s, funcs);
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether `f` is a local function that only calls another one, so that it may be a jump
    /// to an identical one.
    fn is_wrapper(&self, f: &MFunc) -> bool {
        use mir::MI;
        let special = [
            !f.opt_size,
            f.export,
            f.interrupt,
            f.external_code,
            self.records.wcet_info,
        ];
        if special.contains(&true) || !crate::target::five_stage() {
            return false;
        }
        let forwards = |i: &MI| {
            matches!(
                i,
                MI::Mov(..) | MI::St(..) | MI::Call(_) | MI::RestoreRet(_)
            )
        };
        let returns = matches!(f.insts.last(), Some(MI::RestoreRet(_)));
        let calls = f.insts.iter().any(|i| matches!(i, MI::Call(_)));
        let only_calls = calls && f.insts.iter().all(forwards);
        let in_text = |fun: &sir::Function| {
            let section = fun.attrs.section.as_deref();
            section.is_none_or(|s| s == ".text" || s.starts_with(".text."))
        };
        returns && only_calls && self.m.func(&f.name).is_some_and(in_text)
    }

    // TRLC-LINKS: REQ-TC-052
    /// A jump to an identical local wrapper keeps its own address and
    /// transfers the caller's frame intact (PGR 4-16). They are compared after
    /// allocation, including linkage stores and the restore convention.
    fn emit_jump_to(&mut self, f: &MFunc, first: &str) {
        self.switch_code_section(f);
        self.emit_function_header(f);
        let _ = writeln!(self.s, "    JUMP {first};");
        let _ = writeln!(self.s, "    .size {}, . - {};", f.name, f.name);
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-223
    fn emit_function(&mut self, f: &MFunc) {
        crate::costdump::dump(f);
        self.switch_code_section(f);
        self.emit_function_header(f);
        let (entries, do_labels) = wcet::loops(f, self.records.wcet_info);
        self.wcet_entries.extend(entries);
        let (grecs, glabels) = wcet::guards(f);
        self.guard_recs.extend(grecs);
        for k in 0..f.insts.len() {
            self.emit_guard_labels(&glabels, k);
            self.emit_inst(f, (k, &do_labels));
        }
        self.emit_guard_labels(&glabels, f.insts.len());
        emit_fixup_stubs(&mut self.s, f);
        let _ = writeln!(self.s, "    .size {}, . - {};", f.name, f.name);
    }

    // TRLC-LINKS: REQ-TC-052
    fn switch_code_section(&mut self, f: &MFunc) {
        // `__attribute__((section("x")))`; split-off pieces (dagsplit) are not in the module
        // and stay in `.text`.
        let sec = self
            .m
            .func(&f.name)
            .and_then(|x| x.attrs.section.as_deref())
            .unwrap_or(".text");
        if sec != self.cur_sec {
            let _ = writeln!(self.s, "    .section {};", named_section(sec, true, false));
            self.cur_sec = sec;
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn emit_function_header(&mut self, f: &MFunc) {
        let bind = if f.export { ".global" } else { ".local" };
        let _ = writeln!(self.s, "    {} {};", bind, f.name);
        let _ = writeln!(self.s, "    .type {}, @function;", f.name);
        let _ = writeln!(self.s, "{}:", f.name);
    }

    // TRLC-LINKS: REQ-TC-223
    fn emit_guard_labels(&mut self, glabels: &BTreeMap<usize, Vec<String>>, k: usize) {
        for l in glabels.get(&k).into_iter().flatten() {
            let _ = writeln!(self.s, "{}:", l);
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-223
    fn emit_inst(&mut self, f: &MFunc, (k, do_labels): (usize, &BTreeMap<usize, String>)) {
        let i = &f.insts[k];
        if i.wcet_loop().is_some() {
            return;
        }
        if let mir::MI::Loc(p, l, c) = i {
            let n = self.files.iter().position(|x| x == p).unwrap() + 1;
            let _ = writeln!(self.s, "    .loc {} {} {};", n, l, c);
            return;
        }
        if !self.emit_mi_text(&f.name, i) {
            return;
        }
        if let Some(l) = do_labels.get(&k) {
            let _ = writeln!(self.s, "{}:", l);
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn emit_mi_text(&mut self, fname: &str, i: &mir::MI) -> bool {
        let t = i.asm(fname);
        if t.is_empty() {
            return false;
        }
        let _ = if matches!(i, mir::MI::Label(_)) {
            writeln!(self.s, "{}", t)
        } else {
            writeln!(self.s, "    {};", t)
        };
        true
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-1151, REQ-TC-1173
    fn emit_file_asm(&mut self, funcs: &[MFunc]) {
        // File-scope assembly, verbatim but for a lean fire shim's saves (REQ-TC-1151) and a
        // lean kernel call's (REQ-TC-1173).
        if self.cur_sec != ".text" && !self.m.asm.is_empty() {
            let _ = writeln!(self.s, "    .section .text;");
        }
        let lines = self.m.asm.iter().flat_map(|a| a.lines());
        let lines = lines.filter_map(|l| crate::clockk_call::trim(l, funcs));
        for l in lines.filter_map(|l| crate::clockk_shim::trim(l, funcs)) {
            let _ = writeln!(self.s, "{}", l);
        }
    }
}

// TRLC-LINKS: REQ-TC-052
fn emit_externs(s: &mut String, externs: &[sir::Extern]) {
    for e in externs {
        let n = match e {
            sir::Extern::Func(n, _) | sir::Extern::Data(n, _) => n,
        };
        let _ = writeln!(s, "    .extern {};", n);
    }
}

// TRLC-LINKS: REQ-TC-052
fn global_in_default_section(g: &sir::Global, sp: Space, init: Option<bool>) -> bool {
    let matches_init = init.map_or(g.init.is_none(), |ro| g.init.is_some() && g.readonly == ro);
    let placed = g.section.is_some() || g.wide;
    !placed && g.space == sp && matches_init
}

// TRLC-LINKS: REQ-TC-052
/// The objects without a section of their own; with `own` (`-fdata-sections`) each in the
/// section `NAME.object` of its kind. The linker may put the arrays of `preferred` into
/// program memory.
fn emit_default_sections(
    s: &mut String,
    globals: &[sir::Global],
    (own, preferred): (bool, &BTreeSet<&String>),
) {
    for (sec, sp, init) in DEFAULT_SECTIONS {
        let (auto, gs): (Vec<_>, Vec<_>) = globals
            .iter()
            .filter(|g| global_in_default_section(g, sp, init))
            .partition(|g| sp == Space::Dm && g.words > 1 && preferred.contains(&g.name));
        // Like .pmdata, use loadable zero words: crt0 clears only the contiguous .bss.
        emit_own_sections(s, ".data.autopm", &auto);
        if own {
            emit_own_sections(s, sec, &gs);
        } else {
            emit_section(s, sec, &gs);
        }
    }
    emit_wide_sections(s, globals);
}

// TRLC-LINKS: REQ-TC-052
/// Each of `globals` in a section `prefix.object`.
fn emit_own_sections(s: &mut String, prefix: &str, globals: &[&sir::Global]) {
    for g in globals {
        emit_section(
            s,
            &quote_section_name(&format!("{prefix}.{}", g.name)),
            &[*g],
        );
    }
}

/// The sections of the native 40-bit objects: name with its `.section` operands, memory
/// space, initialised.
const WIDE_SECTIONS: [(&str, Space, bool); 4] = [
    (".data40, \"aw\", ep40", Space::Dm, true),
    (".bss40, \"awb\", ep40", Space::Dm, false),
    (".pmdata40, \"aw\", pm40", Space::Pm, true),
    (".pmbss40, \"awb\", pm40", Space::Pm, false),
];

// TRLC-LINKS: REQ-TC-1527
/// The native 40-bit objects (`Global::wide`), in sections of 48-bit words the linker places
/// in a block of 40-bit data (REQ-TC-1528); a `section` attribute on one is not honoured.
fn emit_wide_sections(s: &mut String, globals: &[sir::Global]) {
    for (sec, sp, init) in WIDE_SECTIONS {
        let of = |g: &&sir::Global| g.wide && g.space == sp && g.init.is_some() == init;
        let gs: Vec<_> = globals.iter().filter(of).collect();
        emit_section(s, sec, &gs);
    }
}

// TRLC-LINKS: REQ-TC-052
fn emit_named_sections(s: &mut String, globals: &[sir::Global]) {
    // Objects placed by `__attribute__((section("x")))`, by section in order of appearance.
    let mut named: Vec<&str> = Vec::new();
    let named_gs = globals.iter().filter(|g| !g.wide);
    for n in named_gs.filter_map(|g| g.section.as_deref()) {
        if !named.contains(&n) {
            named.push(n);
        }
    }
    for n in named {
        let gs: Vec<_> = globals
            .iter()
            .filter(|g| g.section.as_deref() == Some(n) && !g.wide)
            .collect();
        emit_named_section(s, n, &gs);
    }
}

// TRLC-LINKS: REQ-TC-052
fn loc_file(i: &mir::MI) -> Option<&String> {
    match i {
        mir::MI::Loc(p, ..) if i.wcet_loop().is_none() => Some(p),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-052
fn collect_loc_files(funcs: &[MFunc]) -> Vec<String> {
    // Line table files (`.file N "path"`, numbered from 1).
    let mut files = Vec::new();
    for p in funcs.iter().flat_map(|f| &f.insts).filter_map(loc_file) {
        if !files.contains(p) {
            files.push(p.clone());
        }
    }
    files
}

// TRLC-LINKS: REQ-TC-052
fn emit_file_table(s: &mut String, files: &[String]) {
    for (k, p) in files.iter().enumerate() {
        let _ = writeln!(
            s,
            "    .file {} \"{}\";",
            k + 1,
            p.replace('\\', "\\\\").replace('"', "\\\"")
        );
    }
}

/// The section of the objects that long-word moves address (sharc-ld checks it).
pub const LW_SECTION: &str = ".sharc.lw";

// TRLC-LINKS: REQ-TC-1533
/// Whether `mi` is, or bundles, a long-word move of PX.
fn has_lw(mi: &mir::MI) -> bool {
    match mi {
        mir::MI::Multi(v) => v.iter().any(has_lw),
        m => m.is_lw(),
    }
}

// TRLC-LINKS: REQ-TC-1533
/// The globals that the long-word moves of `funcs` may address, one address a word in the
/// non-allocated section `.sharc.lw`: the long-word modifier does not apply to external
/// memory, and only the linker knows where a memory description puts an object.
fn emit_lw_objects(s: &mut String, funcs: &[MFunc]) {
    let objects: BTreeSet<&String> = funcs
        .iter()
        .filter(|f| f.insts.iter().any(has_lw))
        .flat_map(|f| &f.lw_objects)
        .collect();
    if objects.is_empty() {
        return;
    }
    let _ = writeln!(s, "    .section {LW_SECTION}, \"\", nw32;");
    for g in objects {
        let _ = writeln!(s, "    .word {g};");
    }
}

// TRLC-LINKS: REQ-TC-223
/// Loop bounds for timing analysis (sharc-wcet): header address, max, min per loop.
fn emit_wcet_loops(s: &mut String, wcet_entries: &[wcet::Entry]) {
    if wcet_entries.is_empty() {
        return;
    }
    let _ = writeln!(s, "    .section .wcet.loops, \"\", nw32;");
    for (l, max, min) in wcet_entries {
        let _ = writeln!(s, "    .word {}, {}, {};", l, max, min);
    }
}

// TRLC-LINKS: REQ-TC-223
/// Versioning guards for timing analysis: fallback and test blocks per guard.
fn emit_wcet_guards(s: &mut String, guard_recs: &[wcet::GuardRec]) {
    if guard_recs.is_empty() {
        return;
    }
    let _ = writeln!(s, "    .section .wcet.guards, \"\", nw32;");
    for r in guard_recs {
        let _ = writeln!(s, "    .word {};", r.join(", "));
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-056
/// The stubs of the [`mir::Comp::Fixup`] calls of `f`, after its body: one per distinct label
/// (copies of a loop body with the same registers share it).
fn emit_fixup_stubs(s: &mut String, f: &MFunc) {
    let parts = f.insts.iter().flat_map(|i| match i {
        mir::MI::Multi(v) => v.iter().collect::<Vec<_>>(),
        o => vec![o],
    });
    let stubs = parts.filter_map(|i| match i {
        mir::MI::Comp(_, mir::Comp::Fixup(k, d, a)) => Some((*k, *d, a.as_slice())),
        _ => None,
    });
    let mut done = BTreeSet::new();
    for site in stubs {
        if done.insert(mir::fixup_label(&f.name, site)) {
            write_lines(s, &mir::fixup_stub(&f.name, site));
        }
    }
}

// TRLC-LINKS: REQ-TC-056
/// Assembly lines as the function emitter writes them: labels (ending in `:`) at the left
/// margin, instructions indented and terminated by `;`.
fn write_lines(s: &mut String, lines: &[String]) {
    for l in lines {
        let _ = if l.ends_with(':') {
            writeln!(s, "{}", l)
        } else {
            writeln!(s, "    {};", l)
        };
    }
}

// TRLC-LINKS: REQ-TC-052
/// The objects `gs` in section `sec` (nothing if there are none).
fn emit_section(s: &mut String, sec: &str, gs: &[&sir::Global]) {
    if gs.is_empty() {
        return;
    }
    let _ = writeln!(s, "    .section {};", sec);
    gs.iter().for_each(|g| emit_global(s, g));
}

// TRLC-LINKS: REQ-TC-052
fn quote_section_name(name: &str) -> String {
    let plain = name.chars().next().is_some_and(|c| !c.is_ascii_digit())
        && name.chars().all(sharc_as::lex::is_ident_char);
    if plain {
        name.to_string()
    } else {
        format!("\"{}\"", name.replace('\\', "\\\\").replace('"', "\\\""))
    }
}

// TRLC-LINKS: REQ-TC-052
/// The `.section` operands of a section named by `__attribute__((section("x")))`: the name,
/// quoted unless it is one assembler name, and the flags and view of code (`code`) or data
/// when the name alone would give the assembler's other kind (GCC takes any name: a function
/// in `mycode` or `seg_pmco`, data in `.text.tab`). `zero`: the data are all zero words.
fn named_section(name: &str, code: bool, zero: bool) -> String {
    let mut op = quote_section_name(name);
    let by_name = sharc_as::asm::section_flags_by_name(name);
    let needs_data = by_name.exec || (by_name.nobits && !zero);
    if code && !by_name.exec {
        op.push_str(", \"ax\", pm48");
    } else if !code && needs_data {
        op.push_str(", \"aw\", nw32");
    }
    op
}

// TRLC-LINKS: REQ-TC-052
/// The objects `gs`, all placed by `__attribute__((section(name)))`.
fn emit_named_section(s: &mut String, name: &str, gs: &[&sir::Global]) {
    let zero = gs.iter().all(|g| g.init.is_none());
    let _ = writeln!(s, "    .section {};", named_section(name, false, zero));
    for g in gs {
        emit_global(s, g);
    }
}

// TRLC-LINKS: REQ-TC-052
/// One object: its symbol, then its initial words or its size in zero words.
fn emit_global(s: &mut String, g: &sir::Global) {
    let bind = if g.export { ".global" } else { ".local" };
    let _ = writeln!(s, "    {} {};", bind, g.name);
    let _ = writeln!(s, "    .type {}, @object;", g.name);
    if g.align > 1 {
        // An object with a 40-bit float in it: an even address (docs/abi.md).
        let _ = writeln!(s, "    .align {};", g.align);
    }
    let _ = writeln!(s, "{}:", g.name);
    match &g.init {
        None => {
            let _ = writeln!(s, "    .space {};", g.words.max(1));
        }
        Some(ws) => ws.iter().for_each(|w| emit_init_word(s, w)),
    }
    let _ = writeln!(s, "    .size {}, {};", g.name, g.words.max(1));
}

// TRLC-LINKS: REQ-TC-052
/// One initial word of an object: a value, or an address with an optional offset.
fn emit_init_word(s: &mut String, w: &InitWord) {
    let _ = match w {
        InitWord::Word(v) => writeln!(s, "    .word 0x{:X};", v),
        // a 40-bit value in bits 47-8 of the 48-bit memory word (PGR 7-20)
        InitWord::Wide(v) => writeln!(s, "    .word 0x{:X};", v << 8),
        InitWord::Addr(n, 0) => writeln!(s, "    .word {};", n),
        InitWord::Addr(n, o) => writeln!(s, "    .word {} + {};", n, o),
    };
}
