// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! VISA relaxation (instruction sizes and label offsets) and the DWARF line table.

use super::{Assembler, Def, Item, Loc, Put, Sec};
use crate::parse::{self, Ctx};
use sharc_isa::{Kind, Space};
use sharc_obj::debug::{write_line_program, Row, Sequence, DEBUG_LINE};
use sharc_obj::*;
use std::collections::HashMap;

/// The file names of the line table: those of `.file`, then the sources of `-g`.
struct FileNames {
    names: Vec<String>,
    auto: HashMap<String, u32>,
}

impl FileNames {
    // TRLC-LINKS: REQ-TC-012
    /// The file number of an assembly source (added on first use).
    fn auto_file(&mut self, file: &str) -> u32 {
        if let Some(&f) = self.auto.get(file) {
            return f;
        }
        self.names.push(file.to_string());
        let f = self.names.len() as u32;
        self.auto.insert(file.to_string(), f);
        f
    }
}

/// The labels of a section by item index, and the item sizes of the previous round.
struct Relax {
    si: usize,
    labels: Vec<(String, usize)>,
    sizes: Vec<u32>,
}

impl Assembler {
    // TRLC-LINKS: REQ-TC-010
    /// Size of an item in its section's words, at offset `off` (section `si`, item `k`).
    fn item_size(&self, (si, k, off): (usize, usize, u32), it: &Put) -> u32 {
        match &it.item {
            Item::Insn(toks, _) => {
                let ev = self.ev_at(Some((si, off)), it.at);
                let cx = Ctx {
                    env: &ev,
                    sec: si,
                    off: off as i64,
                    allow_undef: true,
                    layout: true,
                    space: Space::Visa,
                    long_only: self.visa_long || self.long_items.contains(&(si, k)),
                    cpu: self.cpu,
                };
                parse::assemble(toks, &cx)
                    .map(|a| a.size as u32)
                    .unwrap_or(3)
            }
            Item::Data { exprs, .. } => exprs.len() as u32,
            Item::Float(v) => v.len() as u32,
            Item::Raw(w) => w.len() as u32,
            Item::Fill { n, .. } => *n,
            Item::Align(a) => (a - off % a) % a,
        }
    }

    // ENGMODEL-LINKS: STATE-AS-RELAXING
    // TRLC-LINKS: REQ-TC-010
    /// VISA relaxation: give every instruction the shortest form its operands allow, with
    /// label offsets that follow the sizes. Starts from 48-bit forms; iterates until the
    /// layout is stable (after 16 rounds sizes may only grow, which guarantees termination).
    pub fn relax(&mut self) {
        for si in 0..self.secs.len() {
            if self.is_visa(si) {
                self.relax_section(si);
            }
        }
        self.check_early();
    }

    // ENGMODEL-LINKS: SM-TC-AS-RELAX, STATE-AS-RELAX-STABLE, TR-AS-RELAX-FREE-ROUND, TR-AS-RELAX-START-GROW, TR-AS-RELAX-GROW-ROUND, TR-AS-RELAX-ROUND-LIMIT, TR-AS-RELAX-FREE-FIXED, TR-AS-RELAX-GROW-FIXED
    // TRLC-LINKS: REQ-TC-010
    fn relax_section(&mut self, si: usize) {
        let labels: Vec<(String, usize)> = self
            .label_items
            .iter()
            .filter(|(_, (s, _))| *s == si)
            .map(|(n, (_, i))| (n.clone(), *i))
            .collect();
        let mut r = Relax {
            si,
            labels,
            sizes: Vec::new(),
        };
        for round in 0..64 {
            if !self.relax_round(&mut r, round) {
                break;
            }
        }
    }

    // ENGMODEL-LINKS: EVT-SM-AS-LAYOUT-CHANGED, EVT-SM-AS-LAYOUT-STABLE
    // TRLC-LINKS: REQ-TC-010
    /// One round of relaxation; true if anything changed.
    fn relax_round(&mut self, r: &mut Relax, round: usize) -> bool {
        let (new_sizes, offs) = self.layout(r, round);
        let marked = self.mark_loop_tails(r.si, &offs);
        let items = &self.secs[r.si].items;
        let moved = items.iter().zip(&offs).any(|(it, o)| it.off != *o);
        let changed = marked || new_sizes != r.sizes || moved;
        r.sizes = new_sizes;
        self.apply_layout(r, &offs);
        changed
    }

    // ENGMODEL-LINKS: STATE-AS-RELAX-FREE, STATE-AS-RELAX-GROW
    // TRLC-LINKS: REQ-TC-010
    /// Item sizes and offsets (and the end) of this round.
    fn layout(&self, r: &Relax, round: usize) -> (Vec<u32>, Vec<u32>) {
        let items = &self.secs[r.si].items;
        let mut new_sizes = Vec::with_capacity(items.len());
        let mut off = 0u32;
        let mut offs = Vec::with_capacity(items.len() + 1);
        for (k, it) in items.iter().enumerate() {
            offs.push(off);
            let mut sz = self.item_size((r.si, k, off), it);
            if round >= 16 {
                sz = sz.max(r.sizes.get(k).copied().unwrap_or(0));
            }
            new_sizes.push(sz);
            off += sz;
        }
        offs.push(off);
        (new_sizes, offs)
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-033, REQ-TC-130
    /// Loop tails: the last four instructions of each DO body (eleven on SHARC+, PRM 4-42)
    /// stay 48-bit; true if one was newly marked.
    fn mark_loop_tails(&mut self, si: usize, offs: &[u32]) -> bool {
        let n = self.secs[si].items.len();
        let tails: Vec<usize> = (0..n).flat_map(|k| self.loop_tail(si, k, offs)).collect();
        let mut marked = false;
        for j in tails {
            marked |= self.long_items.insert((si, j));
        }
        marked
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-033, REQ-TC-130
    /// The last four (SHARC+: eleven) instructions of the body of a DO at item `k` (none if
    /// `k` is no DO with a known end).
    fn loop_tail(&self, si: usize, k: usize, offs: &[u32]) -> Vec<usize> {
        let items = &self.secs[si].items;
        let Item::Insn(toks, _) = &items[k].item else {
            return Vec::new();
        };
        let ev = self.ev_at(Some((si, offs[k])), items[k].at);
        let cx = Ctx {
            env: &ev,
            sec: si,
            off: offs[k] as i64,
            allow_undef: true,
            layout: true,
            space: Space::Visa,
            long_only: true,
            cpu: self.cpu,
        };
        let rel = match parse::assemble(toks, &cx) {
            Ok(a) if a.reloc.is_none() => match a.insn.kind {
                Kind::Do { rel, .. } => rel,
                _ => 0,
            },
            _ => 0,
        };
        if rel <= 0 {
            return Vec::new();
        }
        let end = offs[k] + rel as u32;
        let Some(e) = offs[..items.len()].iter().position(|&o| o == end) else {
            return Vec::new();
        };
        let insns: Vec<usize> = (k + 1..=e)
            .filter(|&j| matches!(items[j].item, Item::Insn(..)))
            .collect();
        let tail = if self.cpu.core() == sharc_isa::target::Core::SharcPlus {
            11
        } else {
            4
        };
        insns.iter().rev().take(tail).copied().collect()
    }

    // TRLC-LINKS: REQ-TC-010
    /// Item offsets, section size and label offsets of this round.
    fn apply_layout(&mut self, r: &Relax, offs: &[u32]) {
        let s = &mut self.secs[r.si];
        for (it, o) in s.items.iter_mut().zip(offs) {
            it.off = *o;
        }
        s.sec.size = *offs.last().unwrap();
        for (n, idx) in &r.labels {
            let d = Def::Label {
                sec: r.si,
                off: offs[*idx],
            };
            self.defs.insert(n.clone(), d);
        }
    }

    // TRLC-LINKS: REQ-TC-012
    /// The source position of an instruction: its `.loc`, or with `-g` its assembly line.
    fn row_pos(
        &self,
        (l, src): (&Loc, &Option<(u32, u32, u32)>),
        files: &mut FileNames,
    ) -> Option<(u32, u32, u32)> {
        match src {
            Some(p) => Some(*p),
            None if self.debug => Some((files.auto_file(&l.file), l.line as u32, 0)),
            None => None,
        }
    }

    // TRLC-LINKS: REQ-TC-012
    /// The line rows of a code section (a row where the position changes).
    fn line_rows(&self, s: &Sec, files: &mut FileNames) -> Vec<Row> {
        let mut rows: Vec<Row> = Vec::new();
        for it in &s.items {
            let Item::Insn(_, src) = &it.item else {
                continue;
            };
            let Some((file, line, col)) = self.row_pos((&it.l, src), files) else {
                continue;
            };
            if rows
                .last()
                .is_some_and(|r| (r.file, r.line, r.col) == (file, line, col))
            {
                continue;
            }
            rows.push(Row {
                off: it.off,
                file,
                line,
                col,
            });
        }
        rows
    }

    // TRLC-LINKS: REQ-TC-012
    /// DWARF line table from `.loc` (or, with `-g`, the assembly source lines): one sequence
    /// per code section, relocated against its section symbol (index = section index).
    pub(super) fn line_info(&self, obj: &mut Object) {
        let max = self.files.keys().max().copied().unwrap_or(0);
        let mut files = FileNames {
            names: (1..=max)
                .map(|n| self.files.get(&n).cloned().unwrap_or_else(|| "?".into()))
                .collect(),
            auto: HashMap::new(),
        };
        let mut seqs = Vec::new();
        for (si, s) in self.secs.iter().enumerate() {
            let rows = if s.sec.flags.exec {
                self.line_rows(s, &mut files)
            } else {
                Vec::new()
            };
            if !rows.is_empty() {
                seqs.push(Sequence {
                    sym: si,
                    rows,
                    end: s.sec.size,
                });
            }
        }
        if seqs.is_empty() {
            return;
        }
        let (bytes, relocs) = write_line_program(&files.names, &seqs);
        let mut sec = Section::new(DEBUG_LINE, Width::W8, SecFlags::default());
        sec.size = bytes.len() as u32;
        sec.data = bytes.into_iter().map(u64::from).collect();
        sec.relocs = relocs;
        obj.sections.push(sec);
    }
}
