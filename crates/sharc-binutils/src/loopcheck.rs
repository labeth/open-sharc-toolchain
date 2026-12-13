// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! Hardware-loop restriction and system-register effect-latency check over the code sections of
//! an object or executable, with the rules of `sharc_as::loops` (PGR 4-54..4-75) and
//! `sharc_as::hazards` (PGR A-31..A-35, 4-52, 4-109), and the ABI facts of
//! [`crate::abicheck`].

use sharc_as::loops::{check_cpu, from_tinsn, Dest, Finding, LInsn};
use sharc_isa::target::{decode, Cpu};
use sharc_isa::{Kind, Space};
use sharc_obj::*;
use std::collections::HashMap;

/// One code section being decoded.
struct SecCode<'a> {
    o: &'a Object,
    si: usize,
    s: &'a Section,
    rel: HashMap<u32, &'a Reloc>,
}

impl SecCode<'_> {
    // TRLC-LINKS: REQ-TC-130
    /// The processor of the object (ELF `e_flags`); the ADSP-2146x if not known.
    fn cpu(&self) -> Cpu {
        Cpu::from_elf_flags(self.o.flags).unwrap_or_default()
    }

    // TRLC-LINKS: REQ-TC-033
    fn visa(&self) -> bool {
        self.s.width == Width::W16
    }

    // TRLC-LINKS: REQ-TC-033
    /// The word at parcel `p` and its size in parcels if known (ISA: 1; VISA: from decoding).
    fn word_at(&self, p: usize) -> (u64, Option<usize>) {
        if !self.visa() {
            return (self.s.data[p], Some(1));
        }
        let mut f = 0u64;
        for j in 0..3 {
            f |= self.s.data.get(p + j).copied().unwrap_or(0) << (32 - 16 * j);
        }
        (f, None)
    }

    // TRLC-LINKS: REQ-TC-033
    /// The instructions of the section (undecodable parcels skipped).
    fn code(&self) -> Vec<LInsn> {
        let space = if self.visa() { Space::Visa } else { Space::Isa };
        let mut code: Vec<LInsn> = Vec::new();
        let mut p = 0usize;
        while p < self.s.data.len() {
            let (w, n) = self.word_at(p);
            let Ok(insn) = decode(w, space, self.cpu()) else {
                p += 1;
                continue;
            };
            let size = n.unwrap_or(insn.size() as usize);
            let mut x = from_tinsn(self.s.addr + p as u32, size as u32, &insn);
            self.fix_target(p, &mut x);
            code.push(x);
            p += size;
        }
        code
    }

    // TRLC-LINKS: REQ-TC-033
    /// Relocatable objects: targets from the relocation (section symbol + addend); an absolute
    /// branch target is not known.
    fn fix_target(&self, p: usize, x: &mut LInsn) {
        if let Some(r) = self.rel.get(&(p as u32)) {
            return self.reloc_target(r, x);
        }
        let abs_branch = matches!(
            x.insn.kind,
            Kind::Branch {
                target: sharc_isa::Target::Abs(_),
                ..
            }
        );
        if self.o.kind == ObjKind::Relocatable && abs_branch {
            x.dest = Dest::Unknown;
        }
    }

    // TRLC-LINKS: REQ-TC-033
    fn reloc_target(&self, r: &Reloc, x: &mut LInsn) {
        let sym = &self.o.symbols[r.sym];
        let t = match sym.section {
            SymSection::Sec(k) if k == self.si => {
                Dest::Addr((sym.value as i64 + r.addend) as u32 + self.s.addr)
            }
            _ => Dest::Outside,
        };
        if matches!(x.insn.kind, Kind::Do { .. }) {
            x.loop_end = Some(match t {
                Dest::Addr(a) => Some(a),
                _ => None,
            });
        } else if x.dest != Dest::None {
            x.dest = t;
        }
    }

    // TRLC-LINKS: REQ-TC-033
    /// The loop, hazard and ABI findings (`exempt`: the object's exempt ranges).
    fn findings(&self, code: &[LInsn], exempt: &[(Option<usize>, u32, u32, u32)]) -> Vec<Finding> {
        let visa = self.visa();
        let external = self.s.addr >= 0x20_0000 && !visa;
        let lr = sharc_as::hazards::loop_ranges(code);
        let mut found = check_cpu(code, visa, self.cpu());
        found.extend(sharc_as::hazards::check(code, external, &lr));
        // ABI facts (crate::abicheck); exempt ranges of this section, as addresses.
        let ranges: Vec<(u32, u32, u32)> = exempt
            .iter()
            .filter(|(sec, ..)| sec.is_none_or(|k| k == self.si))
            .map(|&(sec, a, b, r)| match sec {
                Some(_) => (a + self.s.addr, b + self.s.addr, r),
                None => (a, b, r),
            })
            .collect();
        found.extend(crate::abicheck::check(code, &ranges));
        found
    }
}

// TRLC-LINKS: REQ-TC-033
/// (section name, symbol+offset, finding) for every code section.
pub fn check_object(o: &Object) -> Vec<(String, String, Finding)> {
    let di = debug::DebugInfo::from_object(o).ok();
    let mut out = Vec::new();
    let exempt = crate::abicheck::exemptions(o);
    let code_secs = o
        .sections
        .iter()
        .enumerate()
        .filter(|(_, s)| s.flags.exec && !s.flags.nobits);
    for (si, s) in code_secs {
        let sc = SecCode {
            o,
            si,
            s,
            rel: s.relocs.iter().map(|r| (r.offset, r)).collect(),
        };
        let code = sc.code();
        for f in sc.findings(&code, &exempt) {
            let at = di
                .as_ref()
                .and_then(|d| d.symbol(f.addr))
                .map(|(n, off)| format!("{n}+{off:#x}"))
                .unwrap_or_default();
            out.push((s.name.clone(), at, f));
        }
    }
    out
}
