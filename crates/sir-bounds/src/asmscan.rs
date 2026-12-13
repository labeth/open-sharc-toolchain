// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Inventory of hand-written assembly: for every global function of a `.s` file, the memory
//! it addresses (DAG accesses `DM(...)`/`PM(...)`, PGR chapter 6), the data symbols it loads
//! into index or base registers, the circular buffers it sets up (`L` registers, PGR 6-21),
//! the I/O processor registers it writes (DMA parameter registers `II*`, `IM*`, `C*`, `CP*`,
//! HWR chapters 2-3), and its calls. The IR analysis cannot see into these functions; the
//! inventory says what each one touches, so that its contract (`asm` lines of the
//! configuration) can be reviewed against it.

use std::collections::BTreeSet;

#[derive(Clone, Debug, Default)]
pub struct AsmFunc {
    pub file: String,
    pub name: String,
    pub lines: usize,
    /// DAG accesses (count).
    pub dag: usize,
    /// Accesses with a post-modify by an M register (`DM(I0, M6)`).
    pub post_modify: usize,
    /// Data symbols loaded into I or B registers (`I0 = _tbl;`).
    pub symbols: BTreeSet<String>,
    /// L registers set (circular buffers).
    pub circular: BTreeSet<String>,
    /// I/O processor registers written (DMA and peripheral set-up).
    pub iop: BTreeSet<String>,
    pub calls: BTreeSet<String>,
}

// TRLC-LINKS: REQ-TC-121
fn is_ident(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '.'
}

// TRLC-LINKS: REQ-TC-121
/// A line without its comment, trimmed.
fn code(l: &str) -> &str {
    l.split("//").next().unwrap_or("").trim()
}

// TRLC-LINKS: REQ-TC-121
/// The symbols the `.global` directives name.
fn global_names(text: &str) -> BTreeSet<String> {
    let mut globals = BTreeSet::new();
    for r in text.lines().filter_map(|l| code(l).strip_prefix(".global")) {
        let names = r.split([',', ';']).map(str::trim).filter(|s| !s.is_empty());
        globals.extend(names.map(String::from));
    }
    globals
}

// TRLC-LINKS: REQ-TC-121
/// An I/O processor register name (upper-case letters and digits).
fn is_reg_name(s: &str) -> bool {
    !s.is_empty()
        && s.chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit())
}

// TRLC-LINKS: REQ-TC-121
/// Whether `reg` is the DAG register `p` followed by its number (`I0`, `L12`).
fn is_dreg(reg: &str, p: char) -> bool {
    reg.starts_with(p) && reg.len() >= 2 && reg[1..].chars().all(|c| c.is_ascii_digit())
}

impl AsmFunc {
    // TRLC-LINKS: REQ-TC-121
    /// One line of the function's code.
    fn line(&mut self, l: &str) {
        self.lines += 1;
        for (k, _) in l.match_indices("DM(").chain(l.match_indices("PM(")) {
            self.dag_access(l, k);
        }
        // register assignments: "I0 = _sym;", "L0 = 64;", "B0 = I0;"
        for stmt in l.split(';') {
            self.assignment(stmt);
        }
        if let Some(r) = l.strip_prefix("CALL ").or_else(|| l.split("CALL ").nth(1)) {
            let s: String = r.trim().chars().take_while(|c| is_ident(*c)).collect();
            if !s.is_empty() {
                self.calls.insert(s);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-121
    /// The DAG access at byte `k` of line `l`.
    fn dag_access(&mut self, l: &str, k: usize) {
        self.dag += 1;
        let inner: String = l[k + 3..].chars().take_while(|c| *c != ')').collect();
        let parts: Vec<&str> = inner.split(',').map(|s| s.trim()).collect();
        if parts.len() == 2 && parts[1].starts_with('M') {
            self.post_modify += 1;
        }
        // DM(IISP0A): an absolute IOP register
        let written = l[k + 3 + inner.len()..].contains('=') || l[..k].trim().is_empty();
        if parts.len() == 1 && is_reg_name(parts[0]) && written {
            self.iop.insert(parts[0].to_string());
        }
    }

    // TRLC-LINKS: REQ-TC-121
    fn assignment(&mut self, stmt: &str) {
        let Some((lhs, rhs)) = stmt.split_once('=') else {
            return;
        };
        let lhs = lhs.trim().trim_start_matches("IF ").trim();
        let rhs = rhs.trim();
        let reg = lhs.rsplit(' ').next().unwrap_or("");
        if (is_dreg(reg, 'I') || is_dreg(reg, 'B')) && rhs.starts_with('_') {
            let s: String = rhs.chars().take_while(|c| is_ident(*c)).collect();
            self.symbols.insert(s);
        }
        if is_dreg(reg, 'L') && rhs != "0" {
            self.circular.insert(reg.to_string());
        }
    }
}

// TRLC-LINKS: REQ-TC-121
/// Scans one assembly source.
pub fn scan(file: &str, text: &str) -> Vec<AsmFunc> {
    let globals = global_names(text);
    let mut out: Vec<AsmFunc> = Vec::new();
    let mut cur: Option<AsmFunc> = None;
    for l in text.lines().map(code).filter(|l| !l.is_empty()) {
        if let Some(lab) = l.strip_suffix(':').filter(|lab| globals.contains(*lab)) {
            let f = AsmFunc {
                file: file.to_string(),
                name: lab.to_string(),
                ..Default::default()
            };
            out.extend(cur.replace(f));
            continue;
        }
        if let Some(f) = cur.as_mut() {
            f.line(l);
        }
    }
    out.extend(cur);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kernel() -> AsmFunc {
        let s = "    .global _k;\n_k:\n    I0 = _tbl;\n    L0 = 64;\n    R0 = DM(I0, M6);\n    DM(IISP0A) = R1;\n    CALL _f;\n";
        let v = scan("x.s", s);
        assert_eq!(v.len(), 1);
        v[0].clone()
    }

    // TRLC-LINKS: REQ-TC-121
    #[test]
    fn scans_a_kernel() {
        let f = kernel();
        assert_eq!(f.name, "_k");
        assert!(f.symbols.contains("_tbl"));
        assert!(f.circular.contains("L0"));
    }

    // TRLC-LINKS: REQ-TC-121
    #[test]
    fn scans_iop_post_modify_and_calls() {
        let f = kernel();
        assert!(f.iop.contains("IISP0A"));
        assert_eq!(f.post_modify, 1);
        assert!(f.calls.contains("_f"));
    }
}
