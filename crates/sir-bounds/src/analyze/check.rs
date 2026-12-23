// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! The bounds check: the verdict of each access, its record per context, the DMA extent
//! check, and the text of values and call paths for the report.

use std::collections::BTreeSet;

use sir::{Space, Value};

use super::{Access, AccessKind, Analyzer, At, St, Verdict, SYMKEY};
use crate::dom::*;
use crate::link::{c_name, loc_of};
use crate::mem::{Kind, Region};

/// A DMA channel: name, index (buffer base), count and modifier values.
type Chan = (String, AbsVal, AbsVal, AbsVal);

const NULL_NOTE: &str =
    "A-NULL: pointer may be null (zero-initialised word or failed allocation); assumed set before use";

// TRLC-LINKS: REQ-TC-120
/// The pointer of an access, or the verdict when it has no targets to check (`None`: in
/// bounds, else why it may not be).
fn plain_verdict(p: &AbsVal) -> Result<&Ptr, Option<String>> {
    let p = match p {
        AbsVal::Ptr(p) => p,
        AbsVal::Bot => return Err(None),
        _ => return Err(Some("not a pointer value".into())),
    };
    if p.any {
        return Err(Some("pointer of unknown origin".into()));
    }
    if p.targets.is_empty() && p.null {
        return Err(Some("null pointer".into()));
    }
    if p.targets.is_empty() {
        return Err(None);
    }
    Ok(p)
}

// TRLC-LINKS: REQ-TC-120
/// How `words` words at `p` may leave an array that `p` came from, inside its object.
fn array_left(p: &Ptr, words: u32, syms: &Syms) -> Option<String> {
    let left = |(a, o): (&Array, &Int)| {
        let o = p.offset_in(*a, o, syms);
        let inside =
            o.is_bot() || o.lo >= 0 && o.max_with_syms(syms) + words as i128 <= a.words as i128;
        (!inside).then(|| {
            let n = a.words;
            format!("offset {o} (+{words} words) in an array of {n} words")
        })
    };
    p.arrays.iter().find_map(left)
}

// TRLC-LINKS: REQ-TC-120
/// The size assumption for an object of unknown size.
fn size_note(name: &str, off: &Int, w: i128) -> String {
    format!(
        "A-SIZE: {} has at least {} words",
        name,
        if off.hi > (1i128 << 32) {
            "an unbounded number of".to_string()
        } else {
            (off.hi + w).to_string()
        }
    )
}

// TRLC-LINKS: REQ-TC-120
/// One more context of a recorded access: the verdicts combined; the detail of the worse.
fn merge_access(a: &mut Access, v: Verdict, detail: String) {
    let old = std::mem::replace(&mut a.verdict, Verdict::Proven);
    let worse = v.rank() > old.rank();
    a.verdict = old.combine(v);
    a.contexts += 1;
    if worse {
        a.detail = detail;
    }
}

// TRLC-LINKS: REQ-TC-120
fn dma_oob(w: String) -> Verdict {
    Verdict::Oob(w, String::new())
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// Checks an access of `words` words through `p` in `space` (recording pass only).
    pub(super) fn check(
        &mut self,
        at: At,
        (p, words, space): (&AbsVal, u32, Space),
        (kind, st): (AccessKind, &St),
    ) {
        if !self.record {
            return;
        }
        let v = self.verdict((p, words, space), (at.fi, at.ci), st);
        let detail = self.show(p);
        if self.debug {
            eprintln!(
                "debug: check {} bb{}:{} {} -> {:?}",
                c_name(&self.m.funcs[at.fi].name),
                at.b,
                at.ii,
                detail,
                v
            );
        }
        let left = match p {
            // (what may leave the object is reported as that)
            AbsVal::Ptr(p) if !matches!(v, Verdict::Oob(..)) => array_left(p, words, &self.syms),
            _ => None,
        };
        if let Some(why) = left {
            let v = Verdict::Oob(why, self.path(Some((at.fi, at.ci))));
            self.record_access(at, (AccessKind::Array, words), (v, detail.clone()));
        }
        self.record_access(at, (kind, words), (v, detail));
    }

    // TRLC-LINKS: REQ-TC-120
    /// Reports a write through `p` to what may only be read.
    pub(super) fn check_write(&mut self, at: At, p: &AbsVal, (kind, words): (AccessKind, u32)) {
        let AbsVal::Ptr(p) = p else { return };
        let hit = p.targets.keys().find(|r| self.fixed.contains(*r));
        let Some(r) = hit.filter(|_| self.record) else {
            return;
        };
        let why = format!(
            "writes {}, which is only to be read",
            self.regions.info(*r).name
        );
        let v = Verdict::Oob(why, self.path(Some((at.fi, at.ci))));
        let detail = self.show(&AbsVal::Ptr(p.clone()));
        self.record_access(at, (kind, words), (v, detail));
    }

    // TRLC-LINKS: REQ-TC-120
    fn verdict(
        &self,
        (p, words, space): (&AbsVal, u32, Space),
        (fi, ci): (usize, usize),
        st: &St,
    ) -> Verdict {
        let path = || self.path(Some((fi, ci)));
        let p = match plain_verdict(p) {
            Ok(p) => p,
            Err(Some(why)) => return Verdict::Oob(why, path()),
            Err(None) => return Verdict::Proven,
        };
        let mut needs = BTreeSet::new();
        if p.null {
            needs.insert(NULL_NOTE.to_string());
        }
        let open = |(r, o): &(&RegionId, &Int)| {
            let roomy = self.regions.info(**r).space == space && has_room(p, o, words as i128);
            !o.is_bot() && !roomy
        };
        for (r, off) in p.targets.iter().filter(open) {
            match self.target_verdict((*r, off), (words, space), st) {
                Ok(n) => needs.extend(n),
                Err(why) => return Verdict::Oob(why, path()),
            }
        }
        if needs.is_empty() {
            Verdict::Proven
        } else {
            Verdict::Needs(needs)
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The access of one target: in bounds (with an assumption, if any) or why not.
    fn target_verdict(
        &self,
        (r, off): (RegionId, &Int),
        (words, space): (u32, Space),
        st: &St,
    ) -> Result<Option<String>, String> {
        let info = self.regions.info(r);
        let w = words as i128;
        if info.kind == Kind::Func {
            return Err(format!("data access to function {}", info.name));
        }
        if info.space != space && info.kind != Kind::Unknown {
            return Err(format!(
                "{} access to {} in {}",
                space.name(),
                info.name,
                info.space.name()
            ));
        }
        if info.kind == Kind::Abs {
            return self.abs_verdict(info, off, w).map(|_| None);
        }
        if off.lo < 0 {
            return Err(format!("offset {} below the start of {}", off, info.name));
        }
        match &info.size {
            None => Ok(Some(size_note(&info.name, off, w))),
            Some(sz) => self
                .size_verdict((off, words), (&info.name, sz), st)
                .map(|_| None),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// An absolute address must lie in an owned range of its space.
    fn abs_verdict(&self, info: &Region, off: &Int, w: i128) -> Result<(), String> {
        let (lo, hi) = (off.lo, off.hi + w - 1);
        let ok = self
            .cfg
            .owned
            .iter()
            .any(|o| o.space == info.space && lo >= o.lo as i128 && hi <= o.hi as i128);
        if ok {
            return Ok(());
        }
        Err(format!(
            "absolute address [0x{:x}, 0x{:x}] outside every owned range",
            lo.max(0),
            hi
        ))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The offset range plus the access must fit the object's size (a size that is a
    /// symbol plus d: its lower bound along this path, or the offset's symbolic bound).
    fn size_verdict(
        &self,
        (off, words): (&Int, u32),
        (name, sz): (&str, &Int),
        st: &St,
    ) -> Result<(), String> {
        let w = words as i128;
        let path_lo = sz.lb.and_then(|(s, d)| match st.get(&Value(SYMKEY | s)) {
            Some(AbsVal::Int(r)) => Some(r.lo + d),
            _ => None,
        });
        let szlo = path_lo.map_or(sz.lo, |l| sz.lo.max(l));
        let ok_num = off.max_with_syms(&self.syms) + w <= szlo;
        let ok_sym =
            matches!((off.ub, sz.lb), (Some((s, c)), Some((t, d))) if s == t && c + w <= d);
        if ok_num || ok_sym {
            return Ok(());
        }
        Err(format!(
            "offset {} (+{} words) in {} of {} words",
            off, words, name, sz
        ))
    }

    // TRLC-LINKS: REQ-TC-120
    /// Records the verdict of an access in this context (recording pass only).
    pub(super) fn record_access(
        &mut self,
        at: At,
        (kind, words): (AccessKind, u32),
        (v, detail): (Verdict, String),
    ) {
        if !self.record {
            return;
        }
        let f = &self.m.funcs[at.fi];
        let key = (at.fi, at.b, at.ii, kind as usize);
        let detail = format!("{} (args: {})", detail, self.ctx_args_text(at.fi, at.ci));
        match self.results.get_mut(&key) {
            Some(a) => merge_access(a, v, detail),
            None => {
                self.results.insert(
                    key,
                    Access {
                        func: c_name(&f.name),
                        loc: loc_of(f, at.b, at.ii).unwrap_or_else(|| c_name(&f.name)),
                        kind,
                        words,
                        verdict: v,
                        detail,
                        contexts: 1,
                    },
                );
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The DMA extent check (HWR 3-35): for every channel programmed by registers and every
    /// TCB array, each buffer base (II) plus the extent of C transfers with modifier IM, that
    /// is base + (C - 1) * IM, must stay inside the buffer's object.
    pub fn dma_check(&mut self) -> Vec<Access> {
        let mut out = Vec::new();
        let mut chans = self.register_channels();
        for t in self.cfg.dma_tcbs.clone() {
            match self.tcb_channels(t) {
                Ok(c) => chans.extend(c),
                Err(a) => out.push(*a),
            }
        }
        for ch in chans {
            out.push(self.dma_access(ch));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-120
    /// The channels programmed through registers, with the values stored to them.
    fn register_channels(&self) -> Vec<Chan> {
        let get = |a: &u64| self.dma_stores.get(a).cloned().unwrap_or(AbsVal::Bot);
        self.cfg
            .dma_regs
            .iter()
            .map(|(name, ii, c, im)| {
                let imv = im.as_ref().map_or(AbsVal::Int(Int::konst(1)), get);
                (format!("dma {} (registers)", name), get(ii), get(c), imv)
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-120
    /// The channels of a TCB array (one per TCB), or the report that it does not exist.
    fn tcb_channels(
        &mut self,
        (g, stride, c, im, ii): (String, u32, u32, u32, u32),
    ) -> Result<Vec<Chan>, Box<Access>> {
        let key = self
            .m
            .globals
            .iter()
            .find(|x| c_name(&x.name) == g || x.name == g)
            .map(|x| (x.name.clone(), x.words));
        let Some((gname, words)) = key else {
            return Err(Box::new(Access {
                func: g.clone(),
                loc: format!("dma {} (TCBs)", g),
                kind: AccessKind::Dma,
                words: 0,
                verdict: Verdict::Oob(format!("TCB array {} not found", g), String::new()),
                detail: String::new(),
                contexts: 0,
            }));
        };
        let r = self.regions.get(&format!("g:{}", gname)).unwrap();
        let mut chans = Vec::new();
        for k in 0..(words / stride.max(1)) {
            let at = |f: u32| Int::konst((k * stride + f) as i128);
            let iiv = self.regions.load((r, &at(ii)), 1, &self.syms);
            let cv = self.regions.load((r, &at(c)), 1, &self.syms);
            let imv = self.regions.load((r, &at(im)), 1, &self.syms);
            chans.push((format!("dma {}[{}] (TCB)", g, k), iiv, cv, imv));
        }
        Ok(chans)
    }

    // TRLC-LINKS: REQ-TC-120
    fn dma_access(&self, (name, ii, c, im): Chan) -> Access {
        let detail = format!(
            "II {}, C {}, IM {}",
            self.show(&ii),
            self.show(&c),
            self.show(&im)
        );
        Access {
            func: name.clone(),
            loc: name,
            kind: AccessKind::Dma,
            words: 0,
            verdict: self.dma_verdict(&ii, &c, &im),
            detail,
            contexts: 1,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn dma_verdict(&self, ii: &AbsVal, c: &AbsVal, im: &AbsVal) -> Verdict {
        let (AbsVal::Int(c), AbsVal::Int(im)) = (c, im) else {
            return if matches!(ii, AbsVal::Bot) {
                Verdict::Proven // never programmed
            } else {
                dma_oob("count or modifier of unknown value".into())
            };
        };
        if c.hi <= 0 {
            return Verdict::Proven;
        }
        if im.lo < 0 {
            return dma_oob(format!("modifier {} negative", im));
        }
        // IM = 0 repeats one word (HWR 2-3); else the last word is base + (C - 1) * IM
        let ext = (c.hi - 1) * im.hi.max(0) + 1;
        match ii {
            AbsVal::Bot => Verdict::Proven,
            AbsVal::Ptr(p) => self.dma_buffer_verdict(p, ext),
            _ => dma_oob("index register value is not an address".into()),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The buffer of a DMA transfer of `ext` words.
    fn dma_buffer_verdict(&self, p: &Ptr, ext: i128) -> Verdict {
        if p.any {
            return dma_oob("buffer of unknown origin".into());
        }
        for (r, off) in &p.targets {
            if let Err(v) = self.dma_target((*r, off), ext) {
                return v;
            }
        }
        if p.null {
            return Verdict::Needs(["A-NULL: DMA buffer may be null".into()].into());
        }
        Verdict::Proven
    }

    // TRLC-LINKS: REQ-TC-120
    fn dma_target(&self, (r, off): (RegionId, &Int), ext: i128) -> Result<(), Verdict> {
        let info = self.regions.info(r);
        let size = match (&info.kind, &info.size) {
            (Kind::Abs, _) => return self.dma_abs(off, ext),
            (_, Some(s)) => s.lo,
            (_, None) => {
                let note = format!("A-SIZE: {} has at least {} words", info.name, off.hi + ext);
                return Err(Verdict::Needs([note].into()));
            }
        };
        if off.lo < 0 || off.hi + ext > size {
            return Err(dma_oob(format!(
                "{} transfers from offset {} in {} of {} words",
                ext, off, info.name, size
            )));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    fn dma_abs(&self, off: &Int, ext: i128) -> Result<(), Verdict> {
        let (lo, hi) = (off.lo, off.hi + ext - 1);
        let owned = |o: &crate::config::Owned| lo >= o.lo as i128 && hi <= o.hi as i128;
        if self.cfg.owned.iter().any(owned) {
            return Ok(());
        }
        Err(dma_oob(format!(
            "absolute buffer [0x{:x}, 0x{:x}] not owned",
            lo, hi
        )))
    }

    // TRLC-LINKS: REQ-TC-120
    /// Functions no entry reached (analysed afterwards with unknown arguments).
    pub fn unreached(&self) -> Vec<usize> {
        (0..self.m.funcs.len())
            .filter(|i| self.ctxs[*i].is_empty())
            .collect()
    }

    // TRLC-LINKS: REQ-TC-120
    pub(super) fn path(&self, mut at: Option<(usize, usize)>) -> String {
        let mut v = Vec::new();
        let mut entry = String::new();
        while let Some((f, c)) = at {
            v.push(c_name(&self.m.funcs[f].name));
            entry = self.ctxs[f][c].entry.clone();
            at = self.ctxs[f][c].parent;
            if v.len() > 12 {
                break;
            }
        }
        v.reverse();
        format!("[{}] {}", entry, v.join(" > "))
    }

    // TRLC-LINKS: REQ-TC-120
    fn ctx_args_text(&self, fi: usize, ci: usize) -> String {
        let a = &self.ctxs[fi][ci].args;
        a.iter()
            .map(|x| self.show(x))
            .collect::<Vec<_>>()
            .join(", ")
    }

    // TRLC-LINKS: REQ-TC-120
    pub fn show(&self, v: &AbsVal) -> String {
        match v {
            AbsVal::Bot => "none".into(),
            AbsVal::Int(i) => i.to_string(),
            AbsVal::Ptr(p) => self.show_ptr(p),
            AbsVal::Circ(c) => format!(
                "circ(base {}, len {}{})",
                self.show_ptr(&c.base),
                c.len,
                if c.inside { "" } else { ", may leave" }
            ),
            AbsVal::Data => "data".into(),
            AbsVal::Top => "any".into(),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn show_ptr(&self, p: &Ptr) -> String {
        let mut v: Vec<String> = p
            .targets
            .iter()
            .map(|(r, o)| {
                let i = self.regions.info(*r);
                if i.kind == Kind::Abs {
                    match o.as_const() {
                        Some(a) => format!("0x{:x}", a),
                        None => format!("[0x{:x}, 0x{:x}]", o.lo, o.hi),
                    }
                } else {
                    format!("{}+{}", i.name, o)
                }
            })
            .collect();
        v.extend(
            p.arrays
                .iter()
                .map(|(n, o)| format!("array[{}]+{o}", n.words)),
        );
        if p.null {
            v.push("null".into());
        }
        if p.any {
            v.push("anything".into());
        }
        if v.len() > 6 {
            // the first targets, then null / anything (which matter most)
            let n = v.len();
            let tail: Vec<String> = v
                .iter()
                .filter(|x| *x == "null" || *x == "anything")
                .cloned()
                .collect();
            v.truncate(4);
            v.push(format!("... ({} targets)", n));
            v.extend(tail);
        }
        v.join(" | ")
    }
}

// TRLC-LINKS: REQ-TC-120
/// Whether `words` from the offset `off` lie in what this activation asked an allocator for.
fn has_room(p: &Ptr, off: &Int, words: i128) -> bool {
    let fits = |(s, d)| off.ub.is_some_and(|(t, c)| s == t && c + words <= d);
    off.lo >= 0 && p.room.is_some_and(fits)
}
