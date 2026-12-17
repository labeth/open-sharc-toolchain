// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! What an emitted kernel gives besides its code (docs/design/ksyn.md section 2, `emit`): the
//! data blocks, the C setup and clear functions, and the contract of the guard's routine.

use crate::addr::Place;
use crate::desc::RegionKind;
use crate::emit::{Em, Pointer, CTX_BASE, CTX_COUNT, CTX_INST};
use crate::ir::Kind;
use crate::layout::body_pos;
use crate::mrt::Bus;

impl Em<'_> {
    // TRLC-LINKS: REQ-TC-781, REQ-TC-882
    /// The kernel's own data: none. Its blocks and kept context words are in the instance
    /// the caller passes (REQ-TC-882), its register saves, per-call words and scratch
    /// blocks in the call's frame (REQ-TC-880, REQ-TC-881).
    pub(crate) fn data(&self) -> String {
        String::new()
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-882
    /// C text for an instance: its part sizes (`NAME_INST_DM`, `NAME_INST_PM` words),
    /// `NAME_clear(inst, pm)` zeroes its state and links its PM part (`pm` unused without
    /// one), `NAME_setup(inst, pm, PARAM)` fills its table words.
    pub(crate) fn setup_c(&self) -> String {
        let n = &self.cx.d.name;
        let sizes = format!(
            "#define {n}_INST_DM {}\n#define {n}_INST_PM {}\n",
            self.inst.dm.max(1),
            self.inst.pm.max(1)
        );
        sizes + &self.setup_fn() + &self.clear_fn()
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-882
    /// `NAME_setup(inst, pm, PARAM)`: an instance's table words (either order with
    /// `NAME_clear`).
    fn setup_fn(&self) -> String {
        let d = self.cx.d;
        let param = d.setup.as_ref().map_or(String::new(), |p| format!(", {p}"));
        let mut out = format!(
            "static void {}_setup(void *inst, void *pm_part{param}) {{\n    \
             float *dm = (float *)inst;\n    float *pm = (float *)pm_part;\n    \
             (void)dm;\n    (void)pm;\n",
            d.name
        );
        for w in self.setup_words() {
            let part = if w.bus == Bus::Pm { "pm" } else { "dm" };
            let (cell, zero) = match w.int {
                true => (format!("((int *){part})[{}]", w.word), "0"),
                false => (format!("{part}[{}]", w.word), "0.0f"),
            };
            out += &format!("    {cell} = {};\n", w.value.as_deref().unwrap_or(zero));
        }
        out + "}\n"
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-882
    /// `NAME_clear(inst, pm)`: an instance's records, fixed regions, rings and kept context
    /// words to zero, its PM part's address in word 0.
    fn clear_fn(&self) -> String {
        let d = self.cx.d;
        let mut out = format!(
            "static void {}_clear(void *inst, void *pm) {{\n    int i;\n    \
             int *dm = (int *)inst;\n    (void)pm;\n",
            d.name
        );
        let state = |b: &usize| {
            let kind = &d.regions[self.l.blocks[*b].region].kind;
            !matches!(kind, RegionKind::Table | RegionKind::Scratch)
        };
        for b in (0..self.l.blocks.len()).filter(state) {
            let (blk, at) = (&self.l.blocks[b], self.inst.blocks[b].unwrap_or(0));
            let part = [("dm", Bus::Dm), ("((int *)pm)", Bus::Pm)]
                .into_iter()
                .find(|x| x.1 == blk.bus)
                .map_or("dm", |x| x.0);
            out += &format!(
                "    for (i = 0; i < {}; i++) {part}[{at} + i] = 0;\n",
                blk.words
            );
        }
        out += &format!(
            "    for (i = 0; i < {}; i++) dm[{} + i] = 0;\n",
            self.ctx.kept_words(),
            self.inst.kept
        );
        if self.inst.pm > 0 {
            out += "    dm[0] = (int)pm;\n";
        }
        out + "}\n"
    }

    // TRLC-LINKS: REQ-TC-794, REQ-TC-882
    /// The table words with the producer's value references, lane x then lane y of each
    /// placed word pair: their instance part and offset in it.
    pub(crate) fn setup_words(&self) -> Vec<crate::emit::TableWord> {
        let d = self.cx.d;
        let mut out = Vec::new();
        for (o, b, w) in self.table_words() {
            let obj = &d.objs[o];
            let lanes = [&obj.x, &obj.y];
            let at = self.inst.blocks[b].unwrap_or(0) + w;
            for (k, e) in lanes.iter().take(usize::from(d.lanes)).enumerate() {
                out.push(crate::emit::TableWord {
                    bus: self.l.blocks[b].bus,
                    word: at + k as u32,
                    value: (*e).clone(),
                    int: obj.int,
                });
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-781
    /// Every placed word of a table object: object, block and word.
    fn table_words(&self) -> Vec<(usize, usize, u32)> {
        let d = self.cx.d;
        let tables =
            (0..d.objs.len()).filter(|o| d.regions[d.objs[*o].region].kind == RegionKind::Table);
        tables
            .flat_map(|o| {
                self.l.place[o]
                    .iter()
                    .flatten()
                    .map(move |(b, w)| (o, *b, *w))
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-785, REQ-TC-940
    /// Optional contract header lines: multi-stage count, exit guard, elapsed word, budget.
    fn contract_flags(&self) -> String {
        let d = self.cx.d;
        let mut out = String::new();
        if self.spread_d() > 1 {
            let min = self.spread_d() + 1 + i64::from(self.peel());
            out += &format!("stages {} min_count {min}\n", self.spread_d() + 1);
        }
        if d.exit_guard() {
            out += "exit\n";
        }
        if let Some(w) = self.ctx.elapsed {
            out += &format!("elapsed inst {}\n", self.kept_at(w));
        }
        if let Some(obj) = d.budget() {
            out += &format!("budget {}\n", d.obj_name(obj));
        }
        if let (Some(obj), Some(w)) = (d.leave(), self.ctx.left) {
            out += &format!("leave {} left inst {}\n", d.obj_name(obj), self.kept_at(w));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-785
    /// `place OBJ dm|pm inst|frame K` lines for every placed object.
    fn place_lines(&self) -> String {
        let d = self.cx.d;
        let placed = self.l.place.iter().enumerate().flat_map(|(o, pl)| {
            pl.iter()
                .enumerate()
                .filter_map(move |(k, p)| p.map(|(b, w)| (o, k, b, w)))
        });
        let mut out = String::new();
        for (o, k, b, w) in placed {
            let bus = if k == 0 { "dm" } else { "pm" };
            let at = match self.frame_block(b) {
                Some(lo) => format!("frame {}", i64::from(lo) - i64::from(w)),
                None => format!("inst {}", self.inst.blocks[b].unwrap_or(0) + w),
            };
            out += &format!("place {} {bus} {at}\n", d.obj_name(o));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-785, REQ-TC-940
    /// The guard routine's contract: the instance (its pointer's frame word, its parts'
    /// words), context words, places (`inst K`: word K of the instance's part on that bus),
    /// pointers with their lead at the call, data registers live across the call, kept
    /// values and pins.
    pub(crate) fn contract(&self) -> String {
        let d = self.cx.d;
        let mut out = format!(
            "kernel {} ii {} rotation {}\ninst {} dm {} pm {}\nctx base inst {}\nframe {} count {}\n",
            d.name,
            self.s.ii,
            self.s.rotation,
            self.ctx_word(CTX_INST),
            self.inst.dm,
            self.inst.pm,
            self.kept_at(CTX_BASE),
            self.frame_words(),
            self.ctx_word(CTX_COUNT)
        );
        out += &self.contract_flags();
        out += &self.place_lines();
        out += &self.pointer_lines();
        out += &self.call_lines();
        out
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-785
    /// The guard's pointers: the first chain of each stream and ring, its lead at the call,
    /// and a stream's bias word.
    pub(crate) fn pointers(&self) -> Vec<Pointer> {
        let mut out = Vec::new();
        for r in 0..self.cx.d.regions.len() {
            let Some(place) = self.region_place(r) else {
                continue;
            };
            if let (Some(c), Some(lead)) = (self.chains_of(place).first(), self.guard_lead(place)) {
                let bias = self.bias_word(r);
                out.push(Pointer {
                    region: r,
                    ireg: c.ireg,
                    lead,
                    bias,
                });
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-785
    /// The bias word of stream region `r`: only a stream of one word per iteration has one
    /// (its pointer plus the bias is the iteration number).
    pub(crate) fn bias_word(&self, r: usize) -> Option<u32> {
        let unit = matches!(
            self.cx.d.regions[r].kind,
            RegionKind::Stream { step: 1, .. }
        );
        let w = self.ctx.bias.iter().find(|x| x.0 == r).map(|x| x.1);
        w.filter(|_| unit)
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-785
    /// The place of stream or ring region `r` (a ring's block).
    fn region_place(&self, r: usize) -> Option<Place> {
        match self.cx.d.regions[r].kind {
            RegionKind::Stream { .. } => Some(Place::Stream(r)),
            RegionKind::Ring { .. } => self
                .l
                .blocks
                .iter()
                .position(|b| b.region == r)
                .map(Place::Block),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-785
    /// `ptr REGION I<n> lead L [bias W | phase W]` lines.
    fn pointer_lines(&self) -> String {
        let mut out = String::new();
        for p in self.pointers() {
            out += &format!(
                "ptr {} I{} lead {}",
                self.cx.d.regions[p.region].name, p.ireg, p.lead
            );
            if let Some(w) = p.bias {
                out += &format!(" bias {}", self.ctx_word(w));
            } else if let Some((_, w)) = self.ctx.phase.iter().find(|x| x.0 == p.region) {
                out += &format!(" phase inst {}", self.kept_at(*w));
            }
            out.push('\n');
        }
        out
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-785
    /// `live`, `keep` and `pin` lines.
    fn call_lines(&self) -> String {
        let d = self.cx.d;
        let Some((live, kept)) = self.call_regs() else {
            return String::new();
        };
        let regs: Vec<String> = (0..16u8)
            .filter(|r| live >> r & 1 != 0)
            .map(|r| format!("r{r}"))
            .collect();
        let mut out = format!("live {}\n", regs.join(" "));
        let keep: Vec<String> = kept
            .iter()
            .map(|(v, r)| format!("{}:r{r}", d.vals[*v]))
            .collect();
        out += &format!("keep {}\n", keep.join(" "));
        for pin in &d.pins {
            out += &format!("pin {} r{} {}\n", d.vals[pin.val], pin.reg, pin.init);
        }
        out
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-785, REQ-TC-940
    /// At the guard's call: the data registers live across it (pins aside) and the kept
    /// values with their registers (`None`: no guard).
    pub(crate) fn call_regs(&self) -> Option<(u16, Vec<(usize, u8)>)> {
        let g = self.guard_part()?;
        // after an exit or tracked guard's call the kernel enters again: nothing is live across it
        let live = if self.cx.d.exits_on_fire() {
            0
        } else {
            self.live_at(self.s.parts[g].t, false) & !self.cx.pinned
        };
        let p = &self.s.parts[g];
        let kept = p
            .vsrc
            .iter()
            .map(|vi| self.s.vis[*vi].val)
            .zip(p.srcs.iter().copied())
            .collect();
        Some((live, kept))
    }

    // TRLC-LINKS: REQ-TC-781
    /// The guard's part.
    pub(crate) fn guard_part(&self) -> Option<usize> {
        (0..self.s.parts.len()).find(|&k| self.cx.g.ops[self.s.parts[k].op].kind == Kind::Guard)
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-785
    /// Where the first chain of `place` points at the guard call of iteration n, as words
    /// after the place's start for iteration n (`None`: no guard or no chain).
    pub(crate) fn guard_lead(&self, place: Place) -> Option<i64> {
        self.chain_lead(self.chains_of(place).first().copied()?)
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-820
    /// Where chain `c` points at the guard call of iteration n, as words after its place's
    /// start for iteration n (`None`: no guard).
    pub(crate) fn chain_lead(&self, c: &crate::addr::Chain) -> Option<i64> {
        let g = self.guard_part()?;
        let (ii, rot) = (self.s.ii, self.s.rotation);
        if c.parts.is_empty() {
            return Some(c.start);
        }
        let qg = body_pos(self.s.parts[g].t, ii, rot);
        let sg = self.sigma(g);
        let next = c
            .parts
            .iter()
            .find(|&&p| body_pos(self.s.parts[p].t, ii, rot) > qg);
        let (p, wrap) = match next {
            Some(p) => (*p, 0),
            None => (c.parts[0], 1),
        };
        Some((wrap + sg - self.sigma(p)) * c.adv + self.part_off(p))
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-821
    /// The word offset of memory part `p` within its place: for a load or a store the word
    /// the addressing gives it (a lane store's lane word included, as the steady body
    /// addresses it), else its object's word.
    fn part_off(&self, p: usize) -> i64 {
        if matches!(
            self.cx.g.ops[self.s.parts[p].op].kind,
            Kind::Load { .. } | Kind::Store { .. }
        ) {
            return self.a.word[p];
        }
        let Some(o) = self.obj_of(p) else {
            return 0;
        };
        let d = self.cx.d;
        match d.regions[d.objs[o].region].kind {
            RegionKind::Stream { .. } => i64::from(d.objs[o].at.unwrap_or(0)),
            _ => self
                .bus_of(p)
                .and_then(|b| self.l.at(o, b))
                .map_or(0, |(_, w)| i64::from(w)),
        }
    }
}

impl Em<'_> {
    // TRLC-LINKS: REQ-TC-882, REQ-TC-940
    /// The instance DM word of kept context word `w`.
    pub(crate) fn kept_at(&self, w: u32) -> u32 {
        match self.ctx.home(w) {
            crate::emit::Home::Kept(k) => self.inst.kept + k,
            crate::emit::Home::Call(_) => 0,
        }
    }
}
