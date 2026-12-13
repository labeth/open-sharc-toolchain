// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The code of an exit guard (docs/design/ksyn.md 3.6). The guard branches out of the
//! iteration it tests before any store of that iteration: from the prologue and the
//! epilogue a conditional jump, from the hardware loop a conditional call (the loop is still
//! running in the fire code, so `CURLCNTR` gives the passes left). The fire code, after the
//! function's return:
//!
//! - calls the routine with the registers as at the guard (it runs the exact iteration);
//! - puts the iterations left after the fired one in R0: the entry's loop passes (prologue),
//!   `CURLCNTR` (one less when the guard belongs to the body's next iteration) with the loop
//!   and the call left (`POP LOOP, POP PCSTK; POP PCSTK`), or 0 (epilogue, one-iteration
//!   entry);
//! - `next`: SISD, every chain moved to where the entry of the following iteration expects it
//!   (one MODIFY per chain), then done (0 left), the one-iteration entry `one` (1 left:
//!   prologue and epilogue without the loop), or the loop passes word and the entry `enter`
//!   (before the mode bits, the pins and the prologue).

use crate::addr::Chain;
use crate::emit::{Em, Site, CTX_LOOPS};

/// How a fire code counts the iterations left after the fired one (REQ-TC-841): a
/// constant, the entry's loop passes word plus a constant (a prologue pass), or the loop
/// counter plus a constant (the loop).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Left {
    Zero(i64),
    Loops(i64),
    Cntr(i64),
}

impl Em<'_> {
    // TRLC-LINKS: REQ-TC-820
    /// The kernel's label `.L_NAME_s`.
    pub(crate) fn label(&self, s: &str) -> String {
        format!(".L_{}_{s}", self.cx.d.name)
    }

    // TRLC-LINKS: REQ-TC-820
    /// Label `s` here, for an exit guard only.
    pub(crate) fn exit_label(&mut self, s: &str) {
        if self.cx.d.exit_guard() {
            let l = self.label(s);
            self.lines.push(format!("{l}:"));
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// The guard's stage.
    fn guard_stage(&self) -> i64 {
        self.guard_part().map_or(0, |g| self.sigma(g))
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// How the fire code of the guard at `site` counts the iterations left. An entry of
    /// `m = L + D` iterations (`L` loop passes, `D` prologue passes) runs iteration
    /// `b - stage` in pass `b` (prologue pass `j` is pass `lo + j`, loop pass `L - c` (loop
    /// counter `c`) pass `hi + L - c`, epilogue pass `j` pass `m + lo + j`), so `m - 1 - n`
    /// are left after the fired iteration `n`.
    fn left_at(&self, site: Site) -> Left {
        let (lo, hi) = self.stages;
        let (d, g) = (hi - lo, self.guard_stage());
        match site {
            Site::Pro(j) => Left::Loops(d - 1 - (lo + j - g)),
            Site::Body => Left::Cntr(d - 1 - hi + g),
            Site::Epi(j) => Left::Zero(g - lo - 1 - j),
            Site::Few(b, m) => Left::Zero(m - 1 - (b - g)),
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// The fire code label of `left`.
    fn stub_name(left: Left) -> String {
        match left {
            Left::Zero(0) => "fire_z".into(),
            Left::Zero(c) => format!("fire_z{c}"),
            Left::Loops(0) => "fire_p".into(),
            Left::Loops(c) => format!("fire_p{c}"),
            Left::Cntr(_) => "fire_b".into(),
        }
    }

    // TRLC-LINKS: REQ-TC-820
    /// The guard's branch at the current site: (`JUMP` or `CALL`, fire code label).
    pub(crate) fn fire_target(&mut self) -> (&'static str, String) {
        let left = self.left_at(self.site);
        if !self.stubs.contains(&left) {
            self.stubs.push(left);
        }
        let op = if matches!(left, Left::Cntr(_)) {
            "CALL"
        } else {
            "JUMP"
        };
        (op, Self::stub_name(left))
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// The fire code an always firing guard takes (it falls through into `next`): the
    /// first pass of a looped entry that runs the guard.
    fn hot_stub(&self) -> Left {
        let (lo, hi) = self.stages;
        let g = self.guard_stage();
        if g < hi {
            self.left_at(Site::Pro(g - lo))
        } else {
            self.left_at(Site::Body)
        }
    }

    // TRLC-LINKS: REQ-TC-820
    /// After the function's return: the fire code of each site (the one an always firing
    /// guard takes falls through), the re-entry decision and the entries without the loop.
    pub(crate) fn exit_code(&mut self) {
        if !self.cx.d.exit_guard() {
            return;
        }
        let few: Vec<String> = (1..=self.spread_d()).map(|m| self.few_code(m)).collect();
        let hot = self.hot_stub();
        let mut order: Vec<Left> = self.stubs.clone();
        order.sort_by_key(|l| match l {
            Left::Zero(c) => (0, *c),
            Left::Cntr(_) => (1, 0),
            Left::Loops(c) => (2, *c),
        });
        order.retain(|l| *l != hot);
        order.push(hot);
        let n = order.len();
        for (k, left) in order.into_iter().enumerate() {
            self.fire_code(left, k + 1 < n);
        }
        self.next_entry();
        for code in few {
            self.lines.push(code);
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// Fire code `left`: the routine's call, the iterations left to R0, then the jump to
    /// `next` (`jump`) or a fall through into it.
    fn fire_code(&mut self, left: Left, jump: bool) {
        self.exit_label(&Self::stub_name(left));
        self.push(format!("CALL {}", self.guard_sym()));
        let (lines, c): (Vec<String>, i64) = match left {
            Left::Zero(c) => (vec![format!("R0 = {c}")], 0),
            Left::Loops(c) => (vec!["R0 = ".to_string() + &self.ctx_word(CTX_LOOPS)], c),
            Left::Cntr(c) => (
                ["R0 = CURLCNTR", "POP LOOP, POP PCSTK", "POP PCSTK"]
                    .map(String::from)
                    .to_vec(),
                c,
            ),
        };
        for l in lines {
            self.push(l);
        }
        if c != 0 {
            self.push(format!("R1 = {}", -c));
            self.push("R0 = R0 - R1");
        }
        if jump {
            self.push(format!("JUMP {}", self.label("next")));
        }
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// `next`: SISD, the chains at the following iteration, then by the iterations left in R0
    /// done, an entry without the loop (at most `D` left), or the loop entry with R0 - D
    /// passes.
    fn next_entry(&mut self) {
        self.exit_label("next");
        self.set_mode(false);
        let steps: Vec<(u8, i64)> = (self.a.chains.iter())
            .map(|c| (c.ireg, self.reentry_step(c)))
            .filter(|s| s.1 != 0)
            .collect();
        for (i, d) in steps {
            self.push(format!("MODIFY(I{i}, {d})"));
        }
        self.push("R1 = 1");
        self.push("R0 = R0 - R1");
        self.push(format!("IF LT JUMP {}", self.label("done")));
        self.few_dispatch();
        self.push(format!("{} = R0", self.ctx_word(CTX_LOOPS)));
        self.push(format!("JUMP {}", self.label("enter")));
    }

    // TRLC-LINKS: REQ-TC-841
    /// With R0 the iterations left less one (R1 = 1): to the entry without the loop of `m`
    /// iterations when R0 is `m - 1`, for `m` up to `D`.
    fn few_dispatch(&mut self) {
        for m in 1..=self.spread_d() {
            if m > 1 {
                self.push("R0 = R0 - R1");
            }
            self.push(format!("IF EQ JUMP {}", self.label(&few_label(m))));
        }
    }

    // TRLC-LINKS: REQ-TC-820
    /// Words chain `c` moves from where it points at the guard of iteration n to where the
    /// entry of iteration n + 1 expects it (its start in the place of n + 1); within a
    /// block's length for a circular block.
    fn reentry_step(&self, c: &Chain) -> i64 {
        let lead = self.chain_lead(c).unwrap_or(c.start);
        let d = c.adv + c.start - lead;
        c.len.map_or(d, |n| d.rem_euclid(n.max(1)))
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-841
    /// The text of the entry of `m` iterations without the loop (every pass straight, the
    /// chains tracked), then done.
    fn few_code(&mut self, m: i64) -> String {
        let keep = std::mem::take(&mut self.lines);
        let (lo, hi) = self.stages;
        self.exit_label(&few_label(m));
        self.set_mode(true);
        self.pins();
        self.track_entry();
        let (first, last) = (lo, m - 1 + hi);
        for b in first..=last {
            self.site = Site::Few(b, m);
            let qs = self.pass_qs((b == first, b == last), (b, (0, m - 1)));
            self.pass((b, (0, m - 1)), qs, None);
        }
        self.park(m);
        self.push(format!("JUMP {}", self.label("done")));
        std::mem::replace(&mut self.lines, keep).join("\n")
    }
}

// TRLC-LINKS: REQ-TC-820, REQ-TC-841
/// The label of the entry of `m` iterations without the loop.
fn few_label(m: i64) -> String {
    if m == 1 {
        "one".into()
    } else {
        format!("few{m}")
    }
}
