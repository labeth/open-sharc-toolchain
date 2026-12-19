// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The reservation table of the constructive core without registers (docs/design/ksyn.md
//! 5.5 layer 1): each statement is one node holding the rows of its instruction template;
//! `fits`, `put` and `take` are exact for units, buses, PM conflict sets, whole-instruction
//! ops and the hazards between neighbouring instructions.

use std::collections::BTreeSet;

use crate::desc::{Opc, RegionKind};
use crate::ir::{fixed_operand, gather_lead, Kind, Unit};
use crate::mrt::{Bus, Mrt};
use crate::prep::Ctx;
use sharc_isa::machine::Hazard;

/// Where a node is placed: its time, the bus of its access and the form of an access
/// [`Params::pairs`] limits.
pub type At = (i32, Bus, Option<Access>);

/// The settings of one core run; repairs change them (REQ-TC-877).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Params {
    /// Accesses alone in their instruction: 0 none (but see [`Params::pairs`]), 1 those of
    /// places at producer-given offsets, 2 all, 3 all and without compute beside them (each may then ride by any
    /// offset, REQ-TC-890).
    pub alone: u8,
    /// Values no packed instruction (a multiply with an ALU op) may read.
    pub apart: BTreeSet<usize>,
    /// Readers of a loaded value at most this far apart share one load.
    pub gap: i32,
    /// Program order, one statement per instruction, no eviction (the serial schedule).
    pub serial: bool,
    /// Loaded values the serial schedule loads again (REQ-TC-872): it leaves a row free
    /// for a second load before a statement that reads one after other statements, and
    /// before a store of its word while later statements still read the value.
    pub refresh: BTreeSet<usize>,
    /// Iterations in flight at most.
    pub stages: i32,
    /// With `alone` 0: at most this many accesses of places at producer-given offsets need
    /// an index register of their own (one that shares its instruction with another access
    /// and so rides a post-modify chain, or one alone beside compute, which reaches only
    /// `-32..=31` words); the rest go bare (nothing else in the instruction: a 32-bit offset
    /// from any chain of the place). So the addressing never runs out of index registers
    /// when the limit is within the free ones. `None`: no limit. The exact times phase
    /// chooses which access takes which form ([`Access`]); iterative scheduling lets the
    /// first in statement order share. Set by the repair of an addressing miss.
    pub pairs: Option<u32>,
    /// The exact times phase's effort per run in SAT conflicts, shared by the solves of the
    /// run (0: the phase is off). Deterministic: the times never depend on machine speed.
    pub exact: u64,
    /// The wall-clock safety cap of each solve in milliseconds (`None`: [`CAP_MS`]); a run
    /// it stops fails ([`crate::core::Capped`]) and the search with it. Not a setting of
    /// the result: no cache text.
    pub cap_ms: Option<u64>,
    /// A run after a repair starts from the exact times of the run before it (REQ-TC-906,
    /// `ims::Carry`) and spends a share of the effort when they seed it. Off by default.
    pub warm: bool,
    /// Chain-step counting (REQ-TC-908, `crate::laid`): every plain access gets a form in the
    /// exact times, the places the engine lays out included, and the index registers of each
    /// DAG are counted by the chains the addressing then builds; the layout and the
    /// addressing follow the same construction. Off by default.
    pub chains: bool,
    /// Where each op of the schedule these settings gave is placed (time, bus, access form),
    /// for a cache record of a run with [`Params::warm`]: its replay places them again
    /// instead of searching (REQ-TC-906). Empty otherwise.
    pub times: Vec<Option<At>>,
    /// Second loads and keep-aparts as choices of the exact times (REQ-TC-909): a register
    /// repair offers a second load or a keep-apart, the solver takes it or not with the
    /// times, instead of a description rewrite per repair. Off by default.
    pub choose: bool,
    /// With [`Params::choose`]: the second loads offered in the description of this run,
    /// each its new value and the value loaded first; a node of such a load may stay out of
    /// the table. Not a setting of the result: no cache text.
    pub optional: Vec<(usize, usize)>,
    /// Registers of each role group the exact times' register bounds keep free (a value kept
    /// apart that still misses its group raises it).
    pub ghead: u8,
    /// Registers of the file the exact times' register bounds keep free beyond the first (a
    /// miss that names second loads the times left out raises it).
    pub fhead: u8,
    /// Objects whose loads were offered again: they count as accessed more than once in the
    /// chain-step classification ([`crate::laid`]) whether the load was taken or not.
    pub hot: BTreeSet<usize>,
    /// With chain-step counting: level chains (REQ-TC-910, [`crate::laid::Run`]) for the
    /// objects of records and scratch blocks accessed more than once, so a state word loaded
    /// and stored may share its instructions. Off by default.
    pub levels: bool,
    /// Cone-wave swing modulo scheduler with balanced MF orientation and dynamic pair
    /// consistency (REQ-TC-911, REQ-TC-912): replaces the exact SAT phase and iterative
    /// times in the core. Off by default.
    pub swing: bool,
    /// With [`Params::swing`]: planned second loads (REQ-TC-1110, REQ-TC-1111): the first
    /// `Why::Again` miss of an II on a pilot far over the register file takes every free
    /// second load at once and places the ops afresh around them; level 2 (REQ-TC-1112,
    /// REQ-TC-1113) then runs the IIs just below the one found on a second trajectory that
    /// scores its second loads and goes back to its best states. 0: off (the default).
    pub regp: u8,
}

/// The default wall-clock safety cap of one SAT solve: far above what the effort budgets
/// take on any machine, so it never decides a result.
pub const CAP_MS: u64 = 30 * 60 * 1000;

/// The form of an access of a place at producer-given offsets ([`Params::pairs`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Access {
    /// Beside other accesses (a post-modify chain).
    Shared,
    /// Alone among the accesses, compute beside it (`-32..=31` from a chain).
    Near,
    /// Nothing else in its instruction (any offset from any chain of its place).
    Bare,
}

impl Access {
    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// Whether the form needs an index register of its own (within [`Params::pairs`]).
    pub fn counted(self) -> bool {
        self != Access::Bare
    }
}

impl Params {
    // TRLC-LINKS: REQ-TC-898
    /// The wall-clock safety cap of one solve.
    pub fn cap(&self) -> u64 {
        self.cap_ms.unwrap_or(CAP_MS)
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-1110
    /// The swing times' cache field: `,s`, and `,l` (level 1) or `,l2` after it with
    /// [`Params::regp`].
    fn swing_text(&self) -> &'static str {
        match (self.swing, self.regp) {
            (true, 0) => ",s",
            (true, 1) => ",s,l",
            (true, _) => ",s,l2",
            _ => "",
        }
    }

    // TRLC-LINKS: REQ-TC-1110
    /// Whether the search plans second loads: [`Params::regp`] with the swing times.
    pub fn plans(&self) -> bool {
        self.swing && self.regp > 0
    }

    // TRLC-LINKS: REQ-TC-1112
    /// Whether the search runs a second, scored trajectory below the II found:
    /// [`Params::regp`] level 2 with the swing times.
    pub fn fresh_rounds(&self) -> bool {
        self.swing && self.regp >= 2
    }

    // TRLC-LINKS: REQ-TC-878, REQ-TC-909, REQ-TC-910, REQ-TC-911
    /// The settings as a cache field: `alone,gap,serial,stages`, the values kept apart, the
    /// values loaded again (`rV`), the exact phase's effort (`eN`, when on), the pairs
    /// limit (`pN`), carried times (`w`, REQ-TC-906), chain-step counting (`c`, REQ-TC-908),
    /// swing times (`s`, REQ-TC-911), and the choice settings ([`Params::choose`], REQ-TC-909).
    pub fn text(&self) -> String {
        let apart: String = self.apart.iter().map(|v| format!(",{v}")).collect();
        let again: String = self.refresh.iter().map(|v| format!(",r{v}")).collect();
        let exact = match self.exact {
            0 => String::new(),
            n => format!(",e{n}"),
        };
        let pairs = self.pairs.map_or(String::new(), |n| format!(",p{n}"));
        let warm = if self.warm { ",w" } else { "" };
        let chains = match (self.chains, self.levels) {
            (true, true) => ",c,v",
            (true, false) => ",c",
            _ => "",
        };
        let swing = self.swing_text();
        let times = match self.times.is_empty() {
            true => String::new(),
            false => format!(",x{}", times_text(&self.times)),
        };
        let choose = self.choose_text();
        let apart = apart + &again + &exact + &pairs + warm + chains + swing + &choose + &times;
        let serial = u8::from(self.serial);
        format!(
            "{},{},{serial},{}{apart}",
            self.alone, self.gap, self.stages
        )
    }

    // TRLC-LINKS: REQ-TC-878, REQ-TC-910, REQ-TC-911
    /// The settings of a cache field ([`Params::text`]).
    pub fn parse(t: &str) -> Option<Params> {
        let f: Vec<&str> = t.split(',').collect();
        let num = |k: usize| f.get(k)?.parse::<i32>().ok();
        let rest = f.get(4..).unwrap_or(&[]);
        let flag = |tag: &str| rest.contains(&tag);
        let times = match rest.iter().find_map(|x| x.strip_prefix('x')) {
            Some(s) => times_parse(s)?,
            None => Vec::new(),
        };
        Some(Params {
            alone: num(0)? as u8,
            gap: num(1)?,
            serial: num(2)? != 0,
            stages: num(3)?,
            apart: parse_apart(rest)?,
            refresh: prefixed(&f, 'r')?,
            exact: opt_num(rest, 'e')?.unwrap_or(0),
            cap_ms: None,
            pairs: opt_num(rest, 'p')?.map(|n| n as u32),
            warm: flag("w"),
            chains: flag("c"),
            levels: flag("v"),
            swing: flag("s"),
            regp: if flag("l2") { 2 } else { u8::from(flag("l")) },
            times,
            choose: flag("o"),
            optional: Vec::new(),
            ghead: opt_num(rest, 'g')?.unwrap_or(0) as u8,
            hot: prefixed(&f, 'h')?,
            fhead: opt_num(rest, 'f')?.unwrap_or(0) as u8,
        })
    }

    // TRLC-LINKS: REQ-TC-909
    /// The cache text of the choice settings: `o` when on, the role groups' and the file's
    /// headroom (`gN`, `fN`) and the objects kept hot (`hO`).
    fn choose_text(&self) -> String {
        let mut t = String::from(if self.choose { ",o" } else { "" });
        if self.ghead > 0 {
            t += &format!(",g{}", self.ghead);
        }
        if self.fhead > 0 {
            t += &format!(",f{}", self.fhead);
        }
        t + &self
            .hot
            .iter()
            .map(|v| format!(",h{v}"))
            .collect::<String>()
    }
}

// TRLC-LINKS: REQ-TC-909
/// The numbers of the fields of `f` after the fourth that start with `c`.
fn prefixed(f: &[&str], c: char) -> Option<BTreeSet<usize>> {
    (f.iter().skip(4))
        .filter_map(|x| x.strip_prefix(c))
        .map(|x| x.parse::<usize>().ok())
        .collect()
}

// TRLC-LINKS: REQ-TC-911
/// Optional single numeric field starting with `tag` in `rest` (`Some(None)` if absent).
fn opt_num(rest: &[&str], tag: char) -> Option<Option<u64>> {
    match rest.iter().find_map(|x| x.strip_prefix(tag)) {
        Some(n) => Some(Some(n.parse().ok()?)),
        None => Some(None),
    }
}

// TRLC-LINKS: REQ-TC-911
/// Parse the unprefixed `apart` value indices from the trailing cache fields `rest`.
fn parse_apart(rest: &[&str]) -> Option<BTreeSet<usize>> {
    const TAGS: [char; 13] = [
        'r', 'e', 'p', 'w', 'x', 'c', 'o', 'g', 'h', 'f', 'v', 's', 'l',
    ];
    rest.iter()
        .filter(|x| !x.starts_with(TAGS))
        .map(|x| x.parse::<usize>().ok())
        .collect()
}

// TRLC-LINKS: REQ-TC-906
/// [`Params::times`] as cache text: per op `_` (not placed) or the time, `d`/`p` for the
/// bus and `-`/`s`/`n`/`b` for the access form, separated by `.`.
fn times_text(times: &[Option<At>]) -> String {
    let one = |x: &Option<At>| match x {
        None => "_".to_string(),
        Some((t, b, f)) => {
            let b = if *b == Bus::Pm { 'p' } else { 'd' };
            let f = match f {
                None => '-',
                Some(Access::Shared) => 's',
                Some(Access::Near) => 'n',
                Some(Access::Bare) => 'b',
            };
            format!("{t}{b}{f}")
        }
    };
    times.iter().map(one).collect::<Vec<_>>().join(".")
}

// TRLC-LINKS: REQ-TC-906
/// The times of [`times_text`].
fn times_parse(t: &str) -> Option<Vec<Option<At>>> {
    t.split('.').map(at_parse).collect()
}

// TRLC-LINKS: REQ-TC-906
/// One entry of [`times_text`]: `Some(None)` for `_`, `None` when it does not parse.
fn at_parse(x: &str) -> Option<Option<At>> {
    if x == "_" {
        return Some(None);
    }
    let mut c = x.chars().rev();
    let (f, b) = (c.next()?, c.next()?);
    let t: String = c.rev().collect();
    let bus = [('d', Bus::Dm), ('p', Bus::Pm)]
        .into_iter()
        .find(|k| k.0 == b)?
        .1;
    let forms = [
        ('-', None),
        ('s', Some(Access::Shared)),
        ('n', Some(Access::Near)),
        ('b', Some(Access::Bare)),
    ];
    let form = forms.into_iter().find(|k| k.0 == f)?.1;
    Some(Some((t.parse().ok()?, bus, form)))
}

/// What a node holds in one row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Claim {
    Mul,
    Alu,
    Mv,
    Bus(Bus),
    Call,
    Cond,
    Gather,
    Solo,
    NoAlu,
    NoComp,
}

/// The table and the nodes placed in it.
pub struct Rows<'c, 'a> {
    pub cx: &'c Ctx<'a>,
    pub p: &'c Params,
    pub ii: i32,
    pub(crate) mrt: Mrt,
    /// The time of each placed op (a guard's flag op: with its guard).
    pub t: Vec<Option<i32>>,
    claims: Vec<Vec<(i32, Claim)>>,
    /// The bus of each region with one bus.
    pub region_bus: Vec<Option<Bus>>,
    /// The guard's flag op, the guard, and the instructions between them.
    pub flag: Option<(usize, usize, i32)>,
    /// The form of each access [`Params::pairs`] limits (the exact times choose it per
    /// placement, [`Rows::set_form`]).
    form: Vec<Access>,
    /// Per op: an access on a level chain (REQ-TC-910), which walks its chain whatever its
    /// instruction holds, so it has no form to choose.
    level: Vec<bool>,
    /// Balanced MF orientation overrides under `Params::swing` (REQ-TC-912); empty and
    /// unused when `Params::swing` is off.
    orient_hint: Vec<Option<bool>>,
    /// Cached `Select`-coalesced value units under `Params::swing` (REQ-TC-912); empty when off.
    pub(crate) val_units: Vec<usize>,
    /// Cached per-unit register masks (respecting pins) under `Params::swing`; empty when off.
    pub(crate) base_mask: Vec<u16>,
    /// Cached per-unit `Params::apart` flags under `Params::swing` (including `Select` aliases).
    pub(crate) apart_unit: Vec<bool>,
    /// Hard `optMF` Mul/Alu half partition enforced in `pair_ok_dynamic` when non-empty.
    pub(crate) opt_pref: Vec<u16>,
    /// The packed-pair checks of the table's current packed set under `Params::swing`
    /// (REQ-TC-1277, REQ-TC-1300).
    pub(crate) pair_memo: std::cell::RefCell<crate::ims::swing::packed::PairMemo>,
}

/// Its name only: the state is large and holds references to shared data.
impl<'c, 'a> std::fmt::Debug for Rows<'c, 'a> {
    // TRLC-LINKS: REQ-TC-878
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Rows").finish_non_exhaustive()
    }
}

// TRLC-LINKS: REQ-TC-875
/// The guard's flag op, the guard and the flag's lead (the latency of their edge).
fn flag_of(cx: &Ctx) -> Option<(usize, usize, i32)> {
    let g = cx.g.ops.iter().position(|o| o.kind == Kind::Guard)?;
    let f = cx.g.prod[cx.g.ops[g].srcs[0]]?;
    let e = cx.g.edges.iter().find(|e| e.from == f && e.to == g)?;
    matches!(cx.unit(f), Unit::Alu).then_some((f, g, e.lat))
}

// TRLC-LINKS: REQ-TC-873, REQ-TC-875
/// Whether slot `s` has room for a claim that needs a quiet instruction: a register move,
/// a select's copy or the guard's quiet rows, a gather register, an access alone.
fn quiet_free(s: &crate::mrt::Slot, claim: Claim) -> bool {
    match claim {
        Claim::Mv => s.control_free() && s.mem_free(),
        Claim::Cond => s.empty() && !(s.no_alu || s.no_comp),
        _ => field_free(s, claim),
    }
}

// TRLC-LINKS: REQ-TC-873, REQ-TC-875
/// Whether the field of slot `s` that `claim` needs is free: no ALU op (the guard's quiet
/// rows), no compute, the gather register, no access beside one alone.
fn field_free(s: &crate::mrt::Slot, claim: Claim) -> bool {
    match claim {
        Claim::NoAlu => s.alu_free(),
        Claim::NoComp => s.compute_free(),
        Claim::Gather => s.gather.is_none(),
        _ => s.mem_free(),
    }
}

// TRLC-LINKS: REQ-TC-873
/// The field of slot `s` that claim `c` names an owner in (`None`: a bus or a flag).
fn owner_field(s: &mut crate::mrt::Slot, c: Claim) -> Option<&mut Option<usize>> {
    match c {
        Claim::Mul => Some(&mut s.mul),
        Claim::Alu => Some(&mut s.alu),
        Claim::Mv => Some(&mut s.mv),
        Claim::Call => Some(&mut s.call),
        Claim::Cond => Some(&mut s.cond),
        Claim::Gather => Some(&mut s.gather),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-873
/// The flag of slot `s` that claim `c` sets (`None`: an owner field or a bus).
fn flag_field(s: &mut crate::mrt::Slot, c: Claim) -> Option<&mut bool> {
    match c {
        Claim::Solo => Some(&mut s.solo_mem),
        Claim::NoAlu => Some(&mut s.no_alu),
        Claim::NoComp => Some(&mut s.no_comp),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-874
/// The fields of slot `s` that keep compute `claim` out (`quiet`: the guard, when its
/// quiet rows are there): the same field when taken, else the other compute field.
fn compute_holders(s: &crate::mrt::Slot, claim: Claim, quiet: Option<usize>) -> Vec<Option<usize>> {
    let ctl = [s.call, s.cond];
    let own = match claim {
        Claim::Mul if s.mul.is_some() => vec![s.mul],
        Claim::Mul => vec![s.alu, quiet],
        Claim::Alu if s.alu.is_some() => vec![s.alu, quiet],
        Claim::Alu => vec![s.mul, quiet],
        Claim::NoAlu => return vec![s.alu, s.cond],
        _ => return vec![s.mul, s.alu, s.cond],
    };
    own.into_iter().chain(ctl).collect()
}

// TRLC-LINKS: REQ-TC-874
/// The fields of slot `s` that keep a memory, move, gather or control `claim` out.
fn other_holders(s: &crate::mrt::Slot, claim: Claim, quiet: Option<usize>) -> Vec<Option<usize>> {
    match claim {
        Claim::Bus(b) if s.bus(b).is_some() && !s.solo_mem => vec![s.bus(b), s.mv, s.call, s.cond],
        Claim::Gather => vec![s.gather],
        Claim::Call | Claim::Cond => {
            vec![s.mul, s.alu, s.dm, s.pm, s.mv, s.call, s.cond, quiet]
        }
        _ => vec![s.dm, s.pm, s.mv, s.call, s.cond],
    }
}

// TRLC-LINKS: REQ-TC-873
/// The region of a plain access.
pub(crate) fn region_of(cx: &Ctx, o: usize) -> Option<usize> {
    match cx.g.ops[o].kind {
        Kind::Load { obj, .. } | Kind::Store { obj, .. } => Some(cx.d.objs[obj].region),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-873, REQ-TC-1012
/// One bus per region that is not a table: the description's, else DM while it has rows,
/// then PM within the conflict cache (largest regions first). Under `swing`, also balances
/// index-register pressure by placing `bus=any` non-table regions (e.g. `KSPILL`) on PM when
/// DM already hosts `>= 4` regions and PM has fewer regions and conflict-cache room.
fn region_buses(cx: &Ctx, ii: i32, swing: bool) -> Vec<Option<Bus>> {
    let mut count = vec![0i32; cx.d.regions.len()];
    (0..cx.g.ops.len())
        .filter_map(|o| region_of(cx, o))
        .for_each(|r| count[r] += 1);
    let pm = cx.m.pm();
    let pm_cap = (pm.sets * pm.ways) as i32;
    let (mut out, mut tally, mut free) = fixed_region_buses(cx, &count, (ii, pm_cap));
    free.sort_by_key(|&r| (std::cmp::Reverse(count[r]), r));
    for r in free {
        out[r] = Some(tally.place_free(count[r], swing));
    }
    out
}

// TRLC-LINKS: REQ-TC-873, REQ-TC-1012
/// Remaining bus room (`[DM, PM]`) and the number of regions on each bus while placing regions.
struct BusTally {
    room: [i32; 2],
    dm_regs: usize,
    pm_regs: usize,
}

impl BusTally {
    // TRLC-LINKS: REQ-TC-873, REQ-TC-1012
    /// Place one `bus=any` non-table region of `count` accesses and return its bus.
    fn place_free(&mut self, count: i32, swing: bool) -> Bus {
        let pm_for_iregs = swing && self.dm_regs >= 4 && self.pm_regs < self.dm_regs;
        let b = usize::from(self.room[1] >= count && (self.room[0] < count || pm_for_iregs));
        self.room[b] -= count;
        if b == 1 {
            self.pm_regs += 1;
        } else {
            self.dm_regs += 1;
        }
        [Bus::Dm, Bus::Pm][b]
    }
}

// TRLC-LINKS: REQ-TC-873, REQ-TC-1012
/// Buses of the regions the description fixes, the tally after them, and the free
/// (`bus=any`, not a table) regions still to place.
fn fixed_region_buses(
    cx: &Ctx,
    count: &[i32],
    (ii, pm_cap): (i32, i32),
) -> (Vec<Option<Bus>>, BusTally, Vec<usize>) {
    use crate::desc::Bus as DBus;
    let mut out = vec![None; count.len()];
    let mut free: Vec<usize> = Vec::new();
    let mut t = BusTally {
        room: [ii - 4, ii.min(pm_cap) - 2],
        dm_regs: 0,
        pm_regs: 0,
    };
    let mut any_tab = 0i32;
    for (r, reg) in cx.d.regions.iter().enumerate() {
        match reg.bus {
            DBus::Dm => {
                (out[r], t.room[0]) = (Some(Bus::Dm), t.room[0] - count[r]);
                t.dm_regs += usize::from(count[r] > 0);
            }
            DBus::Pm => {
                (out[r], t.room[1]) = (Some(Bus::Pm), t.room[1] - count[r]);
                t.pm_regs += usize::from(count[r] > 0);
            }
            DBus::Any if reg.kind != RegionKind::Table => free.push(r),
            DBus::Any => {
                t.room[0] -= count[r] / 2;
                any_tab += count[r];
            }
        }
    }
    t.dm_regs += usize::from(any_tab > pm_cap);
    t.pm_regs += usize::from(any_tab > 0);
    (out, t, free)
}

impl<'c, 'a> Rows<'c, 'a> {
    // TRLC-LINKS: REQ-TC-873, REQ-TC-910
    pub fn new(cx: &'c Ctx<'a>, p: &'c Params, ii: i32) -> Self {
        let n = cx.g.ops.len();
        let (val_units, base_mask, apart_unit) = if p.swing {
            crate::ims::swing::orient::init_tables(cx, p)
        } else {
            (Vec::new(), Vec::new(), Vec::new())
        };
        let mut r = Rows {
            cx,
            p,
            ii,
            mrt: Mrt::new(ii, cx.m.pm(), 0),
            t: vec![None; n],
            claims: vec![Vec::new(); n],
            region_bus: region_buses(cx, ii, p.swing),
            flag: flag_of(cx),
            form: vec![Access::Shared; n],
            level: vec![false; n],
            orient_hint: Vec::new(),
            val_units,
            base_mask,
            apart_unit,
            opt_pref: Vec::new(),
            pair_memo: Default::default(),
        };
        if p.chains && p.levels {
            let hot: Vec<usize> = p.hot.iter().copied().collect();
            let laid = crate::laid::Laid::with_levels(cx, (&hot, true));
            laid.runs
                .iter()
                .flat_map(|x| &x.ops)
                .for_each(|&o| r.level[o] = true);
        }
        r.form = r.forms_by_order();
        r
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// The forms [`Params::pairs`] gives when the order decides: the accesses of places at
    /// producer-given offsets after the first `pairs` in statement order go bare.
    fn forms_by_order(&self) -> Vec<Access> {
        let n = self.cx.g.ops.len();
        let Some(k) = self.p.pairs else {
            return vec![Access::Shared; n];
        };
        let mut seen = 0u32;
        (0..n)
            .map(|o| {
                let limited = self.may_pair(o) && self.offset(o);
                seen += u32::from(limited);
                match limited && seen > k {
                    true => Access::Bare,
                    false => Access::Shared,
                }
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-899, REQ-TC-908, REQ-TC-910
    /// Whether the form of plain access `o` is chosen (with `alone` 0): of a place at
    /// producer-given offsets under a limit ([`Params::pairs`]), of any place with chain-step
    /// counting ([`Params::chains`]).
    pub(crate) fn may_pair(&self, o: usize) -> bool {
        let plain = self.cx.unit(o) == Unit::Mem
            && !matches!(
                self.cx.g.ops[o].kind,
                Kind::Store { lane: Some(_), .. }
                    | Kind::Store { swap: true, .. }
                    | Kind::Store { junk_y: true, .. }
            );
        let limited = (self.p.pairs.is_some() && self.offset(o)) || self.p.chains;
        let formed = plain && !self.level[o];
        self.p.alone == 0 && formed && limited
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// The form of access `o` at its next placement ([`Rows::may_pair`] accesses only).
    pub(crate) fn set_form(&mut self, o: usize, form: Access) {
        if self.may_pair(o) {
            self.form[o] = form;
        }
    }

    // TRLC-LINKS: REQ-TC-914
    /// The current access form of op `o`.
    pub(crate) fn form_of(&self, o: usize) -> Access {
        self.form[o]
    }

    // TRLC-LINKS: REQ-TC-906
    /// Where placed node `o` is: its time, the bus of its access (DM for a node without
    /// one) and the form of an access [`Rows::may_pair`] limits.
    pub(crate) fn placed(&self, o: usize) -> Option<At> {
        let t = self.t[o]?;
        let bus = self.claims[o].iter().find_map(|c| match c.1 {
            Claim::Bus(b) => Some(b),
            _ => None,
        });
        let form = self.may_pair(o).then(|| self.form[o]);
        Some((t, bus.unwrap_or(Bus::Dm), form))
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// The claims of [`Rows::template`] (at `t` on `bus`) with access `o` in `form` when
    /// [`Rows::may_pair`] limits it.
    pub(crate) fn template_as(
        &self,
        o: usize,
        (t, bus): (i32, Bus),
        form: Access,
    ) -> Vec<(i32, Claim)> {
        if !self.may_pair(o) {
            return self.template(o, t, bus);
        }
        let mut c = vec![(t, Claim::Bus(bus))];
        match form {
            Access::Shared => {}
            Access::Near => c.push((t, Claim::Solo)),
            Access::Bare => c.extend([(t, Claim::Solo), (t, Claim::NoComp)]),
        }
        c
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// [`Rows::plan_on`] (at `t` on `bus`) with access `o` in `form`
    /// ([`Rows::template_as`]).
    pub(crate) fn plan_as(
        &self,
        o: usize,
        (t, bus): (i32, Bus),
        form: Access,
    ) -> Option<Vec<(i32, Claim)>> {
        if t < self.lead(o) || !self.hazards_ok(o, t) {
            return None;
        }
        let c = self.template_as(o, (t, bus), form);
        c.iter().all(|&x| self.free(o, x)).then_some(c)
    }

    // TRLC-LINKS: REQ-TC-873
    /// Whether op `o` is a plain load (it may get further load instructions).
    pub fn is_load(&self, o: usize) -> bool {
        matches!(self.cx.g.ops[o].kind, Kind::Load { via: false, .. })
    }

    // TRLC-LINKS: REQ-TC-875
    /// Whether op `o` is a node of its own (not the guard's flag op).
    pub fn is_node(&self, o: usize) -> bool {
        self.flag.is_none_or(|f| f.0 != o)
    }

    // TRLC-LINKS: REQ-TC-875
    /// The node op `o` belongs to and its time offset in it.
    pub fn node_of(&self, o: usize) -> (usize, i32) {
        match self.flag {
            Some((f, g, q)) if f == o => (g, -q),
            _ => (o, 0),
        }
    }

    // TRLC-LINKS: REQ-TC-873
    /// Whether access `o` goes alone in its instruction.
    fn alone(&self, o: usize) -> bool {
        let offset = self.offset(o);
        let solo = matches!(
            self.cx.g.ops[o].kind,
            Kind::Store { swap: true, .. } | Kind::Store { junk_y: true, .. }
        );
        let by_setting = match self.p.alone {
            0 => self.form[o] != Access::Shared,
            1 => offset,
            _ => true,
        };
        solo || by_setting
    }

    // TRLC-LINKS: REQ-TC-873
    /// Whether access `o` is of a place at producer-given offsets (not a table, record or
    /// scratch, whose words the engine lays out).
    pub(crate) fn offset(&self, o: usize) -> bool {
        region_of(self.cx, o).is_some_and(|r| {
            !matches!(
                self.cx.d.regions[r].kind,
                RegionKind::Table | RegionKind::Record | RegionKind::Scratch
            )
        })
    }

    // TRLC-LINKS: REQ-TC-901
    /// The word plain access `o` reads or writes when its place does not move between
    /// iterations (a fixed region, a stream of step 0): its producer-given offset; `None`
    /// for any other place, whose near accesses ride moving chains.
    pub(crate) fn still_word(&self, o: usize) -> Option<i64> {
        let obj = match self.cx.g.ops[o].kind {
            Kind::Load { obj, .. } | Kind::Store { obj, .. } => obj,
            _ => return None,
        };
        let still = matches!(
            self.cx.d.regions[self.cx.d.objs[obj].region].kind,
            RegionKind::Fixed
                | RegionKind::Stream {
                    step: 0,
                    circ: false
                }
        );
        still.then(|| i64::from(self.cx.d.objs[obj].at.unwrap_or(0)))
    }

    // TRLC-LINKS: REQ-TC-890
    /// The claims that keep an access at `t` alone in its instruction: no other access or
    /// move, and (settings `alone` 3) no compute.
    fn solo(&self, t: i32) -> Vec<(i32, Claim)> {
        let mut c = vec![(t, Claim::Solo)];
        if self.p.alone >= 3 {
            c.push((t, Claim::NoComp));
        }
        c
    }

    // TRLC-LINKS: REQ-TC-873, REQ-TC-911
    /// The buses access `o` may take: DM first by default, PM first under `Params::swing`.
    pub(crate) fn buses(&self, o: usize) -> Vec<Bus> {
        match region_of(self.cx, o).and_then(|r| self.region_bus[r]) {
            Some(b) => vec![b],
            None if self.p.swing => vec![Bus::Pm, Bus::Dm],
            None => vec![Bus::Dm, Bus::Pm],
        }
    }

    // TRLC-LINKS: REQ-TC-873
    /// The claims of a plain access of `o` on `bus` at `t`.
    pub(crate) fn access(&self, o: usize, t: i32, bus: Bus) -> Vec<(i32, Claim)> {
        if self.may_pair(o) {
            return self.template_as(o, (t, bus), self.form[o]);
        }
        let mut c = vec![(t, Claim::Bus(bus))];
        if self.alone(o) {
            c.extend(self.solo(t));
        }
        c
    }

    // TRLC-LINKS: REQ-TC-873
    /// The claims of node `o` at `t` on `bus` (accesses), by its instruction template.
    pub(crate) fn template(&self, o: usize, t: i32, bus: Bus) -> Vec<(i32, Claim)> {
        match self.cx.unit(o) {
            Unit::Mul => vec![(t, Claim::Mul)],
            Unit::Alu => vec![(t, Claim::Alu)],
            Unit::Move => vec![(t, Claim::Mv)],
            Unit::Sel => vec![(t - 1, Claim::Alu), (t, Claim::Cond)],
            Unit::Call => self.guard_block(t),
            _ => self.mem_template(o, t, bus),
        }
    }

    // TRLC-LINKS: REQ-TC-873
    /// The claims of an access node `o` at `t` on `bus`: a broadcast through a register
    /// (the load, then the move), a gather (the index move, the gather register held to
    /// the load), a lane store (the move, then the store; or one conditional store alone
    /// without compute, [`Ctx::tf_lane`]), a plain access.
    fn mem_template(&self, o: usize, t: i32, bus: Bus) -> Vec<(i32, Claim)> {
        let k = &self.cx.g.ops[o].kind;
        let mut c = match self.cx.unit(o) {
            Unit::Via => vec![(t - 1, Claim::Bus(bus)), (t, Claim::Mv)],
            Unit::Gather => {
                let lead = gather_lead(&self.cx.m, k);
                let held = (t - lead..=t).map(|u| (u, Claim::Gather));
                let ends = [
                    (t - lead, Claim::Mv),
                    (t, Claim::Bus(Bus::Dm)),
                    (t, Claim::Solo),
                ];
                return ends.into_iter().chain(held).collect();
            }
            _ if self.cx.tf_lane(o) => {
                return vec![(t, Claim::Bus(bus)), (t, Claim::Solo), (t, Claim::NoComp)];
            }
            _ if matches!(k, Kind::Store { lane: Some(_), .. }) => {
                vec![(t - 1, Claim::Mv), (t, Claim::Bus(bus))]
            }
            _ => return self.access(o, t, bus),
        };
        let at = c
            .iter()
            .find(|x| matches!(x.1, Claim::Bus(_)))
            .map_or(t, |x| x.0);
        c.extend(self.solo(at));
        c
    }

    // TRLC-LINKS: REQ-TC-875
    /// The guard's block with the call at `t`: the flag op, the ALU-quiet instructions to
    /// the call, the compute-free one before it where the machine stalls a conditional call
    /// after a compute, the call alone.
    fn guard_block(&self, t: i32) -> Vec<(i32, Claim)> {
        let mut c = vec![(t, Claim::Call)];
        let Some((_, _, q)) = self.flag else {
            return c;
        };
        c.push((t - q, Claim::Alu));
        c.extend((t - q + 1..t).map(|u| (u, Claim::NoAlu)));
        if self.cx.m.clear_dist(Hazard::CondBranchAfterCompute) > 1 {
            c.push((t - 1, Claim::NoComp));
        }
        c
    }

    // TRLC-LINKS: REQ-TC-873, REQ-TC-912
    /// Whether a multiply `m` and an ALU op `a` may share the compute field: both have
    /// multifunction roles, no value in two roles or kept out of packed instructions.
    pub(crate) fn pair_ok(&self, m: Option<usize>, a: Option<usize>) -> bool {
        let (Some(m), Some(a)) = (m, a) else {
            return true;
        };
        if self.p.swing {
            return crate::ims::swing::packed::pair_ok_kept(self, (m, a));
        }
        self.pair_ok_as((m, a), &|v| v)
    }

    // TRLC-LINKS: REQ-TC-873, REQ-TC-909
    /// [`Rows::pair_ok`] of multiply `m` and ALU op `a` with each operand value `v` read as
    /// `read(v)` (a skipped second load's readers read the first load, REQ-TC-909).
    pub(crate) fn pair_ok_as(&self, (m, a): (usize, usize), read: &dyn Fn(usize) -> usize) -> bool {
        let g = &self.cx.g;
        let srcs = g.ops[m].srcs.iter().chain(&g.ops[a].srcs);
        let mut vals: Vec<usize> = srcs.map(|&v| read(v)).collect();
        let n = vals.len();
        vals.sort_unstable();
        vals.dedup();
        let roles = self.orient_as(m, read).is_some() && self.orient_as(a, read).is_some();
        roles && vals.len() == n && !vals.iter().any(|v| self.p.apart.contains(v))
    }

    // TRLC-LINKS: REQ-TC-873, REQ-TC-876, REQ-TC-912
    /// How op `o` reads its operands in a packed instruction: each in the role group its
    /// value prefers (`Some(true)`: a commutative op's operands exchanged); `None`: no way,
    /// the op is never packed. Under `Params::swing`, returns the balanced hint when present.
    pub(crate) fn orient(&self, o: usize) -> Option<bool> {
        if let Some(&Some(sw)) = self.orient_hint.get(o) {
            return Some(sw);
        }
        self.orient_as(o, &|v| v)
    }

    // TRLC-LINKS: REQ-TC-912
    /// Store deterministic balanced MF orientation hints for `Params::swing`.
    pub(crate) fn set_orient_hints(&mut self, hints: Vec<Option<bool>>) {
        self.orient_hint = hints;
    }

    // TRLC-LINKS: REQ-TC-913
    /// Snapshot the current balanced MF orientation hints (for local-repair rollback).
    pub(crate) fn orient_hints(&self) -> Vec<Option<bool>> {
        self.orient_hint.clone()
    }

    // TRLC-LINKS: REQ-TC-912
    /// Set the hard `optMF` Mul/Alu half partition enforced by `pair_ok_dynamic` under swing.
    pub(crate) fn set_opt_pref(&mut self, pref: Vec<u16>) {
        self.opt_pref = pref;
        self.pair_memo = Default::default();
    }

    // TRLC-LINKS: REQ-TC-873, REQ-TC-909
    /// [`Rows::orient`] with each operand value `v` read as `read(v)`.
    fn orient_as(&self, o: usize, read: &dyn Fn(usize) -> usize) -> Option<bool> {
        let roles = self.cx.roles[o].as_ref()?;
        let srcs = &self.cx.g.ops[o].srcs;
        let fits = |swap: bool| {
            roles.iter().enumerate().all(|(k, role)| {
                let v = read(srcs[if swap && roles.len() == 2 { 1 - k } else { k }]);
                self.cx.pref[v] == 0 || self.cx.pref[v] == self.cx.m.group(*role)
            })
        };
        let swaps = crate::prep::commutes(&self.cx.g.ops[o].kind) && roles.len() == 2;
        [false, true]
            .into_iter()
            .find(|&sw| (!sw || swaps) && fits(sw))
    }

    // TRLC-LINKS: REQ-TC-873
    /// Whether row `t` has room for `claim` of op `o`.
    pub(crate) fn free(&self, o: usize, (t, claim): (i32, Claim)) -> bool {
        let s = self.mrt.at(t);
        match claim {
            Claim::Mul | Claim::Alu => self.compute_free(o, t, claim),
            Claim::Bus(b) => self.mrt.bus_free(t, b),
            Claim::Call => s.empty() && !self.mrt.in_tail(t, self.tail()),
            _ => quiet_free(s, claim),
        }
    }

    // TRLC-LINKS: REQ-TC-873
    /// Whether row `t` has room for compute `claim` (a multiply or an ALU op) of op `o`:
    /// no call or conditional copy, its field free, and a packed pair allowed.
    fn compute_free(&self, o: usize, t: i32, claim: Claim) -> bool {
        let s = self.mrt.at(t);
        let open = s.call.is_none() && s.cond.is_none();
        let field = if claim == Claim::Mul {
            s.mul.is_none() && !s.no_comp
        } else {
            s.alu_open()
        };
        open && field && self.pairs_with(o, s, claim)
    }

    // TRLC-LINKS: REQ-TC-873
    /// Whether op `o`'s `claim` may share slot `s` with the compute op already there: a
    /// select's compare takes no multiply beside it; else the packed-pair rules.
    fn pairs_with(&self, o: usize, s: &crate::mrt::Slot, claim: Claim) -> bool {
        if claim == Claim::Mul {
            return self.pair_ok(Some(o), s.alu);
        }
        if self.cx.unit(o) == Unit::Sel {
            return s.mul.is_none();
        }
        let a = self.flag.filter(|f| f.1 == o).map_or(o, |f| f.0);
        self.pair_ok(s.mul, Some(a))
    }

    // TRLC-LINKS: REQ-TC-859, REQ-TC-939, REQ-TC-978
    /// The loop's last instructions a guard may not be in: a call guard's call returns with
    /// RTS; an exit or tracked guard leaves the loop by a CALL or a JUMP, which the
    /// assembler refuses there in compiler output all the same.
    fn tail(&self) -> i32 {
        self.cx.m.call_tail()
    }

    // TRLC-LINKS: REQ-TC-873
    /// The claims node `o` would hold at `t`, when every one has room and no hazard rule
    /// is met (the first bus with room for an access).
    pub(crate) fn plan(&self, o: usize, t: i32) -> Option<Vec<(i32, Claim)>> {
        if t < self.lead(o) || !self.hazards_ok(o, t) {
            return None;
        }
        self.buses(o)
            .into_iter()
            .map(|b| self.template(o, t, b))
            .find(|c| c.iter().all(|&x| self.free(o, x)))
    }

    // TRLC-LINKS: REQ-TC-873
    /// Instructions node `o` holds before its time.
    pub(crate) fn lead(&self, o: usize) -> i32 {
        let k = &self.cx.g.ops[o].kind;
        match self.cx.unit(o) {
            Unit::Sel | Unit::Via => 1,
            Unit::Call => self.flag.map_or(0, |f| f.2),
            Unit::Gather => gather_lead(&self.cx.m, k),
            Unit::Mem if self.cx.tf_lane(o) => 0,
            Unit::Mem if matches!(k, Kind::Store { lane: Some(_), .. }) => 1,
            _ => 0,
        }
    }

    // TRLC-LINKS: REQ-TC-873, REQ-TC-895
    /// The claims node `o` would hold at `t` on `bus` (an access's bus fixed), when every one
    /// has room and no hazard rule is met.
    pub(crate) fn plan_on(&self, o: usize, t: i32, bus: Bus) -> Option<Vec<(i32, Claim)>> {
        if t < self.lead(o) || !self.hazards_ok(o, t) {
            return None;
        }
        let c = self.template(o, t, bus);
        c.iter().all(|&x| self.free(o, x)).then_some(c)
    }

    // TRLC-LINKS: REQ-TC-873, REQ-TC-895
    /// Place node `o` at `t` on `bus` when it fits there.
    pub(crate) fn put_on(&mut self, o: usize, t: i32, bus: Bus) -> bool {
        let Some(c) = self.plan_on(o, t, bus) else {
            return false;
        };
        self.hold(o, c);
        self.set_time(o, t);
        true
    }

    // TRLC-LINKS: REQ-TC-873
    /// Whether node `o` fits at `t`.
    pub fn fits(&self, o: usize, t: i32) -> bool {
        self.plan(o, t).is_some()
    }

    // TRLC-LINKS: REQ-TC-873
    /// Place node `o` at `t` when it fits.
    pub fn put(&mut self, o: usize, t: i32) -> bool {
        crate::effort::tick(1);
        let Some(c) = self.plan(o, t) else {
            return false;
        };
        self.hold(o, c);
        self.set_time(o, t);
        true
    }

    // TRLC-LINKS: REQ-TC-873
    /// Node `o` is at `t` (a guard's flag op with it).
    fn set_time(&mut self, o: usize, t: i32) {
        self.t[o] = Some(t);
        if let Some((f, _, q)) = self.flag.filter(|f| f.1 == o) {
            self.t[f] = Some(t - q);
        }
    }

    // TRLC-LINKS: REQ-TC-873, REQ-TC-879, REQ-TC-891
    /// Move placed node `o` to the first of `times` where it fits; it stays where it was
    /// when none does (its old claims are restored as they were, so a move never loses it).
    pub fn move_first(&mut self, o: usize, times: impl IntoIterator<Item = i32>) {
        let Some(old) = self.t[o] else {
            return;
        };
        let held = self.claims[o].clone();
        self.take(o);
        if !times.into_iter().any(|t| self.put(o, t)) {
            self.hold(o, held);
            self.set_time(o, old);
        }
    }

    // TRLC-LINKS: REQ-TC-873
    /// Record `claims` of op `o` in the table.
    pub(crate) fn hold(&mut self, o: usize, claims: Vec<(i32, Claim)>) {
        let alu = self.flag.filter(|f| f.1 == o).map_or(o, |f| f.0);
        for &(t, c) in &claims {
            let who = if c == Claim::Alu { alu } else { o };
            self.mark(t, c, Some(who));
        }
        self.claims[o].extend(claims);
    }

    // TRLC-LINKS: REQ-TC-873
    /// Take node `o` out of the table (the undo of [`Rows::put`]).
    pub fn take(&mut self, o: usize) {
        for (t, c) in std::mem::take(&mut self.claims[o]) {
            self.mark(t, c, None);
        }
        self.t[o] = None;
        if let Some((f, _, _)) = self.flag.filter(|f| f.1 == o) {
            self.t[f] = None;
        }
    }

    // TRLC-LINKS: REQ-TC-913
    /// Snapshot `(time, claims)` of placed node `o` for lossless rollback in local repair.
    pub(crate) fn snapshot(&self, o: usize) -> Option<(i32, Vec<(i32, Claim)>)> {
        Some((self.t[o]?, self.claims[o].clone()))
    }

    // TRLC-LINKS: REQ-TC-913
    /// Restore node `o` to its exact previously snapshotted `(time, claims)`.
    pub(crate) fn restore(&mut self, o: usize, old: i32, claims: Vec<(i32, Claim)>) {
        self.hold(o, claims);
        self.set_time(o, old);
    }

    // TRLC-LINKS: REQ-TC-873
    /// Set (`who` given) or clear claim `c` in row `t`.
    fn mark(&mut self, t: i32, c: Claim, who: Option<usize>) {
        if let Claim::Bus(b) = c {
            match who {
                Some(p) => self.mrt.put_bus(t, b, p),
                None => self.mrt.drop_bus(t, b),
            }
            return;
        }
        let s = self.mrt.at_mut(t);
        if let Some(f) = owner_field(s, c) {
            *f = who;
        } else if let Some(f) = flag_field(s, c) {
            *f = who.is_some();
        }
    }

    // TRLC-LINKS: REQ-TC-873
    /// The bus node `o` holds at time `t`.
    pub(crate) fn bus_at(&self, o: usize, t: i32) -> Option<Bus> {
        self.claims[o].iter().find_map(|&(u, c)| match c {
            Claim::Bus(b) if u == t => Some(b),
            _ => None,
        })
    }

    // TRLC-LINKS: REQ-TC-874
    /// The nodes holding anything in the rows `lo..=hi`.
    pub(crate) fn owners(&self, lo: i32, hi: i32) -> Vec<usize> {
        let mut out: Vec<usize> = Vec::new();
        for t in lo..=hi {
            let s = self.mrt.at(t);
            let f = [s.mul, s.alu, s.mv, s.dm, s.pm, s.call, s.cond, s.gather];
            out.extend(f.into_iter().flatten().map(|o| self.node_of(o).0));
            if s.no_alu || s.no_comp {
                out.extend(self.flag.map(|f| f.1));
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-912
    /// The nodes whose fields keep `claim` of op `o` out of row `t`.
    fn holders(&self, o: usize, (t, claim): (i32, Claim)) -> Vec<usize> {
        let s = self.mrt.at(t);
        let quiet = if s.no_alu || s.no_comp {
            self.flag.map(|f| f.1)
        } else {
            None
        };
        let mut fields = match claim {
            Claim::Mul | Claim::Alu | Claim::NoAlu | Claim::NoComp => {
                compute_holders(s, claim, quiet)
            }
            _ => other_holders(s, claim, quiet),
        };
        if self.p.swing {
            fields.push(self.incompatible_partner(o, s, claim));
        }
        let own = self.node_of(o).0;
        fields
            .into_iter()
            .flatten()
            .map(|x| self.node_of(x).0)
            .filter(|&x| x != own)
            .collect()
    }

    // TRLC-LINKS: REQ-TC-912
    /// Opposite compute op in slot `s` that cannot MF-pack with `o`, so `blockers` prices
    /// and evicts both ops of an incompatible packed row instead of sweeping `owners`.
    fn incompatible_partner(&self, o: usize, s: &crate::mrt::Slot, claim: Claim) -> Option<usize> {
        match claim {
            Claim::Mul => s.alu.filter(|_| !self.pairs_with(o, s, Claim::Mul)),
            Claim::Alu => s.mul.filter(|_| !self.pairs_with(o, s, Claim::Alu)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-874
    /// The nodes to evict for node `o` at `t`: the holders of the fields its claims lack,
    /// on the bus where they are fewest.
    pub(crate) fn blockers(&self, o: usize, t: i32) -> Vec<usize> {
        crate::effort::tick(1);
        let of = |b: Bus| {
            let mut v: Vec<usize> = self
                .template(o, t, b)
                .into_iter()
                .filter(|&c| !self.free(o, c))
                .flat_map(|c| self.holders(o, c))
                .collect();
            v.sort_unstable();
            v.dedup();
            v
        };
        let all = self.buses(o).into_iter().map(of);
        all.min_by_key(Vec::len).unwrap_or_default()
    }

    // TRLC-LINKS: REQ-TC-873
    /// The compute op of node `o` that the hazard rules see, and its time for the node at `t`.
    pub(crate) fn compute_of(&self, o: usize, t: i32) -> Option<(usize, i32)> {
        match self.cx.unit(o) {
            Unit::Mul | Unit::Alu => Some((o, t)),
            Unit::Sel => Some((o, t - 1)),
            Unit::Call => self.flag.map(|f| (f.0, t - f.2)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-873, REQ-TC-783
    /// Stall-free placement of node `o` at `t`: no fixed-point compute right after a float
    /// multiply, and no multiply reading two results of one instruction too early.
    fn hazards_ok(&self, o: usize, t: i32) -> bool {
        let Some((c, tc)) = self.compute_of(o, t) else {
            return true;
        };
        let k = &self.cx.g.ops[c].kind;
        let fmul = |x: &Kind| *x == Kind::Compute(Opc::FMul);
        let fixed_late = fixed_operand(k) && self.near(tc, -1, &fmul);
        let mul_early = fmul(k) && self.near(tc, 1, &|x: &Kind| fixed_operand(x));
        !fixed_late && !mul_early && self.fresh_ok(c, tc)
    }

    // TRLC-LINKS: REQ-TC-783
    /// Whether a compute matching `f` sits within the fixed-after-float-multiply stall
    /// distance of `t`, before it (`dir` -1) or after it (1).
    fn near(&self, t: i32, dir: i32, f: &dyn Fn(&Kind) -> bool) -> bool {
        let fd = self.cx.m.clear_dist(Hazard::FmulToFixed);
        (1..fd).any(|d| {
            let s = self.mrt.at(t + dir * d);
            [s.mul, s.alu]
                .into_iter()
                .flatten()
                .any(|p| f(&self.cx.g.ops[p].kind))
        })
    }

    // TRLC-LINKS: REQ-TC-783
    /// With op `c` at `tc`: every float multiply among `c` and the readers of its results
    /// reads two results of one instruction only at the model's clear distance.
    fn fresh_ok(&self, c: usize, tc: i32) -> bool {
        let g = &self.cx.g;
        let at = |o: usize| if o == c { Some(tc) } else { self.t[o] };
        let cd = self.cx.m.clear_dist(Hazard::MulOperandsFresh);
        let ok = |m: usize| {
            let w: Vec<Option<i32>> = g.ops[m]
                .srcs
                .iter()
                .map(|&v| g.prod[v].filter(|&p| !self.is_load(p)).and_then(at))
                .collect();
            match (
                at(m),
                w.first().copied().flatten(),
                w.get(1).copied().flatten(),
            ) {
                (Some(tm), Some(a), Some(b)) if a == b => tm - a >= cd,
                _ => true,
            }
        };
        let fmul = |o: &usize| g.ops[*o].kind == Kind::Compute(Opc::FMul);
        let readers = g.ops[c]
            .dsts
            .iter()
            .flat_map(|&v| g.uses[v].iter().map(|u| u.0));
        std::iter::once(c).chain(readers).filter(fmul).all(ok)
    }
}
