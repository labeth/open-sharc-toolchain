// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The modulo reservation table: what each of the II instruction slots of the loop body
//! holds, and the PM-bus fetch-conflict sets (docs/design/ksyn.md 5.2).

use sharc_isa::machine::PmConflict;

/// A data bus of a memory access.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Bus {
    Dm,
    Pm,
}

/// One instruction slot; fields hold part indices.
#[derive(Clone, Debug, Default)]
pub struct Slot {
    pub mul: Option<usize>,
    pub alu: Option<usize>,
    pub dm: Option<usize>,
    pub pm: Option<usize>,
    /// A register transfer (no memory access may share the instruction).
    pub mv: Option<usize>,
    /// The guard call (nothing else in the instruction).
    pub call: Option<usize>,
    /// A select's conditional copy (nothing else in the instruction).
    pub cond: Option<usize>,
    /// A gather whose index the gather modify register holds here (from its transfer to its
    /// load).
    pub gather: Option<usize>,
    /// No compute here (the instruction before a conditional call).
    pub no_comp: bool,
    /// No ALU op here (between the guard's flag and its call).
    pub no_alu: bool,
    /// A store that has no encoding beside another access (an S-register or universal
    /// register source) holds this instruction's memory slots.
    pub solo_mem: bool,
}

impl Slot {
    // TRLC-LINKS: REQ-TC-781
    /// Whether nothing occupies the slot.
    pub fn empty(&self) -> bool {
        self.compute_free() && self.mem_free() && self.control_free()
    }
    // TRLC-LINKS: REQ-TC-781
    /// Whether no multiplier or ALU op (nor a conditional copy) occupies the slot.
    pub fn compute_free(&self) -> bool {
        self.mul.is_none() && self.alu.is_none() && self.cond.is_none()
    }
    // TRLC-LINKS: REQ-TC-781
    /// Whether an ALU op may go here (none yet, and no guard rule keeps it out).
    pub fn alu_open(&self) -> bool {
        self.alu.is_none() && !self.no_alu && !self.no_comp
    }
    // TRLC-LINKS: REQ-TC-781, REQ-TC-788
    /// Whether no op that sets the ALU flags (an ALU op or a select's copy) is here.
    pub fn alu_free(&self) -> bool {
        self.alu.is_none() && self.cond.is_none()
    }
    // TRLC-LINKS: REQ-TC-781
    /// Whether no register transfer, call or conditional copy occupies the slot.
    pub fn control_free(&self) -> bool {
        self.mv.is_none() && self.call.is_none() && self.cond.is_none()
    }
    // TRLC-LINKS: REQ-TC-781
    /// Whether the instruction may take another memory access (no solo store, transfer or call).
    pub fn takes_mem(&self) -> bool {
        !self.solo_mem && self.control_free()
    }
    // TRLC-LINKS: REQ-TC-781
    /// Whether no memory access occupies the slot.
    pub fn mem_free(&self) -> bool {
        self.dm.is_none() && self.pm.is_none()
    }
    // TRLC-LINKS: REQ-TC-781
    /// The part on `bus`.
    pub fn bus(&self, bus: Bus) -> Option<usize> {
        match bus {
            Bus::Dm => self.dm,
            Bus::Pm => self.pm,
        }
    }
}

/// The table of one attempt.
#[derive(Clone, Debug)]
pub struct Mrt {
    pub ii: i32,
    pub slots: Vec<Slot>,
    pm: PmConflict,
    /// Emission rotation: the loop body starts at schedule time `rotation`.
    rotation: i32,
    /// PM accesses per conflict set.
    sets: Vec<u32>,
    /// The table's generation: a number no other table of the process has had, renewed by
    /// every change ([`Mrt::at_mut`]); a clone shares it until either changes.
    generation: u64,
}

thread_local! {
    /// The next generation of a table on this thread: the thread's number in the high bits.
    static NEXT_GENERATION: std::cell::Cell<u64> = std::cell::Cell::new({
        static THREADS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        THREADS.fetch_add(1, std::sync::atomic::Ordering::Relaxed) << 40
    });
}

// TRLC-LINKS: REQ-TC-1277
/// A generation no table of the process has had.
fn fresh_generation() -> u64 {
    NEXT_GENERATION.with(|n| {
        let g = n.get();
        n.set(g + 1);
        g
    })
}

impl Mrt {
    // TRLC-LINKS: REQ-TC-859
    /// Whether schedule time `t` is among the last `n` instructions of the loop body.
    pub fn in_tail(&self, t: i32, n: i32) -> bool {
        (t - self.rotation).rem_euclid(self.ii) >= self.ii - n
    }

    // TRLC-LINKS: REQ-TC-781
    pub fn new(ii: i32, pm: PmConflict, rotation: i32) -> Mrt {
        Mrt {
            ii,
            slots: vec![Slot::default(); ii as usize],
            pm,
            rotation,
            sets: vec![0; pm.sets as usize],
            generation: fresh_generation(),
        }
    }
    // TRLC-LINKS: REQ-TC-782
    /// The table made `slack` instructions longer than `ii` without wrapping into its start
    /// (a score for search: a kernel that needs them is not one of `ii`); times before 0
    /// still wrap to the end of `ii`.
    pub fn with_slack(mut self, slack: i32) -> Mrt {
        self.slots
            .resize((self.ii + slack) as usize, Slot::default());
        self
    }
    // TRLC-LINKS: REQ-TC-781
    #[inline]
    pub fn at(&self, t: i32) -> &Slot {
        &self.slots[self.index(t)]
    }
    // TRLC-LINKS: REQ-TC-781
    pub fn at_mut(&mut self, t: i32) -> &mut Slot {
        self.generation = fresh_generation();
        let i = self.index(t);
        &mut self.slots[i]
    }
    // TRLC-LINKS: REQ-TC-781
    #[inline]
    fn index(&self, t: i32) -> usize {
        // Most times are already a row: no division for them (the hot path of the placement).
        if (t as u32 as usize) < self.slots.len() {
            return t as usize;
        }
        let t = if t < 0 { t.rem_euclid(self.ii) } else { t };
        t.rem_euclid(self.slots.len() as i32) as usize
    }
    // TRLC-LINKS: REQ-TC-1277
    /// The table's generation: equal for two readings only when nothing changed between them.
    pub fn generation(&self) -> u64 {
        self.generation
    }
    // TRLC-LINKS: REQ-TC-781
    /// The rows of the loop body, times 0 to II - 1 (the slack rows of [`Mrt::with_slack`]
    /// left out), as [`Mrt::at`] gives them.
    #[inline]
    pub fn rows(&self) -> &[Slot] {
        &self.slots[..self.ii as usize]
    }
    // TRLC-LINKS: REQ-TC-781, REQ-TC-783
    /// The conflict-cache set of the fetch a PM access at schedule time `t` conflicts with.
    pub fn pm_set(&self, t: i32) -> usize {
        pm_set_at(self.pm, self.ii, (t - self.rotation).rem_euclid(self.ii))
    }
    // TRLC-LINKS: REQ-TC-781, REQ-TC-783
    /// Whether a PM access at `t` keeps every conflict set within the cache's ways (so the
    /// steady loop never stalls on a fetch conflict).
    pub fn pm_ok(&self, t: i32) -> bool {
        self.sets[self.pm_set(t)] < self.pm.ways
    }
    // TRLC-LINKS: REQ-TC-781
    /// PM accesses placed so far.
    pub fn pm_count(&self) -> i32 {
        self.sets.iter().sum::<u32>() as i32
    }
    // TRLC-LINKS: REQ-TC-781
    /// Put part `p` on `bus` at `t`.
    pub fn put_bus(&mut self, t: i32, bus: Bus, p: usize) {
        if bus == Bus::Pm {
            let s = self.pm_set(t);
            self.sets[s] += 1;
        }
        let slot = self.at_mut(t);
        match bus {
            Bus::Dm => slot.dm = Some(p),
            Bus::Pm => slot.pm = Some(p),
        }
    }
    // TRLC-LINKS: REQ-TC-873
    /// Undo [`Mrt::put_bus`] of `bus` at `t`.
    pub fn drop_bus(&mut self, t: i32, bus: Bus) {
        if bus == Bus::Pm {
            let s = self.pm_set(t);
            self.sets[s] -= 1;
        }
        let slot = self.at_mut(t);
        match bus {
            Bus::Dm => slot.dm = None,
            Bus::Pm => slot.pm = None,
        }
    }
    // TRLC-LINKS: REQ-TC-781
    /// Whether `bus` is free at `t` for a memory access.
    pub fn bus_free(&self, t: i32, bus: Bus) -> bool {
        let s = self.at(t);
        let fetch_ok = bus == Bus::Dm || self.pm_ok(t);
        s.bus(bus).is_none() && s.takes_mem() && fetch_ok
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-783
/// The conflict set of the fetch for a PM access at body position `q` of a loop of `len`
/// instructions: the fetch `distance` instructions later, along the loop-back where the
/// machine follows it, else sequential; sets are address bits (the body's base address only
/// renames them).
pub fn pm_set_at(pm: PmConflict, len: i32, q: i32) -> usize {
    let f = q + pm.distance as i32;
    let f = if pm.follows_loop {
        f.rem_euclid(len)
    } else {
        f
    };
    f.rem_euclid(pm.sets as i32) as usize
}
