// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Validation of an emitted routine (docs/design/ksyn.md section 6): linked with its kernel,
//! each block's words, run on symbolic values (crate::rexec) from a state that holds the
//! allocation's invariant (each live variable in its register, each saved kernel register
//! in its slot), do what the block of the description says: the same branch condition and
//! targets, the same values in the registers of the variables the successors read, the same
//! memory writes, the kernel's registers kept or restored, the pins set again and SIMD mode
//! back at the return. Pointers are concrete, rings at several phases; division is a term.

use std::collections::{BTreeMap, BTreeSet};

use sharc_isa::Insn;

use crate::desc::RegionKind;
use crate::emit::Kernel;
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::remit::RoutineOut;
use crate::rexec::{Code, Ex, Out, St};
use crate::routine::{Exit, Place, RCond, RStmt, Routine, Test, Ty};
use crate::rsem::{op_name, Cc, Flag, Sem};
use crate::sym::V;
use crate::validate::{INST, INST_PM};

type R<T> = Result<T, String>;

/// Where stream pointers point in the check.
const STREAM_AT: u32 = 0x40_0040;
/// A circular stream's length (its count) in the check: longer than any offset from its
/// pointer (REQ-TC-887).
const CIRC_LEN: u32 = 40;
/// The kernel's frame pointer while its routine runs (REQ-TC-880).
const RFRAME: u32 = 0x7_0000;
/// The stack pointer at the routine's call (below the kernel's frame; REQ-TC-886).
const RSTACK: u32 = RFRAME - 0x100;

/// The routine linked with its kernel: its decoded words and the symbols.
pub struct LinkedRoutine {
    pub code: Vec<Insn>,
    pub syms: BTreeMap<String, u32>,
}

/// Its name only: the state is large and holds references to shared data.
impl std::fmt::Debug for LinkedRoutine {
    // TRLC-LINKS: REQ-TC-785
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LinkedRoutine").finish_non_exhaustive()
    }
}

// TRLC-LINKS: REQ-TC-785
/// Link routine `r` with kernel `k` and a stub for the run-time division.
pub fn link(cx: &Ctx, k: &Kernel, r: &RoutineOut) -> R<LinkedRoutine> {
    let sym = cx.d.routine.as_ref().map_or("", |r| r.sym.as_str());
    let stub = ".section .text;\n.global __sharc_fdiv;\n__sharc_fdiv: RTS;\n".to_string();
    let texts = [
        ("kernel.s", k.asm.clone()),
        ("routine.s", r.asm.clone()),
        ("rt.s", stub),
    ];
    let (code, syms) = crate::validate::link_texts(cx.m.cpu, &texts, sym)?;
    Ok(LinkedRoutine { code, syms })
}

// TRLC-LINKS: REQ-TC-785
/// Validate routine `out` of `cx`'s description, emitted for kernel `k`.
pub fn validate(cx: &Ctx, k: &Kernel, out: &RoutineOut) -> R<()> {
    let Some(rt) = cx.d.routine.as_ref() else {
        return Ok(());
    };
    let ln = link(cx, k, out)?;
    let sym = |s: &str| ln.syms.get(s).copied().ok_or(format!("no symbol {s}"));
    let base = sym(&rt.sym)?;
    let stops = out
        .facts
        .block_at
        .iter()
        .skip(1)
        .map(|&i| base + i as u32)
        .collect();
    let c = Check {
        cx,
        k,
        rt,
        out,
        ln: &ln,
        base,
        fdiv: sym("__sharc_fdiv")?,
        stops,
    };
    c.entry_only()?;
    for phase in c.phases() {
        let env = c.env(phase)?;
        for b in 0..rt.blocks.len() {
            c.block(&env, b)
                .map_err(|e| format!("block {} (ring phase {phase}): {e}", rt.blocks[b].name))?;
        }
    }
    Ok(())
}

/// The check's fixed parts.
struct Check<'a> {
    cx: &'a Ctx<'a>,
    k: &'a Kernel,
    rt: &'a Routine,
    out: &'a RoutineOut,
    ln: &'a LinkedRoutine,
    base: u32,
    fdiv: u32,
    stops: BTreeSet<u32>,
}

/// The pointers at the call: index register values, circular streams' buffers (B, L),
/// and each address's canonical copy.
struct Env {
    ireg: BTreeMap<u8, u32>,
    circ: BTreeMap<u8, (u32, u32)>,
    canon: BTreeMap<u32, u32>,
}

impl Check<'_> {
    // TRLC-LINKS: REQ-TC-785
    /// No branch goes to the entry block (its words start with the entry sequence).
    fn entry_only(&self) -> R<()> {
        let to_entry = (0..self.rt.blocks.len()).any(|b| self.rt.succs(b).contains(&0));
        if to_entry {
            return Err("a branch to the entry block".into());
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-887
    /// Phases checked: of every ring and circular stream, both ends, the middle and their
    /// neighbours (each at the phase modulo its length).
    fn phases(&self) -> Vec<u32> {
        let mut p: Vec<u32> = (self.circ_lens().into_iter())
            .flat_map(|len| {
                [
                    0,
                    1,
                    2,
                    len / 2,
                    len.saturating_sub(2),
                    len.saturating_sub(1),
                ]
                .into_iter()
                .filter(move |&x| x < len.max(1))
            })
            .collect();
        p.push(0);
        p.sort_unstable();
        p.dedup();
        p
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-887
    /// The lengths of the rings and circular streams the guard points into.
    fn circ_lens(&self) -> Vec<u32> {
        let d = self.cx.d;
        (self.k.pointers.iter())
            .filter_map(|p| match d.regions[p.region].kind {
                RegionKind::Ring { len, .. } => Some(len),
                RegionKind::Stream { circ: true, .. } => Some(CIRC_LEN),
                _ => None,
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-887
    /// Pointer values with every ring and circular stream at `phase` (a circular stream's
    /// pointer `phase` words into its buffer).
    fn env(&self, phase: u32) -> R<Env> {
        let d = self.cx.d;
        let mut ireg = BTreeMap::new();
        let mut circ = BTreeMap::new();
        for p in &self.k.pointers {
            let base = STREAM_AT + 0x1000 * p.region as u32;
            let at = match d.regions[p.region].kind {
                RegionKind::Ring { len, .. } => self.block_of(p.region)? + phase % len,
                RegionKind::Stream { circ: true, .. } => {
                    circ.insert(p.ireg, (base, CIRC_LEN));
                    base + phase % CIRC_LEN
                }
                _ => base,
            };
            ireg.insert(p.ireg, at);
        }
        Ok(Env {
            ireg,
            circ,
            canon: self.copies(),
        })
    }

    // TRLC-LINKS: REQ-TC-785
    /// The address of region `region`'s block.
    fn block_of(&self, region: usize) -> R<u32> {
        let b = self.k.layout.blocks.iter().position(|b| b.region == region);
        self.inst_addr(b.ok_or("a region without a block")?)
    }

    // TRLC-LINKS: REQ-TC-882
    /// The address of block `b` in the kernel's instance.
    fn inst_addr(&self, b: usize) -> R<u32> {
        let off = self.k.inst.blocks[b].ok_or("a frame block")?;
        Ok(match self.k.layout.blocks[b].bus {
            Bus::Pm => INST_PM + off,
            Bus::Dm => INST + off,
        })
    }

    // TRLC-LINKS: REQ-TC-882
    /// The instance words the call finds set; after the entry (block `b` not 0) the saved
    /// registers and the instance registers it set.
    fn inst_state(&self, sem: &mut Sem, env: &Env, (st, b): (&mut St, usize)) -> R<()> {
        for (a, v) in self.inst_words() {
            st.mem.insert(a, V::C(v));
        }
        if b != 0 {
            self.after_entry(sem, env, (st, b))?;
            for (i, v) in self.inst_regs() {
                st.i[i] = V::C(v);
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-882
    /// The instance registers and the part each holds after the entry.
    fn inst_regs(&self) -> Vec<(usize, u32)> {
        let parts = self.out.facts.inst_i.iter().zip([INST, INST_PM]);
        parts
            .filter_map(|(i, v)| Some((usize::from((*i)?), v)))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-882
    /// The entry leaves the instance registers holding their parts.
    fn inst_set(&self, st: &St) -> R<()> {
        match self
            .inst_regs()
            .into_iter()
            .find(|&(i, v)| st.i[i] != V::C(v))
        {
            Some((i, _)) => Err(format!("the entry leaves I{i} without the instance's part")),
            None => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-882
    /// The words the call finds set: the instance pointer in the kernel's frame, the PM
    /// part's address in the instance.
    fn inst_words(&self) -> [(u32, u32); 2] {
        [(RFRAME - 2 - self.k.inst_frame(), INST), (INST, INST_PM)]
    }

    // TRLC-LINKS: REQ-TC-785
    /// Second copies of objects placed on both buses: their address to the first's.
    fn copies(&self) -> BTreeMap<u32, u32> {
        let lanes = (0..self.cx.d.objs.len()).flat_map(|o| [(o, 0u8), (o, 1)]);
        let pairs = lanes.filter_map(|(o, l)| match self.addrs(o, l).as_deref() {
            Ok([a, b]) => Some((*b, *a)),
            _ => None,
        });
        pairs.collect()
    }

    // TRLC-LINKS: REQ-TC-785
    /// The addresses of every copy of a fixed object's lane.
    fn addrs(&self, obj: usize, lane: u8) -> R<Vec<u32>> {
        let l = &self.k.layout;
        let mut out = Vec::new();
        for bus in [Bus::Dm, Bus::Pm] {
            if let Some((blk, w)) = l.at(obj, bus) {
                out.push(self.inst_addr(blk)? + w + u32::from(lane));
            }
        }
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-785
    /// The addresses of `at` per the contract (stores write them all).
    fn place(&self, env: &Env, at: Place) -> R<Vec<u32>> {
        let d = self.cx.d;
        let (obj, lane, back) = match at {
            Place::Word(k) => return Ok(vec![INST + self.k.inst.dm + k as u32]),
            Place::Obj { obj, lane } => (obj, lane, None),
            Place::Ring { obj, lane, back } => (obj, lane, Some(back)),
        };
        let region = d.objs[obj].region;
        let off = i64::from(d.objs[obj].at.unwrap_or(0)) + i64::from(lane);
        let p = self.k.pointers.iter().find(|p| p.region == region);
        let ptr = || -> R<(i64, i64)> {
            let p = p.ok_or("no pointer into the region")?;
            Ok((i64::from(env.ireg[&p.ireg]), p.lead))
        };
        match (d.regions[region].kind, back) {
            (RegionKind::Stream { circ: true, .. }, None) => {
                let (i, lead) = ptr()?;
                let (b, l) = p.and_then(|p| env.circ.get(&p.ireg)).ok_or("no buffer")?;
                let now = (i - lead + off - i64::from(*b)).rem_euclid(i64::from(*l));
                Ok(vec![(i64::from(*b) + now) as u32])
            }
            (RegionKind::Stream { .. }, None) => {
                let (i, lead) = ptr()?;
                Ok(vec![(i - lead + off) as u32])
            }
            (RegionKind::Ring { len, step }, Some(back)) => {
                let (i, lead) = ptr()?;
                let start = i64::from(self.block_of(region)?);
                let now = i - lead + off - start - i64::from(back) * i64::from(step);
                Ok(vec![(start + now.rem_euclid(i64::from(len))) as u32])
            }
            (_, None) => self.addrs(obj, lane),
            _ => Err("a ring word of a region that is not a ring".into()),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// Check block `b` at pointers `env`.
    fn block(&self, env: &Env, b: usize) -> R<()> {
        let mut sem = Sem::default();
        let st0 = self.start(&mut sem, env, b)?;
        let mut d = Desc {
            c: self,
            env,
            vars: vec![None; self.out.facts.reg.len()],
            mem: BTreeMap::new(),
        };
        for &v in &self.out.facts.live_in[b] {
            d.vars[v] = Some(sem.t.leaf(format!("v{v}")));
        }
        for s in &self.rt.blocks[b].stmts {
            d.stmt(&mut sem, s)?;
        }
        let want = d.exit(&mut sem, self.rt.blocks[b].exit)?;
        let (got, st) = self.words(&mut sem, env, (st0, b))?;
        if want != got {
            return Err(format!("the exit is {got:?}, the description's {want:?}"));
        }
        self.same_values(&mut sem, (&d, &st), want)?;
        self.restored_kept(&mut sem, (env, &st))?;
        if b == 0 && want != Out::Return {
            self.inst_set(&st)?;
        }
        self.kernel_kept(&mut sem, (env, &st), want == Out::Return)
    }

    // TRLC-LINKS: REQ-TC-785
    /// The state at block `b`'s start: kernel registers as leaves, pointers concrete, live
    /// variables in their registers, saved registers in their slots.
    fn start(&self, sem: &mut Sem, env: &Env, b: usize) -> R<St> {
        let mut st = St {
            r: std::array::from_fn(|n| sem.t.leaf(format!("R{n}"))),
            s: std::array::from_fn(|n| sem.t.leaf(format!("S{n}"))),
            i: std::array::from_fn(|n| sem.t.leaf(format!("I{n}"))),
            alu: None,
            sz: None,
            mem: BTreeMap::new(),
            simd: b == 0 && self.cx.d.lanes == 2,
            circ: (env.circ.iter())
                .map(|(&i, &bl)| (usize::from(i), bl))
                .collect(),
            btf: [None; 2],
        };
        for (&i, &at) in &env.ireg {
            st.i[usize::from(i)] = V::C(at);
        }
        st.i[6] = V::C(RFRAME);
        st.i[7] = V::C(self.stack(b == 0));
        self.inst_state(sem, env, (&mut st, b))?;
        let mut taken = 0u16;
        for &v in &self.out.facts.live_in[b] {
            let r = self.out.facts.reg[v].ok_or("a live variable without a register")?;
            if taken >> r & 1 != 0 {
                return Err(format!("two live variables in R{r}"));
            }
            taken |= 1 << r;
            st.r[usize::from(r)] = sem.t.leaf(format!("v{v}"));
        }
        Ok(st)
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-885
    /// After the entry (block `b`): saved registers in their slots, the registers and the
    /// pins it writes anything, but a caller-saved index register the routine saves only for a run-time call holds
    /// its value at the call where no call can have run before `b`, and everywhere when it is a
    /// pointer the routine loads again after each call (checked at every exit,
    /// [`Check::restored_kept`]).
    fn after_entry(&self, sem: &mut Sem, env: &Env, (st, b): (&mut St, usize)) -> R<()> {
        let after_call = self.after_call()[b];
        for (k, name) in self.out.facts.slots.iter().enumerate() {
            st.mem.insert(self.slot(k), self.at_call(sem, env, name));
            if self.entry_dirties(name, after_call) {
                set_reg(st, name, sem.t.leaf(format!("dirty {name}")))?;
            }
        }
        // a pin the routine writes is set again only at the return
        for r in (0..16).filter(|r| self.out.facts.pins_set >> r & 1 != 0) {
            st.r[r] = sem.t.leaf(format!("dirty R{r}"));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-885
    /// Whether saved register `name` may hold anything after the entry: all but a
    /// caller-saved index register the routine saves only for a run-time call, which holds
    /// its value where no call can have run (`after_call` false) or when the routine loads
    /// it again after each call.
    fn entry_dirties(&self, name: &str, after_call: bool) -> bool {
        let f = &self.out.facts;
        let n = name[1..].parse::<u8>().unwrap_or(0);
        let by_call = name.starts_with('I') && f.call_saved >> n & 1 != 0;
        let restored = by_call && f.restored >> n & 1 != 0;
        (after_call && !restored) || !by_call
    }

    // TRLC-LINKS: REQ-TC-885
    /// Per block: a block with a run-time call (division) may have run before it.
    fn after_call(&self) -> Vec<bool> {
        let rt = self.rt;
        let mut out = vec![false; rt.blocks.len()];
        let mut todo: Vec<usize> = (0..rt.blocks.len()).filter(|&b| divides(rt, b)).collect();
        while let Some(b) = todo.pop() {
            let new: Vec<usize> = rt.succs(b).into_iter().filter(|&t| !out[t]).collect();
            new.iter().for_each(|&t| out[t] = true);
            todo.extend(new);
        }
        out
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-886
    /// The address of save slot `k`: `DM(1 + k, I7)` below the stack pointer at the call.
    fn slot(&self, k: usize) -> u32 {
        self.stack(false) + 1 + k as u32
    }

    // TRLC-LINKS: REQ-TC-886
    /// The stack pointer at the call (`at_call`), else after the entry's saves.
    fn stack(&self, at_call: bool) -> u32 {
        match at_call {
            true => RSTACK,
            false => RSTACK - self.out.facts.slots.len() as u32,
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// Run block `b`'s words.
    fn words(&self, sem: &mut Sem, env: &Env, (mut st, b): (St, usize)) -> R<(Out, St)> {
        let start = if b == 0 {
            0
        } else {
            self.out.facts.block_at[b]
        };
        let code = Code {
            insns: &self.ln.code,
            base: self.base,
            stops: &self.stops,
        };
        let mut ex = Ex::new(sem, code);
        ex.fdiv = self.fdiv;
        ex.canon = env.canon.clone();
        let out = ex.run(&mut st, start)?;
        Ok((out, st))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The successors' live variables and the memory written agree.
    fn same_values(&self, sem: &mut Sem, (d, st): (&Desc, &St), exit: Out) -> R<()> {
        let succ = match exit {
            Out::Return => Vec::new(),
            Out::Jump(t) => vec![t],
            Out::Br(_, t, f) => vec![t, f],
        };
        for a in succ {
            let s = self.block_at_addr(a)?;
            for &v in &self.out.facts.live_in[s] {
                self.same_var(sem, (d, st), v)?;
            }
        }
        let mut slots: BTreeSet<u32> = (0..self.out.facts.slots.len())
            .map(|k| self.slot(k))
            .collect();
        slots.extend(self.inst_words().map(|x| x.0));
        let addrs: BTreeSet<u32> = st.mem.keys().chain(d.mem.keys()).copied().collect();
        let differs = addrs
            .into_iter()
            .find(|a| !slots.contains(a) && st.mem.get(a) != d.mem.get(a));
        match differs {
            Some(a) => Err(format!("the word at {a:#x} differs")),
            None => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// Variable `v`'s register holds the description's value.
    fn same_var(&self, sem: &mut Sem, (d, st): (&Desc, &St), v: usize) -> R<()> {
        let r = self.out.facts.reg[v].ok_or("a live variable without a register")?;
        let want = d.vars[v].ok_or_else(|| format!("{} is not set", self.var_name(v)))?;
        let got = st.r[usize::from(r)];
        if want == got {
            return Ok(());
        }
        let (g, w) = (sem.t.show(got, 4), sem.t.show(want, 4));
        let at = sem.t.differing((got, want), 4);
        Err(format!(
            "{} is {g}, the description's {w}{at}",
            self.var_name(v)
        ))
    }

    // TRLC-LINKS: REQ-TC-785
    /// A variable's name (temporaries numbered).
    fn var_name(&self, v: usize) -> String {
        self.rt
            .vars
            .get(v)
            .cloned()
            .unwrap_or_else(|| format!("temporary {v}"))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The block whose first word is at `a`.
    fn block_at_addr(&self, a: u32) -> R<usize> {
        let at = |b: &usize| self.base + *b as u32 == a;
        let b = self.out.facts.block_at.iter().position(at);
        b.ok_or(format!("a jump to {a:#x}"))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The kernel's registers: saved ones in their slots, the others unchanged; at the
    /// return all of them back, the pins set, SIMD on.
    fn kernel_kept(&self, sem: &mut Sem, (env, st): (&Env, &St), ret: bool) -> R<()> {
        self.slots_kept(sem, (env, st))?;
        // saved registers and pins come back at the return
        let pin = |n: &String| self.cx.d.pins.iter().any(|p| format!("R{}", p.reg) == *n);
        let saved = |n: &String| self.out.facts.slots.contains(n) || pin(n);
        let regs = self.kernel_regs().into_iter().filter(|n| n != "I7");
        for name in regs.filter(|n| ret || !saved(n)) {
            self.kept(sem, (env, st), &name)?;
        }
        if st.i[7] != V::C(self.stack(ret)) {
            return Err("I7 is not kept".into());
        }
        if ret {
            self.return_modes(st)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-902
    /// At the return: SIMD as at the call, and with lane stores conditional on BTF, BTF set
    /// in PEx alone.
    fn return_modes(&self, st: &St) -> R<()> {
        if st.simd != (self.cx.d.lanes == 2) {
            return Err("the return leaves the SIMD mode changed".into());
        }
        if self.k.tf && st.btf != [Some(true), Some(false)] {
            return Err("the return does not set BTF in PEx alone".into());
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-885
    /// The pointers the routine loads again after its run-time calls hold their values at
    /// the call at every block's exit (what [`Check::after_entry`] assumes at the start).
    fn restored_kept(&self, sem: &mut Sem, (env, st): (&Env, &St)) -> R<()> {
        let restored = self.out.facts.restored;
        for i in (0..16u8).filter(|i| restored >> i & 1 != 0) {
            let name = format!("I{i}");
            if st.i[usize::from(i)] != self.at_call(sem, env, &name) {
                return Err(format!("{name}, loaded again after the calls, is not kept"));
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-886
    /// Every save slot holds its register's value at the call.
    fn slots_kept(&self, sem: &mut Sem, (env, st): (&Env, &St)) -> R<()> {
        let slots = self.out.facts.slots.iter().enumerate();
        match slots
            .into_iter()
            .find(|(k, name)| st.mem.get(&self.slot(*k)) != Some(&self.at_call(sem, env, name)))
        {
            Some((_, name)) => Err(format!("the slot of {name} lost it")),
            None => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// Kernel register `name` holds its value at the call (a pin: or the pin's value).
    fn kept(&self, sem: &mut Sem, (env, st): (&Env, &St), name: &str) -> R<()> {
        let got = reg_of(st, name)?;
        if got != self.at_call(sem, env, name) && !self.pin_set(name, got) {
            return Err(format!("{name} is not kept"));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-885
    /// Register `name`'s value at the call: a pointer's address, the kernel's frame
    /// pointer, else a leaf.
    fn at_call(&self, sem: &mut Sem, env: &Env, name: &str) -> V {
        let ptr = name.strip_prefix('I').and_then(|n| n.parse::<u8>().ok());
        match ptr.and_then(|n| env.ireg.get(&n)) {
            Some(&a) => V::C(a),
            None if name == "I6" => V::C(RFRAME),
            None if name == "I7" => V::C(RSTACK),
            None => sem.t.leaf(name.to_string()),
        }
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-885
    /// The registers the routine keeps (crate::remit::keeps): the kernel's live data
    /// registers and its chains, the frame and stack pointers, and the callee-saved
    /// registers the kernel's frame does not save; and the pins (or their values).
    fn kernel_regs(&self) -> Vec<String> {
        let [r, i] = crate::remit::keeps(self.k);
        let r = r | self.cx.pinned;
        let r = (0..16).filter(|n| r >> n & 1 != 0).map(|n| format!("R{n}"));
        let i = (0..16).filter(|n| i >> n & 1 != 0).map(|n| format!("I{n}"));
        r.chain(i).collect()
    }

    // TRLC-LINKS: REQ-TC-785
    /// Register `name` holds its pin's value.
    fn pin_set(&self, name: &str, got: V) -> bool {
        self.cx.d.pins.iter().any(|p| {
            let bits = p.init.parse::<f32>().map(f32::to_bits);
            format!("R{}", p.reg) == name && bits.is_ok_and(|b| got == V::C(b))
        })
    }
}

// TRLC-LINKS: REQ-TC-885
/// Whether block `b` of routine `rt` divides (calls the run-time division).
fn divides(rt: &Routine, b: usize) -> bool {
    let div = |s: &RStmt| {
        matches!(
            s,
            RStmt::Op {
                op: crate::routine::ROp::FDiv,
                ..
            }
        )
    };
    rt.blocks[b].stmts.iter().any(div)
}

// TRLC-LINKS: REQ-TC-785
/// The value of register `name` (`R3`, `I12`).
fn reg_of(st: &St, name: &str) -> R<V> {
    let n: usize = name[1..].parse().map_err(|_| format!("register {name}"))?;
    match name.as_bytes()[0] {
        b'R' => Ok(st.r[n]),
        b'I' => Ok(st.i[n]),
        _ => Err(format!("register {name}")),
    }
}

// TRLC-LINKS: REQ-TC-785
/// Set register `name` (`R3`, `I12`).
fn set_reg(st: &mut St, name: &str, v: V) -> R<()> {
    let n: usize = name[1..].parse().map_err(|_| format!("register {name}"))?;
    match name.as_bytes()[0] {
        b'R' => st.r[n] = v,
        b'I' => st.i[n] = v,
        _ => return Err(format!("register {name}")),
    }
    Ok(())
}

/// The description's run of one block.
struct Desc<'a> {
    c: &'a Check<'a>,
    env: &'a Env,
    vars: Vec<Option<V>>,
    mem: BTreeMap<u32, V>,
}

impl Desc<'_> {
    // TRLC-LINKS: REQ-TC-785
    fn var(&self, v: usize) -> R<V> {
        self.vars[v].ok_or_else(|| format!("{} is read before it is set", self.c.var_name(v)))
    }

    // TRLC-LINKS: REQ-TC-785
    /// Memory word `a`: written in the block, else its initial value.
    fn read(&self, sem: &mut Sem, a: u32) -> V {
        if let Some(v) = self.mem.get(&a) {
            return *v;
        }
        let a = self.env.canon.get(&a).copied().unwrap_or(a);
        sem.t.leaf(format!("m@{a:#x}"))
    }

    // TRLC-LINKS: REQ-TC-785
    fn stmt(&mut self, sem: &mut Sem, s: &RStmt) -> R<()> {
        if let RStmt::Store { at, src } = s {
            let v = self.var(*src)?;
            for a in self.c.place(self.env, *at)? {
                self.mem.insert(a, v);
            }
            return Ok(());
        }
        let v = self.value(sem, s)?;
        let dst = Routine::def(s).ok_or("a statement without a result")?;
        self.vars[dst] = Some(v);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// The value statement `s` defines.
    fn value(&self, sem: &mut Sem, s: &RStmt) -> R<V> {
        match s {
            RStmt::Const { bits, .. } => Ok(V::C(*bits)),
            RStmt::Keep { val, lane, .. } => self.keep(sem, *val, *lane),
            RStmt::Iter { .. } => self.iter(sem),
            RStmt::Load { at, .. } => {
                let a = self.c.place(self.env, *at)?[0];
                Ok(self.read(sem, a))
            }
            RStmt::Op { op, srcs, .. } => {
                let args = srcs.iter().map(|x| self.var(*x)).collect::<R<Vec<_>>>()?;
                Ok(sem.op(&op_name(*op), args))
            }
            RStmt::Sel { test, a, b, .. } => {
                let c = self.test(sem, test)?;
                Ok(sem.sel(c, self.var(*a)?, self.var(*b)?))
            }
            RStmt::Store { .. } => Err("a store has no value".into()),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// A kept value: the register the contract keeps it in.
    fn keep(&self, sem: &mut Sem, val: usize, lane: u8) -> R<V> {
        let k = self.c.k.keep.iter().find(|x| x.0 == val);
        let k = k.ok_or("a value the guard does not keep")?;
        let side = if lane == 0 { 'R' } else { 'S' };
        Ok(sem.t.leaf(format!("{side}{}", k.1)))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The iteration number: the stream pointer plus its bias word.
    fn iter(&self, sem: &mut Sem) -> R<V> {
        let k = self.c.k;
        let p = k
            .pointers
            .iter()
            .find(|p| p.bias.is_some())
            .ok_or("no bias word")?;
        let b = p.bias.unwrap_or(0);
        let at = match (k.ctx_frame(b), k.ctx_inst(b)) {
            (Some(j), _) => RFRAME - 2 - j,
            (None, w) => INST + w.unwrap_or(0),
        };
        let w = self.read(sem, at);
        Ok(sem.op("iadd", vec![V::C(self.env.ireg[&p.ireg]), w]))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The flags and condition of a test.
    fn test(&self, sem: &mut Sem, t: &Test) -> R<Cc> {
        let a = self.var(t.a)?;
        let float = self.c.rt.tys[t.a] == Ty::F;
        let f = match (t.cond, t.b) {
            (RCond::Set(k) | RCond::Clr(k), _) => Flag::Bit(a, k),
            (_, Some(b)) => Flag::Cmp(a, self.var(b)?, float),
            (_, None) => Flag::Val(a, float),
        };
        Ok(sem.cc(crate::rgen::cond_text(t.cond), f))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The block's exit, targets as the addresses of their first words.
    fn exit(&self, sem: &mut Sem, e: Exit) -> R<Out> {
        let at = |b: usize| self.c.base + self.c.out.facts.block_at[b] as u32;
        Ok(match e {
            Exit::Return => Out::Return,
            Exit::Jump(t) => Out::Jump(at(t)),
            Exit::Br { test, t, f } => match self.test(sem, &test)? {
                Cc::Known(true) => Out::Jump(at(t)),
                Cc::Known(false) => Out::Jump(at(f)),
                c => Out::Br(c, at(t), at(f)),
            },
        })
    }
}
