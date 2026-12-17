// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Validation of an emitted kernel (docs/design/ksyn.md section 6): the text assembles with
//! the toolchain assembler and its loop rules, links, and its words, run on symbolic values
//! ([`crate::symx`]), do what the description says ([`crate::symref`]) for several counts:
//! the same final memory word for word in both lanes, the guard's condition and kept values
//! in every iteration, the contract's pointers and biases at every call, the context block's
//! iteration base and ring phases, and the caller's registers (docs/abi.md) restored. An exit
//! guard's kernel also runs fire courses: at every call of its routine the memory is the
//! description's before the fired iteration, and the routine's writes are seen after it.

use std::collections::{BTreeMap, BTreeSet};

use sharc_isa::target::{Core, Cpu};
use sharc_isa::Insn;

use crate::desc::{RegionKind, Stmt, Track};
use crate::emit::Kernel;
use crate::ir::Kind;
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::sched::Schedule;
use crate::sym::V;
use crate::symref::{self, Places, Ref, Seen};
use crate::symx::{Mem, Mx, Obs, World};

type R<T> = Result<T, String>;

/// Memory maps the kernel is linked with for the check.
const MAP_2146X: &str = include_str!("../../sharc-ld/mem/adsp21469.mem");
const MAP_PLUS: &str = include_str!("../../sharc-ld/mem/adsp21569.mem");

/// Callee-saved data registers and DAG registers (docs/abi.md).
const SAVED_R: [usize; 10] = [3, 5, 6, 7, 9, 10, 11, 13, 14, 15];
const SAVED_I: [usize; 11] = [0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15];
const SAVED_M: [usize; 8] = [0, 1, 2, 3, 8, 9, 10, 11];
/// The ABI's constant modify registers.
const CONST_M: [(usize, u32); 6] = [
    (5, 0),
    (6, 1),
    (7, u32::MAX),
    (13, 0),
    (14, 1),
    (15, u32::MAX),
];
/// MODE1 at entry: CBUFEN, RND32 (docs/abi.md).
const MODE1: u32 = 0x101_0000;
/// The frame pointer at entry, and where streams start.
const FRAME: u32 = 0x7_0000;
/// The instance's DM and PM parts (REQ-TC-882).
pub(crate) const INST: u32 = 0x5_0000;
pub(crate) const INST_PM: u32 = 0x6_0000;
const STREAMS: u32 = 0x40_0000;
/// The iteration base in the context block at entry.
const BASE: u32 = 1000;

/// The linked kernel.
struct Linked {
    /// The function's instructions (its own only).
    code: Vec<Insn>,
    /// The function's address.
    base: u32,
}

/// The fire courses of an exit kernel (docs/design/ksyn.md 3.6): count, fired iterations.
/// They take every site (prologue, loop, epilogue, the one-iteration entry) and every
/// re-entry (none left, one, more).
const FIRE: [(u32, &[u32]); 8] = [
    (2, &[0]),
    (2, &[1]),
    (2, &[0, 1]),
    (3, &[1]),
    (4, &[0, 2]),
    (5, &[2, 3]),
    (5, &[4]),
    (6, &[0, 1, 2, 3, 4, 5]),
];

// TRLC-LINKS: REQ-TC-820, REQ-TC-841
/// The fire courses of an exit kernel with `d` prologue passes: [`FIRE`] for one, else
/// those with `d - 1` more iterations, every single fired iteration of a longer call (each
/// prologue, loop and epilogue site, each re-entry), and after each re-entry without the
/// loop every iteration of it fired too.
fn fire_courses(d: u32) -> Vec<(u32, Vec<u32>)> {
    let mut out: Vec<(u32, Vec<u32>)> = FIRE.iter().map(|(c, f)| (c + d - 1, f.to_vec())).collect();
    if d <= 1 {
        return out;
    }
    let c = 2 * d + 3;
    out.extend((0..c).map(|n| (c, vec![n])));
    for n in c - 1 - d..c - 1 {
        let m = c - 1 - n;
        out.extend((1..=m).map(|j| (c, vec![n, n + j])));
    }
    out.push((c, (0..c).collect()));
    out
}

/// One validation run: iteration count, fired iterations, optional initial budget and
/// per-fire refill budgets (REQ-TC-941).
#[derive(Clone)]
struct RunSpec {
    count: u32,
    fired: Vec<u32>,
    budget: Option<u32>,
    refill: Vec<u32>,
}

impl RunSpec {
    // TRLC-LINKS: REQ-TC-941
    /// Constructs a validation run with optional high initial/refill budget when `budgeted`.
    fn plain(count: u32, fired: Vec<u32>, budgeted: bool) -> Self {
        Self {
            count,
            fired,
            budget: budgeted.then_some(count + 2),
            refill: if budgeted {
                vec![count + 2]
            } else {
                Vec::new()
            },
        }
    }

    // TRLC-LINKS: REQ-TC-941
    /// Constructs a budgeted validation run with explicit `budget` and `refill` sequence.
    fn with_budget(count: u32, fired: &[u32], (budget, refill): (u32, &[u32])) -> Self {
        Self {
            count,
            fired: fired.to_vec(),
            budget: Some(budget),
            refill: refill.to_vec(),
        }
    }
}

// TRLC-LINKS: REQ-TC-941
/// Budgeted validation courses for a kernel with `d` prologue passes: exact fit (`budget ==
/// count`), last-iteration forced fire (`budget == count - 1`), immediate and consecutive
/// `budget == 0` forced fires, mid-call forced fires across `one`/`few`/`enter`, and a
/// guard fire before budget expiry refilling a tighter budget.
fn budget_courses(d: u32) -> Vec<RunSpec> {
    let b = RunSpec::with_budget;
    vec![
        b(d + 1, &[], (d + 1, &[d + 5])),
        b(2 * d + 3, &[], (2 * d + 3, &[2 * d + 5])),
        b(d + 1, &[], (d, &[d + 5])),
        b(2 * d + 2, &[], (2 * d + 1, &[2 * d + 5])),
        b(2 * d + 4, &[], (0, &[0, 1, d, d + 2])),
        b(2 * d + 5, &[], (2, &[1, d + 1, 0, 10])),
        b(2 * d + 5, &[1, 2 * d + 3], (2 * d + 10, &[2, 0, 10])),
        b(d + 2, &[], (1, &[1, 1, 10])),
        b(2 * d + 5, &[0], (d + 2, &[d + 10])),
        b(2 * d + 5, &[d], (d + 2, &[d + 10])),
        b(2 * d + 5, &[d + 1], (d + 2, &[d + 10])),
        b(2 * d + 5, &[0], (1, &[d + 10])),
        b(2 * d + 5, &[0, 1], (1, &[d + 10])),
        b(2 * d + 5, &[d, d + 1], (d + 2, &[d + 10])),
        b(2 * d + 5, &[0], (1, &[0, d + 10])),
    ]
}

// TRLC-LINKS: REQ-TC-784, REQ-TC-820, REQ-TC-941
/// Builds the validation run specifications for kernel `k` of `cx`.
fn validation_specs(cx: &Ctx, k: &Kernel) -> Vec<RunSpec> {
    let budgeted = cx.d.budget().is_some();
    let mut specs: Vec<RunSpec> = [0, 1, 3]
        .map(|extra| RunSpec::plain(k.min_count() + extra, Vec::new(), budgeted))
        .to_vec();
    if k.exits_on_fire() || cx.d.residual().is_some() {
        specs.extend(
            fire_courses(k.spread)
                .into_iter()
                .map(|(count, fired)| RunSpec::plain(count, fired, budgeted)),
        );
    }
    if budgeted {
        specs.extend(budget_courses(k.spread));
    }
    specs
}

// TRLC-LINKS: REQ-TC-784, REQ-TC-820, REQ-TC-941
/// Validate kernel `k` emitted from schedule `s` of `cx`: counts peel + 2, 3 and 5 with
/// the guard not firing, an exit or tracked guard's fire courses, and budgeted forced-fire
/// courses when `budget` is declared.
pub fn validate(cx: &Ctx, s: &Schedule, k: &Kernel) -> R<()> {
    let ln = link(cx, k)?;
    let mut c = Call {
        cx,
        k,
        s,
        ln: &ln,
        p: Places::default(),
    };
    for sp in validation_specs(cx, k) {
        c.run_spec(&sp, None)?;
        c.leave_runs(&sp)?;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-820, REQ-TC-941
/// The executed instructions of a call of kernel `k` of `count` iterations whose guard
/// fires in the iterations `fire` says (the evaluator's path with exits and re-entries).
pub fn path(
    cx: &Ctx,
    (s, k): (&Schedule, &Kernel),
    (count, fire): (u32, &[bool]),
) -> R<Vec<crate::timing::Step>> {
    let ln = link(cx, k)?;
    let mut c = Call {
        cx,
        k,
        s,
        ln: &ln,
        p: Places::default(),
    };
    c.p = c.places(count);
    c.p.fire = fire.to_vec();
    if cx.d.budget().is_some() {
        c.p.budget = Some(count + 1);
        c.p.refill = vec![count + 1];
    }
    let mut w = World::default();
    c.labels(&mut w);
    let r =
        cx.d.budget()
            .map(|_| symref::run(&mut w, (cx.orig, &k.layout), &c.p));
    let mut mx = c.entry(&mut w);
    mx.ctl.fire = r
        .as_ref()
        .map_or_else(|| fire.to_vec(), |x| x.guard_fire.clone());
    if let Some(r) = r {
        mx.ctl.effects = r.effects;
    }
    mx.run(&mut w, &ln.code)?;
    Ok(mx.ctl.trace)
}

// TRLC-LINKS: REQ-TC-784
/// Assemble (loop rules checked) and link the kernel with a stub for its guard routine.
fn link(cx: &Ctx, k: &Kernel) -> R<Linked> {
    let mut texts = vec![("kernel.s", k.asm.clone())];
    if let Some(g) = guard_sym(cx) {
        texts.push((
            "guard.s",
            format!(".section .text;\n.global {g};\n{g}: RTS;\n"),
        ));
    }
    let func = format!("_{}", cx.d.name);
    let (mut code, syms) = link_texts(cx.m.cpu, &texts, &func)?;
    let at = crate::timing::At {
        cpu: cx.m.cpu,
        base: 0,
    };
    code.truncate(crate::timing::code(&k.asm, &func, at)?.insns.len());
    let base = syms[&func];
    Ok(Linked { code, base })
}

// TRLC-LINKS: REQ-TC-784, REQ-TC-785
/// Assemble (loop rules checked) and link `texts`; the decoded words of function `entry`
/// and the symbols.
pub(crate) fn link_texts(
    cpu: Cpu,
    texts: &[(&str, String)],
    entry: &str,
) -> R<(Vec<Insn>, BTreeMap<String, u32>)> {
    let opts = sharc_as::Options {
        cpu,
        ..Default::default()
    };
    let mut inputs = Vec::new();
    for (name, text) in texts {
        let (obj, d) = sharc_as::assemble_str(name, text, &opts);
        let obj = obj.ok_or_else(|| format!("{name}: {}", d.errors.join("; ")))?;
        inputs.push(sharc_ld::Input {
            name: (*name).into(),
            obj,
        });
    }
    let map = if cpu.core() == Core::SharcPlus {
        MAP_PLUS
    } else {
        MAP_2146X
    };
    let mem = sharc_ld::memory::MemoryMap::parse(map).map_err(|e| format!("{e:?}"))?;
    let exe = sharc_ld::link(&inputs, &mem, &sharc_ld::Options::default())
        .map_err(|e| e.to_string())?
        .exe;
    let syms: BTreeMap<String, u32> = exe
        .symbols
        .iter()
        .map(|s| (s.name.clone(), s.value))
        .collect();
    let at = *syms
        .get(entry)
        .ok_or_else(|| format!("no symbol {entry}"))?;
    let code = function(&exe, at, cpu)?;
    Ok((code, syms))
}

// TRLC-LINKS: REQ-TC-784
/// The decoded words from `at` to the end of the code section holding it.
fn function(exe: &sharc_obj::Object, at: u32, cpu: Cpu) -> R<Vec<Insn>> {
    let sec = exe
        .sections
        .iter()
        .find(|s| {
            s.width == sharc_obj::Width::W48 && (s.addr..s.addr + s.data.len() as u32).contains(&at)
        })
        .ok_or("no code")?;
    let words = &sec.data[(at - sec.addr) as usize..];
    let code = crate::timing::decode(words, crate::timing::At { cpu, base: at })?;
    Ok(code.insns.into_iter().map(|t| t.insn).collect())
}

// TRLC-LINKS: REQ-TC-784
/// The guard's routine symbol.
fn guard_sym(cx: &Ctx) -> Option<String> {
    cx.d.stmts.iter().find_map(|s| match s {
        Stmt::Guard { sym, .. } => Some(sym.clone()),
        _ => None,
    })
}

/// One checked call: its places, world and both runs.
struct Call<'a> {
    cx: &'a Ctx<'a>,
    k: &'a Kernel,
    s: &'a Schedule,
    ln: &'a Linked,
    p: Places,
}

impl Call<'_> {
    // TRLC-LINKS: REQ-TC-784, REQ-TC-941, REQ-TC-1101
    /// Check run `sp`, the routine setting the `leave` word at fire `leave_at`.
    fn run_spec(&mut self, sp: &RunSpec, leave_at: Option<usize>) -> R<()> {
        self.p = self.places(sp.count);
        self.p.fire = (0..sp.count).map(|n| sp.fired.contains(&n)).collect();
        self.p.budget = sp.budget;
        self.p.refill = sp.refill.clone();
        self.p.leave_at = leave_at;
        self.check().map_err(|e| {
            format!(
                "count {} fired {:?} budget {:?} leave at fire {leave_at:?}: {e}",
                sp.count, sp.fired, sp.budget
            )
        })
    }

    // TRLC-LINKS: REQ-TC-1101
    /// With `leave`: run `sp` once more for each routine call, that call setting the word.
    fn leave_runs(&mut self, sp: &RunSpec) -> R<()> {
        if self.cx.d.leave().is_none() {
            return Ok(());
        }
        for at in 0..self.fires() {
            self.run_spec(sp, Some(at))?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-1101
    /// The routine calls of the description's run of the current places (forced fires
    /// included).
    fn fires(&self) -> usize {
        let mut w = World::default();
        self.labels(&mut w);
        symref::run(&mut w, (self.cx.orig, &self.k.layout), &self.p)
            .fired
            .len()
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-941
    /// Run both sides of one call and compare them.
    fn check(&self) -> R<()> {
        let mut w = World::default();
        self.labels(&mut w);
        let r = symref::run(&mut w, (self.cx.orig, &self.k.layout), &self.p);
        let mut mx = self.entry(&mut w);
        mx.ctl.fire = r.guard_fire.clone();
        mx.ctl.effects = r.effects.clone();
        let [kr, ki] = crate::remit::keeps(self.k);
        mx.ctl.keeps = Some([kr | self.cx.pinned, ki]);
        mx.ctl.call_tail = self.cx.m.call_tail() as usize;
        mx.run(&mut w, &self.ln.code)?;
        self.memory(&mut w, &mx.mem, &r.mem)?;
        self.guards(&mx, &r)?;
        self.routines(&mut w, &mx, &r)?;
        self.context(&mx.mem, r.left)?;
        if self.cx.d.track() != Track::None {
            let got = mx.r[0][0];
            let want = V::C(r.final_elapsed);
            if got != want {
                return Err(format!(
                    "return R0 (elapsed) is {got:?}, the description gives {want:?}"
                ));
            }
        }
        self.registers(&mut w, &mx)
    }

    // TRLC-LINKS: REQ-TC-784
    /// Block addresses from the link, streams after everything, rings at a non-zero phase.
    fn places(&self, count: u32) -> Places {
        let blocks = self
            .k
            .layout
            .blocks
            .iter()
            .enumerate()
            .map(|(j, b)| match (self.k.frame_block(j), b.bus) {
                (Some(lo), _) => FRAME - 2 - lo,
                (None, Bus::Pm) => INST_PM + self.k.inst.blocks[j].unwrap_or(0),
                (None, Bus::Dm) => INST + self.k.inst.blocks[j].unwrap_or(0),
            })
            .collect();
        let mut p = Places {
            blocks,
            count,
            ..Places::default()
        };
        for (r, reg) in self.cx.d.regions.iter().enumerate() {
            match reg.kind {
                RegionKind::Stream { .. } => {
                    p.streams
                        .insert(r, STREAMS + 0x1_0000 * p.streams.len() as u32);
                }
                RegionKind::Ring { len, step } => {
                    p.phases
                        .insert(r, i64::from(step).rem_euclid(i64::from(len)) as u32);
                }
                _ => {}
            }
        }
        p
    }

    // TRLC-LINKS: REQ-TC-784
    /// Table words start as their entry's lanes, `OBJ.x` and (two lanes: the next word)
    /// `OBJ.y`, in every copy; the spans gathers read. A one-lane table has one word per
    /// object, so the next word is the next object's.
    fn labels(&self, w: &mut World) {
        let d = self.cx.d;
        self.spans(w);
        let tables =
            (0..d.objs.len()).filter(|o| d.regions[d.objs[*o].region].kind == RegionKind::Table);
        let lanes = ["x", "y"].iter().take(usize::from(d.lanes.min(2)));
        for o in tables {
            let name = d.obj_name(o);
            let words = self.k.layout.place[o].iter().flatten();
            for (a, (k, lane)) in words.flat_map(|&(b, word)| {
                let a = self.p.blocks[b] + word;
                lanes.clone().enumerate().map(move |l| (a, l))
            }) {
                w.labels.insert(a + k as u32, format!("{name}.{lane}"));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-819, REQ-TC-850
    /// The span of each gather and scatter, by its base address (a still stream's word, or a
    /// ring's from its base).
    fn spans(&self, w: &mut World) {
        let d = self.cx.d;
        for s in &d.stmts {
            let (Stmt::Gather { obj, span, .. } | Stmt::Scatter { obj, span, .. }) = s else {
                continue;
            };
            let o = &d.objs[*obj];
            let start = match d.regions[o.region].kind {
                RegionKind::Ring { .. } => {
                    let blocks = &self.k.layout.blocks;
                    let b = blocks.iter().position(|b| b.region == o.region);
                    self.p.blocks[b.unwrap_or(0)]
                }
                _ => self.p.streams[&o.region],
            };
            w.spans.insert(start + o.at.unwrap_or(0), *span);
        }
    }

    // TRLC-LINKS: REQ-TC-784
    /// The machine at the call: arguments (registers, then the caller's stack words above
    /// the frame pointer), the ABI's constants, the context block.
    fn entry(&self, w: &mut World) -> Mx {
        let mut r = [0, 1].map(|lane| leaves(w, |n| format!("R{n}.{}", ["x", "y"][lane])));
        let mut mem = self.entry_mem();
        let streams = self.p.streams.values().copied();
        let args = [INST].into_iter().chain(streams).chain([self.p.count]);
        for (j, a) in args.enumerate() {
            match crate::emit::Arg::of(j) {
                crate::emit::Arg::Reg(reg) => r[0][reg as usize] = V::C(a),
                crate::emit::Arg::Stack(off) => {
                    mem.words.insert(FRAME.wrapping_add_signed(off), V::C(a));
                }
            }
        }
        Mx {
            r,
            dag: self.entry_dag(w),
            mode1: MODE1,
            lcntr: 0,
            flags: [None; 2],
            btf: [None; 2],
            mem,
            calls: Vec::new(),
            ctl: crate::symx::Ctl {
                base: self.ln.base,
                btf_back: self.cx.d.routine.is_some(),
                ..Default::default()
            },
        }
    }

    // TRLC-LINKS: REQ-TC-784
    /// DAG registers at the call: opaque I, M and B, zero L, the constant M registers, the
    /// frame and stack pointers.
    fn entry_dag(&self, w: &mut World) -> [[V; 16]; 4] {
        let mut dag = [
            leaves(w, |n| format!("I{n}")),
            leaves(w, |n| format!("M{n}")),
            [V::C(0); 16],
            leaves(w, |n| format!("B{n}")),
        ];
        for (m, v) in CONST_M {
            dag[1][m] = V::C(v);
        }
        dag[0][6] = V::C(FRAME);
        dag[0][7] = V::C(FRAME - 2);
        dag
    }

    // TRLC-LINKS: REQ-TC-941
    /// Seeds every placed copy of the budget table object in `mem` with the initial budget.
    fn seed_budget_mem(&self, mem: &mut Mem) {
        let (Some(obj), Some(b)) = (self.cx.d.budget(), self.p.budget) else {
            return;
        };
        let lanes = u32::from(self.cx.d.lanes.max(1));
        for &(blk, word) in self.k.layout.place[obj].iter().flatten() {
            for lane in 0..lanes {
                mem.words.insert(self.p.blocks[blk] + word + lane, V::C(b));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-941
    /// Memory at the call: the instance's iteration base, ring phases and PM part address.
    fn entry_mem(&self) -> Mem {
        let mut mem = Mem::default();
        mem.words
            .insert(self.ctx_addr(crate::emit::CTX_BASE), V::C(BASE));
        for (r, word) in &self.k.ctx.phase {
            mem.words
                .insert(self.ctx_addr(*word), V::C(self.p.phases[r]));
        }
        if self.k.inst.pm > 0 {
            mem.words.insert(INST, V::C(INST_PM));
        }
        self.seed_budget_mem(&mut mem);
        mem
    }

    // TRLC-LINKS: REQ-TC-880, REQ-TC-882
    /// The address of context word `w`: its instance word, or its frame word below the
    /// frame pointer.
    fn ctx_addr(&self, w: u32) -> u32 {
        match (self.k.ctx_frame(w), self.k.ctx_inst(w)) {
            (Some(j), _) => FRAME - 2 - j,
            (None, k) => INST + k.unwrap_or(0),
        }
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-880
    /// Words of the kernel's own scratch: the instance's PM part address and kept context
    /// words (checked apart), the call's frame (register saves, per-call context words, the
    /// blocks of scratch regions: spill slots) and the words around it.
    fn scratch(&self) -> Vec<(u32, u32)> {
        let below = (self.k.frame + 2).max(16);
        vec![
            (INST, self.k.inst.kept + self.k.ctx.kept_words()),
            (FRAME - below, below + 16),
        ]
    }

    // TRLC-LINKS: REQ-TC-941
    /// Checks that forced-fire kept registers in `obs` match `kept` across all lanes.
    fn check_forced_kept(&self, n: u32, (obs, regs): (&Obs, &[usize]), kept: &[[V; 2]]) -> R<()> {
        let ok = (0..usize::from(self.cx.d.lanes)).all(|lane| {
            regs.iter()
                .zip(kept)
                .all(|(r, v)| obs.r[lane][*r] == v[lane])
        });
        if !ok {
            return Err(format!(
                "at the forced routine of iteration {n}: kept values differ"
            ));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-941
    /// Checks tracked-guard routine invariants (pointers, `k[elapsed]`, and forced-fire kept
    /// registers) for fired call index `k` at iteration `n`.
    fn check_tracked_routine(
        &self,
        (k, n, regs): (usize, u32, &[usize]),
        (obs, mem): (&Obs, &Mem),
        want: &Ref,
    ) -> R<()> {
        self.pointers(obs, mem, n)?;
        let el_w = self
            .k
            .ctx
            .elapsed
            .ok_or("tracked kernel missing elapsed word")?;
        let got_e = mem.words.get(&self.ctx_addr(el_w)).copied();
        let want_e = Some(V::C(want.fire_elapsed[k]));
        if got_e != want_e {
            return Err(format!(
                "at the routine of iteration {n}: elapsed is {got_e:?}, the description gives {want_e:?}"
            ));
        }
        if let Some(kept) = &want.fire_kept[k] {
            self.check_forced_kept(n, (obs, regs), kept)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-941
    /// At each call of the routine: the memory of the description before the fired
    /// iteration's stores (an exit guard), or the words a residual call's routine may read;
    /// for tracked guards also the pointers, the elapsed count in `CTX_ELAPSED`, and (on a
    /// forced fire of `guard call`) the kept registers.
    fn routines(&self, w: &mut World, mx: &Mx, want: &Ref) -> R<()> {
        let got = &mx.ctl.entered;
        if got.len() != want.fired.len() {
            return Err(format!(
                "{} routine calls for {} fired iterations",
                got.len(),
                want.fired.len()
            ));
        }
        let regs = self.guard_regs();
        for (k, (((obs, mem), (n, ref_mem)), reads)) in
            got.iter().zip(&want.fired).zip(&want.reads).enumerate()
        {
            let r = match reads {
                Some(words) => same_words(w, (mem, ref_mem), words),
                None => self.memory(w, mem, ref_mem),
            };
            r.map_err(|e| format!("at the routine of iteration {n}: {e}"))?;
            if self.cx.d.track() != Track::None {
                self.check_tracked_routine((k, *n, &regs), (obs, mem), want)?;
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784
    /// Every word either run wrote holds the same value in both (scratch aside).
    fn memory(&self, w: &mut World, got: &Mem, want: &Mem) -> R<()> {
        let skip = self.scratch();
        let words: BTreeSet<u32> = got.words.keys().chain(want.words.keys()).copied().collect();
        let checked = words
            .into_iter()
            .filter(|a| !skip.iter().any(|&(b, n)| (b..b + n).contains(a)));
        for a in checked {
            let (g, r) = (got.read(w, a), want.read(w, a));
            if g != r {
                return Err(format!(
                    "word {a:#x} holds {}, the description gives {}{}",
                    w.terms.show(g, 3),
                    w.terms.show(r, 3),
                    w.terms.differing((g, r), 3)
                ));
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-785, REQ-TC-941
    /// At every guard call: the condition and kept values of its iteration, and the
    /// contract's pointers.
    fn guards(&self, mx: &Mx, want: &Ref) -> R<()> {
        if mx.calls.len() != want.guards.len() {
            return Err(format!(
                "{} guard calls for {} iterations",
                mx.calls.len(),
                want.guards.len()
            ));
        }
        let regs = self.guard_regs();
        for (o, (n, seen)) in mx.calls.iter().zip(&want.guards) {
            if !self.sees(o, seen, &regs) {
                return Err(format!("iteration {n}: the guard sees other values"));
            }
            self.pointers(o, &mx.mem, *n)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784
    /// The guard call `o` sees in every lane the condition and the kept values (in
    /// registers `regs`) of `seen`.
    fn sees(&self, o: &Obs, seen: &Seen, regs: &[usize]) -> bool {
        (0..usize::from(self.cx.d.lanes)).all(|lane| {
            let kept = regs
                .iter()
                .zip(&seen[1..])
                .all(|(r, v)| o.r[lane][*r] == v[lane]);
            kept && o.flags[lane] == Some(seen[0][lane])
        })
    }

    // TRLC-LINKS: REQ-TC-784
    /// Registers of the guard's kept values.
    fn guard_regs(&self) -> Vec<usize> {
        self.s
            .parts
            .iter()
            .find(|p| self.cx.g.ops[p.op].kind == Kind::Guard)
            .map(|p| p.srcs.iter().skip(1).map(|r| *r as usize).collect())
            .unwrap_or_default()
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-785
    /// The contract's pointers at the call of iteration `n`: index register = place start
    /// of iteration n + lead; register + bias word = the global iteration number.
    fn pointers(&self, o: &Obs, mem: &Mem, n: u32) -> R<()> {
        for ptr in &self.k.pointers {
            let i = crate::symx::word(o.dag[0][ptr.ireg as usize])?;
            let want = self.place_word(ptr.region, n, ptr.lead);
            if i != want {
                return Err(format!(
                    "iteration {n}: I{} is {i:#x}, the contract says {want:#x}",
                    ptr.ireg
                ));
            }
            if !self.bias_ok(ptr, mem, (i, n))? {
                return Err(format!("iteration {n}: the bias of I{} is wrong", ptr.ireg));
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-785
    /// Pointer `ptr` at `i` in iteration `n` plus its bias word gives the iteration number.
    fn bias_ok(&self, ptr: &crate::emit::Pointer, mem: &Mem, (i, n): (u32, u32)) -> R<bool> {
        let Some(b) = ptr.bias else {
            return Ok(true);
        };
        let at = self.ctx_addr(b);
        let bias = mem
            .words
            .get(&at)
            .copied()
            .map_or(Ok(0), crate::symx::word)?;
        Ok(i.wrapping_add(bias) == BASE + n)
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-785
    /// The address `lead` words from the start of region `r`'s place in iteration `n`.
    fn place_word(&self, r: usize, n: u32, lead: i64) -> u32 {
        let n = i64::from(n);
        match self.cx.d.regions[r].kind {
            RegionKind::Stream { step, circ } => {
                let k = n * i64::from(step) + lead;
                let k = if circ {
                    k.rem_euclid(i64::from(self.p.count))
                } else {
                    k
                };
                self.p.streams[&r].wrapping_add(k as u32)
            }
            RegionKind::Ring { len, step } => {
                let b = self
                    .k
                    .layout
                    .blocks
                    .iter()
                    .position(|b| b.region == r)
                    .unwrap_or(0);
                let k = i64::from(self.p.phases[&r]) + n * i64::from(step) + lead;
                self.p.blocks[b] + k.rem_euclid(i64::from(len)) as u32
            }
            _ => 0,
        }
    }

    // TRLC-LINKS: REQ-TC-784
    /// Checks that every ring phase context word in `mem` advanced by the call's count.
    fn check_ring_phases(&self, mem: &Mem, run: u32) -> R<()> {
        for (r, w) in &self.k.ctx.phase {
            let RegionKind::Ring { len, step } = self.cx.d.regions[*r].kind else {
                continue;
            };
            let ph = i64::from(self.p.phases[r]) + i64::from(run) * i64::from(step);
            if mem.words.get(&self.ctx_addr(*w)).copied()
                != Some(V::C(ph.rem_euclid(i64::from(len)) as u32))
            {
                return Err("a ring phase is not advanced by the count".into());
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-941, REQ-TC-1101
    /// The context block after the call: the iteration base advanced by the samples run
    /// (the count less `left`), the ring phases by their steps, `k[elapsed]` zero on tracked
    /// kernels, and the `left` word.
    fn context(&self, mem: &Mem, left: u32) -> R<()> {
        let word = |w: u32| mem.words.get(&self.ctx_addr(w)).copied();
        if word(crate::emit::CTX_BASE) != Some(V::C(BASE + self.p.count - left)) {
            return Err("the iteration base is not advanced by the samples run".into());
        }
        if (self.k.ctx.left).is_some_and(|w| word(w) != Some(V::C(left))) {
            return Err(format!("the left word is not {left}"));
        }
        self.check_ring_phases(mem, self.p.count - left)?;
        if self.k.ctx.elapsed.is_some_and(|w| word(w) != Some(V::C(0))) {
            return Err("k[elapsed] is not zero at return".into());
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784
    /// The caller's registers after the return (docs/abi.md): callee-saved registers as at
    /// the call, the constant M registers, zero L registers, MODE1.
    fn registers(&self, w: &mut World, mx: &Mx) -> R<()> {
        let mut leaf = |s: String| w.terms.leaf(s);
        let mut regs: Vec<(String, V, V)> = Vec::new();
        for &r in &SAVED_R {
            regs.push((format!("R{r}"), mx.r[0][r], leaf(format!("R{r}.x"))));
        }
        for (c, list) in [(0, &SAVED_I[..]), (1, &SAVED_M[..])] {
            let names = list.iter().map(|&n| format!("{}{n}", ["I", "M"][c]));
            regs.extend(
                names
                    .zip(list)
                    .map(|(x, &n)| (x.clone(), mx.dag[c][n], leaf(x))),
            );
        }
        regs.extend(
            CONST_M
                .iter()
                .map(|&(m, v)| (format!("M{m}"), mx.dag[1][m], V::C(v))),
        );
        regs.extend((0..16).map(|n| (format!("L{n}"), mx.dag[2][n], V::C(0))));
        regs.push(("MODE1".into(), V::C(mx.mode1), V::C(MODE1)));
        let saved = regs.into_iter();
        let changed: Vec<String> = saved.filter(|x| x.1 != x.2).map(|x| x.0).collect();
        if changed.is_empty() {
            Ok(())
        } else {
            Err(format!("{} changed", changed.join(", ")))
        }
    }
}

// TRLC-LINKS: REQ-TC-784
/// Sixteen opaque register values named by `name`.
fn leaves(w: &mut World, name: impl Fn(usize) -> String) -> [V; 16] {
    std::array::from_fn(|n| w.terms.leaf(name(n)))
}

// TRLC-LINKS: REQ-TC-870
/// Words `words` hold the same value in `got` and `want`.
fn same_words(w: &mut World, (got, want): (&Mem, &Mem), words: &[u32]) -> R<()> {
    for &a in words {
        let (g, r) = (got.read(w, a), want.read(w, a));
        if g != r {
            return Err(format!(
                "word {a:#x} holds {}, the description gives {}{}",
                w.terms.show(g, 3),
                w.terms.show(r, 3),
                w.terms.differing((g, r), 3)
            ));
        }
    }
    Ok(())
}
