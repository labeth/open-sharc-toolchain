// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Emission of a kernel's guard routine (docs/design/ksyn.md section 3.4): lowering
//! (crate::rgen), register allocation (crate::ralloc), then the text: SISD from entry to
//! return, the registers it keeps ([`keeps`]) that it writes saved and restored, pins it
//! writes set again (slots per call below the stack pointer), its words in the kernel
//! instance's DM part after the kernel's, with setup and clear functions in C.

use crate::emit::Kernel;
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::ralloc::{allocate, Alloc};
use crate::rgen::{cond_text, Gen, LFlow, LI};
use crate::routine::{Place, RStmt, Routine};

/// An emitted routine.
#[derive(Clone, Debug)]
pub struct RoutineOut {
    /// The function (no data: REQ-TC-886).
    pub asm: String,
    /// `NAME_INST_DM`, `NAME_setup(inst, PARAM)` fills its table words, `NAME_clear(inst)`
    /// sets its state words (REQ-TC-886).
    pub setup_c: String,
    /// Instructions of the function.
    pub lines: Vec<String>,
    /// The kernel instance's DM part with the routine's words (`NAME_INST_DM`).
    pub inst_dm: u32,
    /// The facts its validation needs (crate::rvalidate).
    pub facts: Facts,
}

/// What the validation of a routine checks its words against.
#[derive(Clone, Debug, Default)]
pub struct Facts {
    /// The register of each variable.
    pub reg: Vec<Option<u8>>,
    /// Variables live at each block's start.
    pub live_in: Vec<Vec<usize>>,
    /// Each block's first instruction (from the function's start).
    pub block_at: Vec<usize>,
    /// Save slots, slot `k` at `DM(1 + k, I7)` after the entry's `MODIFY(I7, -n)`
    /// (REQ-TC-886): the registers saved, `R3`, `I12`.
    pub slots: Vec<String>,
    /// The index register of ring words.
    pub ring_i: u8,
    /// The index registers of the kernel instance's DM and PM part (set at the entry).
    pub inst_i: [Option<u8>; 2],
    /// Index registers saved only because a run-time call may write them (the routine's
    /// own words do not).
    pub call_saved: u16,
    /// Of those, the kernel's pointers the routine reads: loaded again from their slots
    /// after each run-time call, so they hold their values at the call in every block.
    pub restored: u16,
    /// Pins the routine writes (set again at the return).
    pub pins_set: u16,
}

const PEYEN: u32 = 0x20_0000;

// TRLC-LINKS: REQ-TC-785
/// The routine of `cx`'s description bound to kernel `k` (`None`: the description has none).
pub fn compile(cx: &Ctx, k: &Kernel) -> Result<Option<RoutineOut>, String> {
    let Some(r) = cx.d.routine.as_ref() else {
        return Ok(None);
    };
    let calls = r.blocks.iter().flat_map(|b| &b.stmts).any(|s| {
        matches!(
            s,
            RStmt::Op {
                op: crate::routine::ROp::FDiv,
                ..
            }
        )
    });
    let ring_bus = ring_bus(cx, k, r);
    let ring_i =
        pick_ireg(ring_bus, k, (0, calls)).ok_or("no free index register for ring words")?;
    let mut g = Gen::new(cx, k, (r, ring_i));
    g.inst_i = inst_iregs(cx, k, (r, ring_i, calls));
    g.lower()?;
    let cost = reg_costs(cx, k);
    let a = allocate(&g.out, (r.blocks.len(), g.tys.len()), cost)?;
    let live_in = crate::ralloc::live_in_blocks(&g.out, r.blocks.len(), g.tys.len());
    let e = Text::new(&g, &a);
    let mut out = e.finish();
    out.facts.reg = a.reg;
    out.facts.live_in = live_in;
    out.facts.ring_i = ring_i;
    out.facts.inst_i = g.inst_i;
    Ok(Some(out))
}

// TRLC-LINKS: REQ-TC-785, REQ-TC-885, REQ-TC-940
/// The index registers the kernel's chains use, the pointers it gives the routine, and the
/// live instance pointer of a tracked kernel.
pub(crate) fn kernel_iregs(k: &Kernel) -> u16 {
    let chains = k.addressing.chains.iter().map(|c| c.ireg);
    chains
        .chain(k.pointers.iter().map(|p| p.ireg))
        .chain(k.track_i)
        .fold(0, |m, i| m | 1 << i)
}

/// Callee-saved data registers (docs/abi.md).
const ABI_R: u16 = 1 << 3 | 0b111 << 5 | 0b111 << 9 | 0b111 << 13;
/// Callee-saved index registers (docs/abi.md).
const ABI_I: u16 = 0b1111 | 1 << 5 | 0b1111 << 8 | 0b11 << 14;
/// Caller-saved index registers (docs/abi.md): a call to the run-time library may write them.
pub const CALLER_I: u16 = 1 << 4 | 1 << 12 | 1 << 13;

// TRLC-LINKS: REQ-TC-885
/// The registers the guard routine of kernel `k` keeps (docs/design/ksyn.md 3.4): `[data,
/// index]`, one bit per number. Data registers: those the kernel holds across the call
/// (`Kernel::live`) and the callee-saved ones the kernel's frame does not save. Index
/// registers: the kernel's chains and the routine's pointers, the frame and stack pointers,
/// and the callee-saved ones the frame does not save. The routine is the kernel's callee: it may write any other
/// register without saving it (a pin it writes it sets again), and it cannot write M, L or
/// B registers (the validation refuses them), so the kernel's and the caller's stay.
pub fn keeps(k: &Kernel) -> [u16; 2] {
    [
        k.live | ABI_R & !k.saves[0],
        kernel_iregs(k) | 1 << 6 | 1 << 7 | ABI_I & !k.saves[1],
    ]
}

// TRLC-LINKS: REQ-TC-785
/// The bus of the ring words the routine reads (PM when it reads none).
fn ring_bus(cx: &Ctx, k: &Kernel, r: &Routine) -> Bus {
    let ring_obj = r
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .find_map(|s| match s {
            RStmt::Load {
                at: Place::Ring { obj, .. },
                ..
            }
            | RStmt::Store {
                at: Place::Ring { obj, .. },
                ..
            } => Some(*obj),
            _ => None,
        });
    let region = ring_obj.map(|o| cx.d.objs[o].region);
    region
        .and_then(|reg| k.layout.blocks.iter().find(|b| b.region == reg))
        .map_or(Bus::Pm, |b| b.bus)
}

// TRLC-LINKS: REQ-TC-882, REQ-TC-885
/// The index registers for the kernel instance's DM and PM part, for the parts the routine
/// reads or writes (an object's every copy, a ring's block): registers the routine may
/// write ([`keeps`]) of either DAG (the part's words are reached on the register's bus),
/// else ones it keeps (it saves them, [`Text::new`]), not a pointer it reads. With a
/// run-time call (`calls`) no caller-saved register, which the call may write.
fn inst_iregs(cx: &Ctx, k: &Kernel, (r, ring_i, calls): (&Routine, u8, bool)) -> [Option<u8>; 2] {
    let need = inst_parts(cx, k, r);
    let mut taken = 1u16 << ring_i;
    let mut out = [None, None];
    // the pointers the routine reads, and with a run-time call the registers it may write
    let reads = k.pointers.iter().fold(0u16, |m, p| m | 1 << p.ireg);
    let lost = reads | if calls { CALLER_I } else { 0 };
    for (part, bus) in [(0, Bus::Dm), (1, Bus::Pm)] {
        if !need[part] {
            continue;
        }
        let other = if bus == Bus::Dm { Bus::Pm } else { Bus::Dm };
        let mut any = [13u8, 4, 5, 3, 2, 1, 0, 15, 14, 11, 10, 9, 8].into_iter();
        let i = pick_ireg(bus, k, (taken, calls))
            .or_else(|| pick_ireg(other, k, (taken, calls)))
            .or_else(|| any.find(|i| (taken | lost) >> i & 1 == 0));
        taken |= i.map_or(0, |i| 1 << i);
        out[part] = i;
    }
    out
}

// TRLC-LINKS: REQ-TC-882
/// Whether routine `r` reads or writes the kernel instance's DM and PM part (its own
/// words: the DM part).
fn inst_parts(cx: &Ctx, k: &Kernel, r: &Routine) -> [bool; 2] {
    let l = &k.layout;
    let blocks = |at: &Place| -> Vec<usize> {
        match *at {
            Place::Obj { obj, .. } => [Bus::Dm, Bus::Pm]
                .into_iter()
                .filter_map(|bus| Some(l.at(obj, bus)?.0))
                .collect(),
            Place::Ring { obj, .. } => {
                let reg = cx.d.objs[obj].region;
                l.blocks
                    .iter()
                    .position(|b| b.region == reg)
                    .into_iter()
                    .collect()
            }
            Place::Word(_) => Vec::new(),
        }
    };
    let mut need = [false; 2];
    // the routine's words are in the DM part (REQ-TC-886)
    let word = |s: &RStmt| {
        matches!(
            s,
            RStmt::Load {
                at: Place::Word(_),
                ..
            } | RStmt::Store {
                at: Place::Word(_),
                ..
            }
        )
    };
    need[0] = r.blocks.iter().flat_map(|b| &b.stmts).any(word);
    let ats = r
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter_map(|s| match s {
            RStmt::Load { at, .. } | RStmt::Store { at, .. } => Some(at),
            _ => None,
        });
    for blk in ats.flat_map(blocks) {
        need[usize::from(l.blocks[blk].bus == Bus::Pm)] = true;
    }
    need
}

// TRLC-LINKS: REQ-TC-785, REQ-TC-885
/// An index register of `bus`'s DAG for the routine, not the kernel's and not in `taken`:
/// one it may write without saving ([`keeps`]) first, else a callee-saved one (saved). With
/// a run-time call (`calls`) no caller-saved register, which the call may write.
fn pick_ireg(bus: Bus, k: &Kernel, (taken, calls): (u16, bool)) -> Option<u8> {
    let pool: &[u8] = match bus {
        Bus::Pm => &[12, 13, 15, 14, 11, 10, 9, 8],
        Bus::Dm => &[4, 5, 3, 2, 1, 0],
    };
    let keep = keeps(k)[1];
    let busy = kernel_iregs(k) | taken | if calls { CALLER_I } else { 0 };
    let ok = |i: &u8| busy >> i & 1 == 0;
    let free = pool.iter().copied().filter(ok).find(|i| keep >> i & 1 == 0);
    free.or_else(|| pool.iter().copied().find(ok))
}

// TRLC-LINKS: REQ-TC-785, REQ-TC-885
/// Register costs: 0 free, 1 a pin (set again at the return), 2 kept ([`keeps`]: saved).
fn reg_costs(cx: &Ctx, k: &Kernel) -> [u8; 16] {
    let mut c = [0u8; 16];
    for p in &cx.d.pins {
        c[p.reg as usize] = 1;
    }
    let keep = keeps(k)[0];
    for (r, x) in c.iter_mut().enumerate() {
        if keep >> r & 1 != 0 {
            *x = 2;
        }
    }
    c
}

/// The text builder.
struct Text<'a> {
    cx: &'a Ctx<'a>,
    k: &'a Kernel,
    r: &'a Routine,
    code: &'a [LI],
    a: &'a Alloc,
    /// Registers it keeps ([`keeps`]) and writes: data registers, then index registers
    /// (`I` numbers; with a run-time call the caller-saved ones too).
    saved: Vec<u8>,
    saved_i: Vec<u8>,
    /// Saved index registers only a run-time call writes.
    call_saved: u16,
    /// Of those, the pointers the routine reads ([`Facts::restored`]).
    restored: u16,
    /// The DAG2 register DAG1 registers are saved through (a register is not stored
    /// through its own DAG; I7 is DAG1).
    ptr: Option<u8>,
    /// Data registers the routine writes.
    written: u16,
    lines: Vec<String>,
    block_at: Vec<usize>,
}

impl<'a> Text<'a> {
    // TRLC-LINKS: REQ-TC-785
    fn new(g: &'a Gen<'a>, a: &'a Alloc) -> Text<'a> {
        let (cx, k, r) = (g.cx, g.k, g.r);
        let written = g.out.iter().fold(0u16, |m, l| {
            let defs = l
                .defs
                .iter()
                .filter_map(|d| a.reg[*d])
                .fold(0, |m, r| m | 1 << r);
            m | defs | l.clobber
        });
        let [keep_r, keep_i] = keeps(k);
        let saved = (0..16u8)
            .filter(|r| written >> r & 1 != 0 && keep_r >> r & 1 != 0)
            .collect();
        // index registers it writes, and those a run-time call may write
        let calls = g.out.iter().any(|l| l.text.contains("__sharc_fdiv"));
        let own_i = g
            .out
            .iter()
            .flat_map(|l| l.text.lines())
            .fold(0u16, |m, t| {
                let lhs = t.split_once(" = ").map_or("", |x| x.0);
                let n = lhs.strip_prefix('I').and_then(|n| n.parse::<u8>().ok());
                n.map_or(m, |n| m | 1 << n)
            });
        // the call sequence's I6 comes back with its return
        let own_i = own_i & !(1 << 6 | 1 << 7);
        let by_call = if calls { CALLER_I & !own_i } else { 0 };
        let written_i = own_i | by_call;
        let mut saved_i: Vec<u8> = (0..16u8)
            .filter(|i| written_i >> i & 1 != 0 && keep_i >> i & 1 != 0)
            .collect();
        let ptr = save_ptr(k, &mut saved_i);
        let pointers = k.pointers.iter().fold(0u16, |m, p| m | 1 << p.ireg);
        // the save pointer is the routine's own from the entry on (saved, restored)
        let by_call = by_call & !ptr.map_or(0, |p| 1u16 << p);
        Text {
            cx,
            k,
            r,
            code: &g.out,
            a,
            saved,
            saved_i,
            call_saved: by_call & keep_i,
            restored: by_call & keep_i & pointers,
            ptr,
            written,
            lines: Vec::new(),
            block_at: vec![0; r.blocks.len()],
        }
    }

    // TRLC-LINKS: REQ-TC-785
    fn label(&self, b: usize) -> String {
        format!(".L{}_{}", self.r.sym, self.r.blocks[b].name)
    }

    // TRLC-LINKS: REQ-TC-785
    fn simd(&self) -> bool {
        self.cx.d.lanes == 2
    }

    // TRLC-LINKS: REQ-TC-785
    fn finish(mut self) -> RoutineOut {
        self.lines.push(format!(".global {}", self.r.sym));
        self.lines.push(format!("{}:", self.r.sym));
        if self.simd() {
            self.lines.push(format!("    BIT CLR MODE1 0x{PEYEN:X};"));
            self.lines.push("    NOP;".into());
        }
        let save = self.save_code(true);
        self.lines.extend(save);
        for i in 0..self.code.len() {
            self.insn(i);
        }
        let asm = format!(".section .text\n{}\n", self.lines.join("\n"));
        let facts = Facts {
            block_at: self.block_at.clone(),
            slots: self.save_slots(),
            call_saved: self.call_saved,
            restored: self.restored,
            pins_set: self.cx.pinned & self.written,
            ..Facts::default()
        };
        RoutineOut {
            asm,
            setup_c: self.setup_c(),
            inst_dm: self.k.inst.dm + self.r.words.len() as u32,
            lines: self.lines,
            facts,
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// The registers saved at the entry and restored at the return, in slot order.
    fn save_slots(&self) -> Vec<String> {
        let r = self.saved.iter().map(|r| format!("R{r}"));
        r.chain(self.saved_i.iter().map(|i| format!("I{i}")))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-785
    fn insn(&mut self, i: usize) {
        let l = &self.code[i];
        match l.flow {
            LFlow::Label(b) => {
                self.block_at[b] = self.lines.iter().filter(|x| x.starts_with("    ")).count();
                self.lines.push(format!("{}:", self.label(b)));
            }
            LFlow::CondJump(b) => {
                self.lines
                    .push(format!("    IF {} JUMP {};", l.text, self.label(b)))
            }
            LFlow::Jump(b) => self.lines.push(format!("    JUMP {};", self.label(b))),
            LFlow::Return => self.ret(),
            LFlow::Next => {
                let t = self.fill(l);
                if !self_move(&t) {
                    self.lines
                        .extend(t.split('\n').map(|x| format!("    {x};")));
                }
                if t.contains("__sharc_fdiv") {
                    let back = self.restore_pointers();
                    self.lines.extend(back);
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// Instruction `l` with its registers.
    fn fill(&self, l: &LI) -> String {
        let reg = |v: usize| self.a.reg[v].map_or("?".to_string(), |r| r.to_string());
        let mut t = l.text.clone();
        if let Some(d) = l.defs.first() {
            t = t.replace("%d", &reg(*d));
        }
        for (k, u) in l.uses.iter().enumerate().rev() {
            t = t.replace(&format!("%{k}"), &reg(*u));
        }
        t
    }

    // TRLC-LINKS: REQ-TC-886
    /// The saves (`save`) or the restores of [`Text::save_slots`], per call below the stack
    /// pointer (no static word, REQ-TC-882): `MODIFY(I7, -n)` first, slot `k` at
    /// `DM(1 + k, I7)`, DAG1 registers through the DAG2 pointer set to I7 (saved before and
    /// restored after them when the routine keeps it); a pointer loaded again after each
    /// run-time call ([`Facts::restored`]) is not restored at the return.
    fn save_code(&self, save: bool) -> Vec<String> {
        let slots = self.save_slots();
        if slots.is_empty() {
            return Vec::new();
        }
        let n = slots.len();
        let dag1 = |r: &str| r.starts_with('I') && r[1..].parse::<u8>().is_ok_and(|i| i < 8);
        let mem = |k: usize, r: &str| match (dag1(r), self.ptr) {
            (true, Some(p)) => format!("PM({}, I{p})", 1 + k),
            _ => format!("DM({}, I7)", 1 + k),
        };
        let move_ = |k: usize, r: &str| match save {
            true => format!("    {} = {r};", mem(k, r)),
            false => format!("    {r} = {};", mem(k, r)),
        };
        // a pointer loaded again after each run-time call holds its value at the return
        let again = |r: &str| {
            let n = r.strip_prefix('I').and_then(|n| n.parse::<u8>().ok());
            n.is_some_and(|n| self.restored >> n & 1 != 0)
        };
        let (d1, rest): (Vec<_>, Vec<_>) = (slots.iter().enumerate())
            .filter(|x| save || !again(x.1))
            .partition(|x| dag1(x.1));
        let set_ptr = self.ptr.map(|p| format!("    I{p} = I7;"));
        let mut out = Vec::new();
        if save {
            out.push(format!("    MODIFY(I7, -{n});"));
            out.extend(rest.iter().map(|(k, r)| move_(*k, r)));
            out.extend(set_ptr.filter(|_| !d1.is_empty()));
            out.extend(d1.iter().map(|(k, r)| move_(*k, r)));
        } else {
            out.extend(set_ptr.filter(|_| !d1.is_empty()));
            out.extend(d1.iter().map(|(k, r)| move_(*k, r)));
            out.extend(rest.iter().map(|(k, r)| move_(*k, r)));
            out.push(format!("    MODIFY(I7, {n});"));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-885, REQ-TC-886
    /// After a run-time call: the kernel's pointers the call may have written
    /// ([`Facts::restored`]) loaded again from their slots, a DAG2 register through I7, a
    /// DAG1 register through R2 (the call wrote it; PGR 9-13).
    fn restore_pointers(&self) -> Vec<String> {
        let slots = self.save_slots();
        let mut out = Vec::new();
        for i in (0..16u8).filter(|i| self.restored >> i & 1 != 0) {
            let Some(k) = slots.iter().position(|s| *s == format!("I{i}")) else {
                continue;
            };
            let mem = format!("DM({}, I7)", 1 + k);
            if i >= 8 {
                out.push(format!("    I{i} = {mem};"));
            } else {
                out.push(format!("    R2 = {mem};"));
                out.push(format!("    I{i} = R2;"));
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-785
    /// Restore the saved registers, set written pins again (and BTF for a kernel that
    /// stores lanes on it), return to SIMD.
    fn ret(&mut self) {
        let restore = self.save_code(false);
        self.lines.extend(restore);
        for p in &self.cx.d.pins {
            if self.written >> p.reg & 1 != 0 {
                self.lines.push(format!("    R{} = {};", p.reg, p.init));
            }
        }
        if self.k.tf {
            // BTF back to the kernel's conditional lane stores (REQ-TC-902), in SISD
            let btf = crate::emit_frame::BTF;
            self.lines.push(format!("    BIT SET ASTATx 0x{btf:X};"));
            self.lines.push(format!("    BIT CLR ASTATy 0x{btf:X};"));
        }
        if self.simd() {
            self.lines.push("    RTS (DB);".into());
            self.lines.push(format!("    BIT SET MODE1 0x{PEYEN:X};"));
            self.lines.push("    NOP;".into());
        } else {
            self.lines.push("    RTS;".into());
        }
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-886
    /// The setup and clear functions of the routine's words, in the kernel instance's DM
    /// part after the kernel's words: `NAME_INST_DM` is the DM part's size with them (the
    /// caller allocates it instead of the kernel's), `NAME_setup(inst, PARAM)` fills its
    /// tables, `NAME_clear(inst)` sets its state (either order with the kernel's).
    fn setup_c(&self) -> String {
        let name = &self.r.sym[1..];
        let base = self.k.inst.dm;
        let size = base + self.r.words.len() as u32;
        let param = self
            .cx
            .d
            .setup
            .as_ref()
            .map_or(String::new(), |p| format!(", {p}"));
        let head = |f: &str, p: &str| {
            format!(
                "static void {name}_{f}(void *inst{p}) {{\n    float *w = (float *)inst + {base};\n    \
                 (void)w;\n"
            )
        };
        let mut setup = head("setup", &param);
        let mut clear = head("clear", "");
        for (k, w) in self.r.words.iter().enumerate() {
            let (cell, zero) = match w.int {
                true => (format!("((int *)w)[{k}]"), "0"),
                false => (format!("w[{k}]"), "0.0f"),
            };
            let e = w.expr.as_deref().unwrap_or(zero);
            let line = format!("    {cell} = {e};\n");
            if w.table {
                setup += &line;
            } else {
                clear += &line;
            }
        }
        format!(
            "#define {name}_INST_DM {}\n{setup}}}\n{clear}}}\n",
            size.max(1)
        )
    }
}

// TRLC-LINKS: REQ-TC-886
/// The DAG2 register DAG1 registers among `saved_i` are saved through (none without them):
/// one the routine need not keep, else one it saves anyway, else one it then saves.
fn save_ptr(k: &Kernel, saved_i: &mut Vec<u8>) -> Option<u8> {
    if !saved_i.iter().any(|&i| i < 8) {
        return None;
    }
    let keep = keeps(k)[1];
    // never a pointer the routine reads (the entry sets the save pointer to I7)
    let read = |i: &u8| k.pointers.iter().any(|p| p.ireg == *i);
    let pool: Vec<u8> = [12u8, 13, 15, 14, 11, 10, 9, 8]
        .into_iter()
        .filter(|i| !read(i))
        .collect();
    if let Some(p) = pool.iter().copied().find(|i| keep >> i & 1 == 0) {
        return Some(p);
    }
    if let Some(p) = pool.iter().copied().find(|i| saved_i.contains(i)) {
        return Some(p);
    }
    let p = pool[0];
    saved_i.push(p);
    Some(p)
}

// TRLC-LINKS: REQ-TC-785
/// Whether `t` is `Rn = Rn`.
fn self_move(t: &str) -> bool {
    t.split_once(" = ")
        .is_some_and(|(a, b)| a == b && a.starts_with('R'))
}

// TRLC-LINKS: REQ-TC-785
/// The condition text of a branch (re-exported for the validator).
pub fn cc(c: crate::routine::RCond) -> &'static str {
    cond_text(c)
}
