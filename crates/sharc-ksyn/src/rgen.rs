// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Lowering a routine (crate::routine) to SISD instructions on variables, bound to the
//! kernel's contract: kept values in their registers, objects at their places, stream and
//! ring words through the guard's pointers, the iteration number from a stream pointer and
//! its bias word, division through the run-time `__sharc_fdiv` (docs/abi.md call sequence).
//!
//! An instruction is a text with `%d` (the defined variable's register) and `%0`, `%1`
//! (the used variables' registers) left for the register allocator (crate::ralloc).

use crate::desc::RegionKind;
use crate::emit::Kernel;
use crate::emit_frame::dag_operand;
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::routine::{Exit, Place, RCond, ROp, RStmt, Routine, Test, Ty};

/// How an instruction changes the flow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LFlow {
    Next,
    /// The start of block `b`.
    Label(usize),
    /// `IF cc JUMP` to block `b`.
    CondJump(usize),
    Jump(usize),
    Return,
}

/// One lowered instruction.
#[derive(Clone, Debug)]
pub struct LI {
    pub text: String,
    pub defs: Vec<usize>,
    pub uses: Vec<usize>,
    /// Data registers it writes besides its variable (bit r = R r).
    pub clobber: u16,
    pub flow: LFlow,
}

/// The run-time routine's argument, result and clobbered registers (docs/abi.md).
const DIV_CLOBBER: u16 = 1 << 0 | 1 << 1 | 1 << 2 | 1 << 4 | 1 << 8 | 1 << 12;

/// The lowering state.
pub struct Gen<'a> {
    pub cx: &'a Ctx<'a>,
    pub k: &'a Kernel,
    pub r: &'a Routine,
    /// Variable types, the routine's then temporaries.
    pub tys: Vec<Ty>,
    pub out: Vec<LI>,
    /// The index register ring loads go through.
    pub ring_i: u8,
    /// The index registers holding the kernel instance's DM and PM part (REQ-TC-882),
    /// loaded at the entry through the kernel's frame (`None`: not read).
    pub inst_i: [Option<u8>; 2],
    /// The block's variable holding a ring length.
    ring_len: Option<(i64, usize)>,
    /// Circular stream pointers an access moved: (index register, words) (REQ-TC-887).
    moved: Vec<(u8, i64)>,
}

/// Its name only: the state is large and holds references to shared data.
impl<'a> std::fmt::Debug for Gen<'a> {
    // TRLC-LINKS: REQ-TC-785
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Gen").finish_non_exhaustive()
    }
}

type R<T> = Result<T, String>;

impl<'a> Gen<'a> {
    // TRLC-LINKS: REQ-TC-785
    pub fn new(cx: &'a Ctx<'a>, k: &'a Kernel, (r, ring_i): (&'a Routine, u8)) -> Gen<'a> {
        Gen {
            cx,
            k,
            r,
            tys: r.tys.clone(),
            out: Vec::new(),
            ring_i,
            inst_i: [None, None],
            ring_len: None,
            moved: Vec::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// Lower every block (the entry's kept values first, then the instance registers: a
    /// DAG1 instance register is loaded through a data register, which must not be one the
    /// kernel keeps a value in before that value is read).
    pub fn lower(&mut self) -> R<()> {
        for (b, blk) in self.r.blocks.iter().enumerate() {
            self.out.push(flow(LFlow::Label(b)));
            self.ring_len = None;
            let (keeps, rest): (Vec<&RStmt>, Vec<&RStmt>) = blk
                .stmts
                .iter()
                .partition(|s| matches!(s, RStmt::Keep { .. }));
            if b != 0 && !keeps.is_empty() {
                return Err(format!(
                    "block {}: keep reads only in the entry block",
                    blk.name
                ));
            }
            for s in keeps {
                self.stmt(s)?;
            }
            if b == 0 {
                self.load_inst();
            }
            for s in rest {
                self.stmt(s)?;
            }
            self.exit(b, blk.exit);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    fn temp(&mut self) -> usize {
        self.tys.push(Ty::I);
        self.tys.len() - 1
    }

    // TRLC-LINKS: REQ-TC-785
    fn push(&mut self, text: impl Into<String>, defs: &[usize], uses: &[usize]) {
        self.out.push(li(text, (defs, uses), LFlow::Next));
    }

    // TRLC-LINKS: REQ-TC-785
    fn stmt(&mut self, s: &RStmt) -> R<()> {
        match s {
            RStmt::Const { dst, bits } => self.push(format!("R%d = 0x{bits:08X}"), &[*dst], &[]),
            RStmt::Keep { dst, val, lane } => self.keep(*dst, *val, *lane)?,
            RStmt::Iter { dst } => self.iter(*dst)?,
            RStmt::Load { dst, at } => {
                self.circ_move(*at)?;
                let mem = self.mem(*at)?;
                self.push(format!("R%d = {mem}"), &[*dst], &[]);
            }
            RStmt::Store { at, src } => self.store(*at, *src)?,
            RStmt::Op { op, dst, srcs } => self.op(*op, *dst, srcs),
            RStmt::Sel { dst, test, a, b } => self.sel(*dst, test, (*a, *b)),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// A store to every copy of `at`.
    fn store(&mut self, at: Place, src: usize) -> R<()> {
        self.circ_move(at)?;
        for mem in self.mems(at)? {
            self.push(format!("{mem} = R%0"), &[], &[src]);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-887
    /// Before an access to a circular stream's word at an offset from its pointer: a
    /// pre-modify address does not wrap (PGR 6-21), so the pointer moves to the word with
    /// `MODIFY` (wrapped in the chain's buffer, B and L the kernel's), from where an earlier
    /// access left it, and the access reads at 0. The block's exit moves it back (the
    /// offsets are shorter than the buffer, the stream's count).
    fn circ_move(&mut self, at: Place) -> R<()> {
        let d = self.cx.d;
        let Place::Obj { obj, lane } = at else {
            return Ok(());
        };
        let region = d.objs[obj].region;
        if !matches!(
            d.regions[region].kind,
            RegionKind::Stream { circ: true, .. }
        ) {
            return Ok(());
        }
        let ((i, lead), ()) = self.pointer(region)?;
        let off = i64::from(d.objs[obj].at.unwrap_or(0)) + i64::from(lane) - lead;
        if !(-32..32).contains(&off) {
            return Err(format!(
                "{} is {off} words from its pointer",
                d.obj_name(obj)
            ));
        }
        let now = self.moved.iter().position(|m| m.0 == i);
        let was = now.map_or(0, |n| self.moved.swap_remove(n).1);
        if off != was {
            self.push(format!("MODIFY(I{i}, {})", off - was), &[], &[]);
        }
        if off != 0 {
            self.moved.push((i, off));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-887
    /// The circular stream pointers moved back (at a block's exit).
    fn circ_back(&mut self) {
        for (i, off) in std::mem::take(&mut self.moved) {
            self.push(format!("MODIFY(I{i}, {})", -off), &[], &[]);
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// `dst = a` where the test holds, else `b`.
    fn sel(&mut self, dst: usize, test: &Test, (a, b): (usize, usize)) {
        let f = if self.tys[dst] == Ty::F { 'F' } else { 'R' };
        self.push("R%d = R%0", &[dst], &[b]);
        let cc = self.test(test);
        self.push(format!("IF {cc} {f}%d = PASS {f}%0"), &[dst], &[a, dst]);
    }

    // TRLC-LINKS: REQ-TC-785
    /// A kept value's lane from its register; it clobbers every kept register so no read
    /// before it overwrites one.
    fn keep(&mut self, dst: usize, val: usize, lane: u8) -> R<()> {
        let reg = self
            .k
            .keep
            .iter()
            .find(|x| x.0 == val)
            .map(|x| x.1)
            .ok_or_else(|| format!("{} is not kept by the guard", self.cx.d.vals[val]))?;
        let all = self.k.keep.iter().fold(0u16, |m, x| m | 1 << x.1);
        let side = if lane == 0 { 'R' } else { 'S' };
        let mut l = li(format!("R%d = {side}{reg}"), (&[dst], &[]), LFlow::Next);
        l.clobber = all;
        self.out.push(l);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// The iteration number: a stream pointer plus its bias word.
    fn iter(&mut self, dst: usize) -> R<()> {
        let p = self
            .k
            .pointers
            .iter()
            .find(|p| p.bias.is_some())
            .ok_or("no stream pointer gives the iteration number")?;
        let (i, w) = (p.ireg, p.bias.unwrap_or(0));
        let t = self.temp();
        self.push(format!("R%d = I{i}"), &[dst], &[]);
        let bias = self
            .k
            .ctx_operand(w)
            .ok_or("a bias word kept in the instance")?;
        self.push(format!("R%d = {bias}"), &[t], &[]);
        self.push("R%d = R%0 + R%1", &[dst], &[dst, t]);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-882, REQ-TC-886
    /// The kernel instance's parts into their index registers, from the instance pointer's
    /// word of the kernel's frame (a `CALL` keeps the kernel's frame pointer). A DAG
    /// register is not loaded through an index register of its own DAG (PGR 9-13): such a
    /// load goes through a data register.
    fn load_inst(&mut self) {
        let [dm, pm] = self.inst_i;
        if let Some(i) = dm {
            self.load_dag(i, (6, -2 - i64::from(self.k.inst_frame())));
        }
        if let Some(j) = pm {
            match dm {
                Some(i) => self.load_dag(j, (i, 0)),
                None => {
                    self.load_dag(j, (6, -2 - i64::from(self.k.inst_frame())));
                    self.load_dag(j, (j, 0));
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-886
    /// `I{dst}` from the word at `off` from `I{src}`: directly when they are of different
    /// DAGs, else through a data register.
    fn load_dag(&mut self, dst: u8, (src, off): (u8, i64)) {
        let bus = if src >= 8 { "PM" } else { "DM" };
        let word = format!("{bus}({off}, I{src})");
        if (dst >= 8) != (src >= 8) {
            self.push(format!("I{dst} = {word}"), &[], &[]);
            return;
        }
        let t = self.temp();
        self.push(format!("R%d = {word}"), &[t], &[]);
        self.push(format!("I{dst} = R%0"), &[], &[t]);
    }

    // TRLC-LINKS: REQ-TC-882
    /// Word `w` of kernel block `blk` through the instance register of its part.
    fn inst_word(&self, blk: usize, w: u32) -> R<String> {
        let b = &self.k.layout.blocks[blk];
        let off = self.k.inst.blocks[blk].ok_or("the routine reads a frame block")?;
        let i = self.inst_i[usize::from(b.bus == Bus::Pm)].ok_or("no instance register")?;
        Ok(dag_operand(off + w, i))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The operand of a load from `at` (one copy).
    fn mem(&mut self, at: Place) -> R<String> {
        Ok(self.mems(at)?.swap_remove(0))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The operands of every copy of `at` (a store writes them all).
    fn mems(&mut self, at: Place) -> R<Vec<String>> {
        match at {
            Place::Word(k) => {
                // the routine's words follow the kernel's DM part (REQ-TC-886)
                let i = self.inst_i[0].ok_or("no instance register")?;
                Ok(vec![dag_operand(self.k.inst.dm + k as u32, i)])
            }
            Place::Obj { obj, lane } => self.obj_mems(obj, lane),
            Place::Ring { obj, lane, back } => Ok(vec![self.ring(obj, lane, back)?]),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    fn obj_mems(&self, obj: usize, lane: u8) -> R<Vec<String>> {
        let d = self.cx.d;
        let region = d.objs[obj].region;
        if let RegionKind::Stream { .. } = d.regions[region].kind {
            let p = self.pointer(region)?;
            let circ = matches!(
                d.regions[region].kind,
                RegionKind::Stream { circ: true, .. }
            );
            // a circular stream's word: at 0 from the pointer moved to it (Gen::circ_off)
            let off = match circ {
                true => 0,
                false => i64::from(d.objs[obj].at.unwrap_or(0)) + i64::from(lane) - p.0 .1,
            };
            if !(-32..32).contains(&off) {
                return Err(format!(
                    "{} is {off} words from its pointer",
                    d.obj_name(obj)
                ));
            }
            let bus = if p.0 .0 >= 8 { "PM" } else { "DM" };
            return Ok(vec![format!("{bus}({off}, I{})", p.0 .0)]);
        }
        let l = &self.k.layout;
        let copies: Vec<String> = [Bus::Dm, Bus::Pm]
            .into_iter()
            .filter_map(|b| l.at(obj, b))
            .map(|(blk, w)| self.inst_word(blk, w + u32::from(lane)))
            .collect::<R<_>>()?;
        if copies.is_empty() {
            return Err(format!("{} has no place", d.obj_name(obj)));
        }
        Ok(copies)
    }

    // TRLC-LINKS: REQ-TC-785
    /// The guard's pointer into `region`: ((index register, lead), its block or stream).
    fn pointer(&self, region: usize) -> R<((u8, i64), ())> {
        self.k
            .pointers
            .iter()
            .find(|p| p.region == region)
            .map(|p| ((p.ireg, p.lead), ()))
            .ok_or_else(|| format!("no pointer into {}", self.cx.d.regions[region].name))
    }

    // TRLC-LINKS: REQ-TC-785
    /// A ring word `back` iterations before the call: its address from the ring pointer,
    /// modulo the ring, into the routine's index register.
    fn ring(&mut self, obj: usize, lane: u8, back: u32) -> R<String> {
        let d = self.cx.d;
        let region = d.objs[obj].region;
        let RegionKind::Ring { len, step } = d.regions[region].kind else {
            return Err("not a ring".into());
        };
        let ((ireg, lead), ()) = self.pointer(region)?;
        let bk = (self.k.layout.blocks.iter())
            .position(|b| b.region == region)
            .ok_or("the ring has no block")?;
        let pm = self.k.layout.blocks[bk].bus == Bus::Pm;
        let part = self.inst_i[usize::from(pm)].ok_or("no instance register")?;
        let off = self.k.inst.blocks[bk].ok_or("a ring in the frame")?;
        let at = i64::from(d.objs[obj].at.unwrap_or(0)) + i64::from(lane);
        let len = i64::from(len);
        let c = (lead - at + i64::from(back) * i64::from(step)).rem_euclid(len);
        let bus = if pm { "PM" } else { "DM" };
        if c == 0 {
            return Ok(format!("{bus}(0, I{ireg})"));
        }
        // the ring's base from the instance; I + ((I - base - c) mod len) - (I - base)
        let (t, u, base) = (self.temp(), self.temp(), self.temp());
        self.push(format!("R%d = I{part}"), &[base], &[]);
        if off != 0 {
            self.push(format!("R%d = {off}"), &[u], &[]);
            self.push("R%d = R%0 + R%1", &[base], &[base, u]);
        }
        self.push(format!("R%d = {c}"), &[u], &[]);
        self.push("R%d = R%0 + R%1", &[u], &[base, u]);
        self.push(format!("R%d = I{ireg}"), &[t], &[]);
        self.push("R%d = R%0 - R%1", &[t], &[t, u]);
        let n = self.len_var(len);
        self.push("IF LT R%d = R%0 + R%1", &[t], &[t, n, t]);
        self.push("R%d = R%0 + R%1", &[t], &[t, base]);
        let i = self.ring_i;
        if (i >= 8) != pm {
            return Err("the routine's index register is on the other bus".into());
        }
        self.push(format!("I{i} = R%0"), &[], &[t]);
        Ok(format!("{bus}(0, I{i})"))
    }

    // TRLC-LINKS: REQ-TC-785
    /// A variable holding `len`, set once per block.
    fn len_var(&mut self, len: i64) -> usize {
        if let Some((l, v)) = self.ring_len {
            if l == len {
                return v;
            }
        }
        let v = self.temp();
        self.push(format!("R%d = {len}"), &[v], &[]);
        self.ring_len = Some((len, v));
        v
    }

    // TRLC-LINKS: REQ-TC-785
    fn op(&mut self, op: ROp, dst: usize, srcs: &[usize]) {
        let text = match op {
            ROp::BSet(k) => format!("R%d = BSET R%0 BY {k}"),
            ROp::BClr(k) => format!("R%d = BCLR R%0 BY {k}"),
            ROp::FDiv => return self.fdiv(dst, srcs),
            o => OP_TEXT
                .iter()
                .find(|x| x.0 == o)
                .map_or("?", |x| x.1)
                .to_string(),
        };
        self.push(text, &[dst], srcs);
    }

    // TRLC-LINKS: REQ-TC-785, REQ-TC-887
    /// `dst = a / b` through `__sharc_fdiv` (a in R4, b in R8, result R0).
    fn fdiv(&mut self, dst: usize, srcs: &[usize]) {
        // a caller-saved pointer the call may write comes back with the return (its save)
        self.moved
            .retain(|m| crate::remit::CALLER_I >> m.0 & 1 == 0);
        let mv = |text: &str, src: usize, reg: u8| {
            let mut l = li(text, (&[], &[src]), LFlow::Next);
            l.clobber = 1 << reg;
            l
        };
        self.out.push(mv("R4 = R%0", srcs[0], 4));
        self.out.push(mv("R8 = R%0", srcs[1], 8));
        let call = if self.cx.m.cpu.has_dp() {
            "R2 = I6\nI6 = I7\nJUMP __sharc_fdiv (DB)"
        } else {
            "CJUMP __sharc_fdiv (DB)"
        };
        let mut l = li(
            format!("{call}\nDM(I7, M7) = R2\nDM(I7, M7) = PC"),
            (&[], &[]),
            LFlow::Next,
        );
        l.clobber = DIV_CLOBBER;
        self.out.push(l);
        self.push("R%d = R0", &[dst], &[]);
    }

    // TRLC-LINKS: REQ-TC-785
    /// The flags of a test; the condition that holds when it passes.
    fn test(&mut self, t: &Test) -> String {
        let f = if self.tys[t.a] == Ty::F { 'F' } else { 'R' };
        let (text, uses) = match (t.cond, t.b) {
            (RCond::Set(k) | RCond::Clr(k), _) => (format!("BTST R%0 BY {k}"), vec![t.a]),
            (_, Some(b)) => (format!("COMP({f}%0, {f}%1)"), vec![t.a, b]),
            (_, None) => (format!("{f}%0 = PASS {f}%0"), vec![t.a]),
        };
        self.push(text, &[], &uses);
        cond_text(t.cond).to_string()
    }

    // TRLC-LINKS: REQ-TC-785
    fn exit(&mut self, b: usize, e: Exit) {
        self.circ_back();
        let next = b + 1;
        match e {
            Exit::Return => self.out.push(flow(LFlow::Return)),
            Exit::Jump(t) if t == next => {}
            Exit::Jump(t) => self.out.push(flow(LFlow::Jump(t))),
            Exit::Br { test, t, f } => {
                let cc = self.test(&test);
                let mut j = flow(LFlow::CondJump(t));
                j.text = cc;
                self.out.push(j);
                if f != next {
                    self.out.push(flow(LFlow::Jump(f)));
                }
            }
        }
    }
}

/// Instruction templates of the operations.
const OP_TEXT: [(ROp, &str); 13] = [
    (ROp::FMul, "F%d = F%0 * F%1"),
    (ROp::FAdd, "F%d = F%0 + F%1"),
    (ROp::FSub, "F%d = F%0 - F%1"),
    (ROp::FMin, "F%d = MIN(F%0, F%1)"),
    (ROp::FMax, "F%d = MAX(F%0, F%1)"),
    (ROp::FAbs, "F%d = ABS F%0"),
    (ROp::FNeg, "F%d = -F%0"),
    (ROp::Float, "F%d = FLOAT R%0"),
    (ROp::Trunc, "R%d = TRUNC F%0"),
    (ROp::IAdd, "R%d = R%0 + R%1"),
    (ROp::ISub, "R%d = R%0 - R%1"),
    (ROp::IAnd, "R%d = R%0 AND R%1"),
    (ROp::IOr, "R%d = R%0 OR R%1"),
];

/// Condition mnemonics of the comparisons.
const CC_TEXT: [(RCond, &str); 6] = [
    (RCond::Eq, "EQ"),
    (RCond::Ne, "NE"),
    (RCond::Lt, "LT"),
    (RCond::Le, "LE"),
    (RCond::Gt, "GT"),
    (RCond::Ge, "GE"),
];

// TRLC-LINKS: REQ-TC-785
/// The SHARC condition mnemonic of a test.
pub fn cond_text(c: RCond) -> &'static str {
    match c {
        RCond::Set(_) => "NOT SZ",
        RCond::Clr(_) => "SZ",
        c => CC_TEXT.iter().find(|x| x.0 == c).map_or("?", |x| x.1),
    }
}

// TRLC-LINKS: REQ-TC-785
fn li(text: impl Into<String>, (defs, uses): (&[usize], &[usize]), flow: LFlow) -> LI {
    LI {
        text: text.into(),
        defs: defs.to_vec(),
        uses: uses.to_vec(),
        clobber: 0,
        flow,
    }
}

// TRLC-LINKS: REQ-TC-785
/// A flow change without text.
fn flow(f: LFlow) -> LI {
    li("", (&[], &[]), f)
}
