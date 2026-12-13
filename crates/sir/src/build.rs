// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! A small builder for constructing functions instruction by instruction.

use crate::arith::MulFmt;
use crate::ir::*;

/// The opcode, result type, flags and immediate of an instruction `Builder::inst` appends.
#[derive(Clone, Debug)]
pub struct InstHead {
    pub op: Opcode,
    pub ty: Option<Type>,
    pub flags: Flags,
    pub imm: Imm,
}

impl InstHead {
    // TRLC-LINKS: REQ-TC-051
    /// `op` with result type `ty`, default flags and no immediate.
    pub fn new(op: Opcode, ty: Option<Type>) -> InstHead {
        InstHead {
            op,
            ty,
            flags: Flags::default(),
            imm: Imm::None,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// The same head with `flags`.
    pub fn flags(self, flags: Flags) -> InstHead {
        InstHead { flags, ..self }
    }
    // TRLC-LINKS: REQ-TC-051
    /// The same head with the immediate `imm`.
    pub fn imm(self, imm: Imm) -> InstHead {
        InstHead { imm, ..self }
    }
}

// TRLC-LINKS: REQ-TC-051
/// The branch target `t.0` with the block arguments `t.1`.
fn target(t: (Block, &[Value])) -> Target {
    Target {
        block: t.0,
        args: t.1.to_vec(),
    }
}

/// Builds one function. Instructions are appended to the current block.
#[derive(Debug)]
pub struct Builder {
    pub func: Function,
    pub cur: Block,
}

impl Builder {
    // TRLC-LINKS: REQ-TC-051
    pub fn new(name: &str, sig: Sig) -> Builder {
        let mut func = Function::new(name, sig.clone());
        func.attrs.variadic = sig.variadic;
        Builder {
            func,
            cur: Block(0),
        }
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn finish(self) -> Function {
        self.func
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn param(&self, k: usize) -> Value {
        self.func.blocks[0].params[k]
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn block(&mut self) -> Block {
        self.func.add_block()
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn switch_to(&mut self, b: Block) {
        self.cur = b;
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn block_param(&mut self, b: Block, t: Type) -> Value {
        self.func.add_param(b, t)
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn ty(&self, v: Value) -> Type {
        self.func.ty(v)
    }
    // TRLC-LINKS: REQ-TC-051
    /// Appends a generic instruction; returns its result if `head.ty` is given.
    pub fn inst(&mut self, head: InstHead, args: &[Value]) -> Option<Value> {
        let result = head.ty.map(|t| self.func.new_value(t));
        let b = self.cur;
        self.func.block_mut(b).insts.push(Inst {
            result,
            ty: head.ty,
            op: head.op,
            flags: head.flags,
            imm: head.imm,
            args: args.to_vec(),
        });
        result
    }
    // TRLC-LINKS: REQ-TC-051
    /// Appends the instruction `op.0` with a result of type `op.1` and default flags.
    fn v(&mut self, op: (Opcode, Type), imm: Imm, args: &[Value]) -> Value {
        let head = InstHead::new(op.0, Some(op.1)).imm(imm);
        self.inst(head, args).unwrap()
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn iconst(&mut self, ty: Type, n: i64) -> Value {
        self.v((Opcode::Const, ty), Imm::Int(n), &[])
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn f32const(&mut self, x: f32) -> Value {
        self.v(
            (Opcode::Const, Type::F32),
            Imm::Int(x.to_bits() as i64),
            &[],
        )
    }
    // TRLC-LINKS: REQ-TC-051
    /// A binary operation whose result type is the operand type.
    pub fn bin(&mut self, op: Opcode, a: Value, b: Value) -> Value {
        let t = self.ty(a);
        self.v((op, t), Imm::None, &[a, b])
    }
    // TRLC-LINKS: REQ-TC-051
    /// A binary operation with `flags` whose result type is the type of the first operand.
    pub fn bin_flags(&mut self, op: Opcode, flags: Flags, ab: [Value; 2]) -> Value {
        let t = self.ty(ab[0]);
        let head = InstHead::new(op, Some(t)).flags(flags);
        self.inst(head, &ab).unwrap()
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn un(&mut self, op: Opcode, a: Value) -> Value {
        let t = self.ty(a);
        self.v((op, t), Imm::None, &[a])
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn cmp(&mut self, c: Cond, a: Value, b: Value) -> Value {
        self.v((Opcode::Cmp, Type::I1), Imm::Cond(c), &[a, b])
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn select(&mut self, c: Value, a: Value, b: Value) -> Value {
        let t = self.ty(a);
        self.v((Opcode::Select, t), Imm::None, &[c, a, b])
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn conv(&mut self, a: Value, to: Type) -> Value {
        if self.ty(a) == to {
            return a;
        }
        self.v((Opcode::Conv, to), Imm::None, &[a])
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn bitcast(&mut self, a: Value, to: Type) -> Value {
        if self.ty(a) == to {
            return a;
        }
        self.v((Opcode::Bitcast, to), Imm::None, &[a])
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn load(&mut self, ty: Type, p: Value) -> Value {
        self.v((Opcode::Load, ty), Imm::None, &[p])
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn store(&mut self, p: Value, x: Value) {
        self.inst(InstHead::new(Opcode::Store, None), &[p, x]);
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn ptradd(&mut self, p: Value, n: Value) -> Value {
        let t = self.ty(p);
        self.v((Opcode::PtrAdd, t), Imm::None, &[p, n])
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn addr(&mut self, space: Space, sym: &str, off: i64) -> Value {
        self.v(
            (Opcode::Addr, Type::Ptr(space)),
            Imm::Sym(sym.to_string(), off),
            &[],
        )
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn stack(&mut self, words: u32) -> Value {
        self.v(
            (Opcode::Stack, Type::Ptr(Space::Dm)),
            Imm::Int(words as i64),
            &[],
        )
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn call(&mut self, name: &str, ret: Option<Type>, args: &[Value]) -> Option<Value> {
        let head = InstHead::new(Opcode::Call, ret).imm(Imm::Sym(name.to_string(), 0));
        self.inst(head, args)
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn intrin(&mut self, name: &str, ret: Option<Type>, args: &[Value]) -> Option<Value> {
        let head = InstHead::new(Opcode::Intrin, ret).imm(Imm::Name(name.to_string()));
        self.inst(head, args)
    }
    // TRLC-LINKS: REQ-TC-051
    /// `acc.mac` (`acc.mac.sub` when `sub`): the accumulator `acc_x_y[0]` plus (minus) the
    /// product of `acc_x_y[1]` and `acc_x_y[2]` in the format `fmt`.
    pub fn mac(&mut self, acc_x_y: [Value; 3], fmt: MulFmt, sub: bool) -> Value {
        let flags = Flags {
            sub,
            ..Default::default()
        };
        let head = InstHead::new(Opcode::AccMac, Some(Type::Acc))
            .flags(flags)
            .imm(Imm::Mul(fmt));
        self.inst(head, &acc_x_y).unwrap()
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn is_terminated(&self) -> bool {
        !matches!(self.func.block(self.cur).term, Term::Unreachable)
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn term(&mut self, t: Term) {
        let b = self.cur;
        self.func.block_mut(b).term = t;
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn br(&mut self, b: Block, args: &[Value]) {
        self.term(Term::Br(Target {
            block: b,
            args: args.to_vec(),
        }));
    }
    // TRLC-LINKS: REQ-TC-051
    /// Ends the block with a branch on `c` to `then.0` (arguments `then.1`), else to `els.0`.
    pub fn cbr(&mut self, c: Value, then: (Block, &[Value]), els: (Block, &[Value])) {
        self.term(Term::CondBr(c, target(then), target(els)));
    }
    // TRLC-LINKS: REQ-TC-051
    pub fn ret(&mut self, v: Option<Value>) {
        self.term(Term::Ret(v));
    }
}
