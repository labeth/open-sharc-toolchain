// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Roll long, straight-line sequences of volatile register updates into a
//! table walk for -Os. Never combine updates, even to the same address.

use sir::build::{Builder, InstHead};
use sir::{
    Block, BlockData, Cond, Flags, Function, Imm, Inst, Module, Opcode, Space, Term, Type, Value,
};

// TRLC-LINKS: REQ-TC-1622
fn constant(i: &Inst, ty: Type) -> Option<u32> {
    match (&i.op, i.ty, &i.imm) {
        (Opcode::Const, Some(t), Imm::Int(n)) if t == ty => Some(*n as u32),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1622
/// Whether `i` is `op` of these results; an instruction without a result is none of them.
fn computes(i: &Inst, op: Opcode, args: &[Option<Value>]) -> bool {
    i.op == op && i.args.iter().map(|a| Some(*a)).eq(args.iter().copied())
}

// TRLC-LINKS: REQ-TC-1622
fn volatile(i: &Inst, op: Opcode, args: &[Option<Value>]) -> bool {
    i.flags.vol && computes(i, op, args)
}

// TRLC-LINKS: REQ-TC-1622
/// The address, mask and bits of the register update `code` starts with, and its length.
fn update(code: &[Inst]) -> Option<([u32; 3], usize)> {
    let [dst, src, read, mask, and, rest @ ..] = code else {
        return None;
    };
    let ptr = Type::Ptr(Space::Dm);
    let addr = constant(dst, ptr)?;
    if constant(src, ptr)? != addr
        || read.ty != Some(Type::U32)
        || !volatile(read, Opcode::Load, &[src.result])
    {
        return None;
    }
    if !computes(and, Opcode::And, &[read.result, mask.result]) {
        return None;
    }
    let (bits, value, store, n) = match rest {
        [x, or, st, ..] if computes(or, Opcode::Or, &[and.result, x.result]) => {
            (constant(x, Type::U32)?, or.result, st, 8)
        }
        [st, ..] => (0, and.result, st, 6),
        _ => return None,
    };
    let row = [addr, constant(mask, Type::U32)?, bits];
    volatile(store, Opcode::Store, &[dst.result, value]).then_some((row, n))
}

// TRLC-LINKS: REQ-TC-1622
pub(super) fn compact(m: &mut Module) {
    let small = |f: &&mut Function| f.attrs.opt_size && !f.attrs.interrupt;
    for f in m.funcs.iter_mut().filter(small) {
        for idx in 0..f.blocks.len() {
            let Some((start, words)) = updates(&f.blocks[idx]) else {
                continue;
            };
            let sym = format!("{}.init.{}", f.name, idx);
            *f = with_table_walk(f, (idx, start), (&sym, words.len() / 3));
            m.globals.push(super::stream_table(crate::cstream::Table {
                sym,
                words,
                pm: true,
            }));
        }
    }
}

// TRLC-LINKS: REQ-TC-1622
/// The register updates at the end of `block`, where they start and three words for each, if
/// they are worth a table. A void return leaves no users of the matched temporary values.
fn updates(block: &BlockData) -> Option<(usize, Vec<u32>)> {
    if block.term != Term::Ret(None) || block.insts.len() < 16 * 6 {
        return None;
    }
    let mut words = Vec::new();
    let mut k = 0;
    let mut start = 0;
    while k < block.insts.len() {
        if let Some((row, n)) = update(&block.insts[k..]) {
            words.extend(row);
            k += n;
        } else {
            words.clear();
            k += 1;
            start = k;
        }
    }
    (words.len() >= 16 * 3).then_some((start, words))
}

// TRLC-LINKS: REQ-TC-1622
/// `f` with the code of block `idx` from instruction `start` on replaced by a walk over the
/// `count` rows of the table `sym`.
fn with_table_walk(
    f: &Function,
    (idx, start): (usize, usize),
    (sym, count): (&str, usize),
) -> Function {
    let mut b = Builder {
        func: f.clone(),
        cur: Block(idx as u32),
    };
    b.func.blocks[idx].insts.truncate(start);
    let body = b.block();
    let exit = b.block();
    let base = b.addr(Space::Pm, sym, 0);
    let n = b.iconst(Type::I32, count as i64);
    b.br(body, &[base, n]);
    b.switch_to(body);
    let p = b.block_param(body, Type::Ptr(Space::Pm));
    let left = b.block_param(body, Type::I32);
    let one = b.iconst(Type::I32, 1);
    let next = update_from_row(&mut b, p, one);
    let rem = b.bin(Opcode::Sub, left, one);
    let zero = b.iconst(Type::I32, 0);
    let again = b.cmp(Cond::Ne, rem, zero);
    b.cbr(again, (body, &[next, rem]), (exit, &[]));
    b.switch_to(exit);
    b.ret(None);
    b.finish()
}

// TRLC-LINKS: REQ-TC-1622
/// The volatile update that the table row at `p` names (`one` is the constant 1); the address
/// of the next row.
fn update_from_row(b: &mut Builder, p: Value, one: Value) -> Value {
    let addr = b.load(Type::Ptr(Space::Dm), p);
    let p = b.ptradd(p, one);
    let mask = b.load(Type::U32, p);
    let p = b.ptradd(p, one);
    let bits = b.load(Type::U32, p);
    let next = b.ptradd(p, one);
    let vol = Flags {
        vol: true,
        ..Flags::default()
    };
    let old = b
        .inst(
            InstHead::new(Opcode::Load, Some(Type::U32)).flags(vol),
            &[addr],
        )
        .unwrap();
    let masked = b.bin(Opcode::And, old, mask);
    let result = b.bin(Opcode::Or, masked, bits);
    b.inst(
        InstHead::new(Opcode::Store, None).flags(vol),
        &[addr, result],
    );
    next
}

#[cfg(test)]
mod tests {
    use super::*;
    use sir::Sig;

    // TRLC-LINKS: REQ-TC-1622
    /// `n` volatile updates of registers, every second one without bits to set.
    fn updates_of(n: u32) -> Module {
        let sig = Sig {
            params: vec![],
            ret: None,
            variadic: false,
        };
        let mut b = Builder::new("f", sig);
        b.func.attrs.opt_size = true;
        let vol = Flags {
            vol: true,
            ..Flags::default()
        };
        for k in 0..n {
            let ptr = Type::Ptr(Space::Dm);
            let dst = b.iconst(ptr, i64::from(0x2400 + k));
            let src = b.iconst(ptr, i64::from(0x2400 + k));
            let load = InstHead::new(Opcode::Load, Some(Type::U32)).flags(vol);
            let read = b.inst(load, &[src]).unwrap();
            let mask = b.iconst(Type::U32, 0xF0);
            let mut value = b.bin(Opcode::And, read, mask);
            if k % 2 == 0 {
                let bits = b.iconst(Type::U32, i64::from(k + 1));
                value = b.bin(Opcode::Or, value, bits);
            }
            let store = InstHead::new(Opcode::Store, None).flags(vol);
            b.inst(store, &[dst, value]);
        }
        b.ret(None);
        let mut m = Module::default();
        m.funcs.push(b.finish());
        m
    }

    // TRLC-LINKS: REQ-TC-1622
    #[test]
    fn updates_with_and_without_bits_share_a_table() {
        let block = &updates_of(16).funcs[0].blocks[0];
        let (start, words) = updates(block).expect("a table");
        assert_eq!((start, words.len()), (0, 48));
        assert_eq!(words[..6], [0x2400, 0xF0, 1, 0x2401, 0xF0, 0]);
        let mut m = updates_of(16);
        compact(&mut m);
        assert_eq!(m.globals.len(), 1);
    }

    // TRLC-LINKS: REQ-TC-1622
    #[test]
    fn few_updates_stay_code() {
        let mut m = updates_of(15);
        compact(&mut m);
        assert!(m.globals.is_empty());
    }
}
