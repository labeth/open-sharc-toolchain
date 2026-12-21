// ENGMODEL-OWNER-UNIT: FU-TC-CC-REGALLOC
//! A DAG register (I, M, L, B) is never the data of a memory access whose address
//! register is in the same DAG. The PGR says "the Ureg may not be from the same DAG (that
//! is, DAG1 or DAG2) as Ia/Mb or Ic/Md" (type 3, PGR 9-13; type 15, 9-56), and "transfers
//! to the same DAG registers are not allowed and the assembler returns an error" (6-15).
//!
//! - Before allocation, [`split`] sends every load and store of a DAG register through a
//!   data register: `Rt = DM(a); Ix = Rt` and `Rt = Ix; DM(a) = Rt`. Spills of index
//!   registers do the same (regalloc), and frame code goes through R2 (frame.rs).
//! - After allocation, [`fold`] joins the pair back into one access when the data register
//!   is dead and the two DAGs differ (or the address is absolute), which is legal.
//! - `loopcheck::check_abi` rejects any same-DAG transfer left in the final code.

use crate::mir::{Addr, Class, MFunc, Reg, Sys, MI};

// TRLC-LINKS: REQ-TC-455
/// The DAG (0 = DAG1, 1 = DAG2) of a physical DAG register.
pub fn dag(r: Reg) -> Option<u8> {
    match r {
        Reg::I(n) | Reg::M(n) | Reg::Sys(Sys::L(n)) => Some(n / 8),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-455
/// The DAG an address uses (stack slots are addressed through I6).
pub fn addr_dag(a: &Addr) -> Option<u8> {
    match a {
        Addr::Off(r, _) | Addr::Post(r, _) | Addr::PostImm(r, _) | Addr::PreM(r, _) => dag(*r),
        Addr::Slot(..) => Some(0),
        Addr::Abs(..) => None,
    }
}

// TRLC-LINKS: REQ-TC-455
/// True if an access moves a DAG register through an address of the same DAG.
pub fn same_dag(data: Reg, a: &Addr) -> bool {
    matches!((dag(data), addr_dag(a)), (Some(x), Some(y)) if x == y)
}

// TRLC-LINKS: REQ-TC-455
fn dag_vreg(mf: &MFunc, r: Reg) -> bool {
    match r {
        Reg::V(v) => matches!(
            mf.vclass.get(v as usize),
            Some(Class::I1 | Class::I2 | Class::M1 | Class::M2)
        ),
        r => dag(r).is_some(),
    }
}

thread_local! {
    pub(crate) static SAME_LOADS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-455
/// Same-DAG loads are avoided too (the default). `-fdag-same-loads` (or
/// `SHARC_CC_DAG_SAME_LOADS=1` for the library entry points) permits pre-modify ones, as the
/// vendor's compiled code has them; it stays off until hardware evidence exists. Stores and
/// post-modify loads are never same-DAG.
pub fn strict_loads() -> bool {
    !SAME_LOADS.with(|c| c.get())
}

// TRLC-LINKS: REQ-TC-455
/// The setting `SHARC_CC_DAG_SAME_LOADS` asks for (off unless it is `1`).
pub fn same_loads_from_env() -> bool {
    std::env::var_os("SHARC_CC_DAG_SAME_LOADS").is_some_and(|v| v == "1")
}

// TRLC-LINKS: REQ-TC-455
/// Runs `f` with same-DAG pre-modify loads permitted or not.
pub fn with_same_loads<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let old = SAME_LOADS.with(|c| c.replace(on));
    let r = f();
    SAME_LOADS.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-455
/// Before allocation: loads and stores of DAG registers through a new data register.
pub fn split(mf: &mut MFunc) {
    let old = std::mem::take(&mut mf.insts);
    let mut out = Vec::with_capacity(old.len());
    for mi in old {
        match mi {
            MI::Ld(d, pm, a)
                if dag_vreg(mf, d)
                    && (strict_loads() || matches!(a, Addr::Post(..) | Addr::PostImm(..))) =>
            {
                let t = mf.vreg(Class::R);
                out.push(MI::Ld(t, pm, a));
                out.push(MI::Mov(None, d, t));
            }
            MI::St(s, pm, a) if dag_vreg(mf, s) => {
                let t = mf.vreg(Class::R);
                out.push(MI::Mov(None, t, s));
                out.push(MI::St(t, pm, a));
            }
            m => out.push(m),
        }
    }
    mf.insts = out;
}

// TRLC-LINKS: REQ-TC-455
/// After allocation: `Rt = DM(a); Ix = Rt` becomes `Ix = DM(a)`, and `Rt = Ix; DM(a) = Rt`
/// becomes `DM(a) = Ix`, where Rt is dead afterwards and the access is legal (the DAGs
/// differ or the address is absolute).
/// The address form takes a universal register as the datum: absolute (type 14), pre-modify
/// by an immediate (type 15) or by an M register, post-modify by an M register (type 3).
/// A post-modify by an immediate exists only for data registers (type 4, `dreg`), so
/// `PM(I12, 1) = I5` has no encoding.
fn ureg_addr(a: &Addr) -> bool {
    !matches!(a, Addr::PostImm(..))
}

/// The DAG register `data` can be the datum of an access through `a`: the access is in the
/// universal-register form and the DAGs differ (or the address is absolute).
// TRLC-LINKS: REQ-TC-052, REQ-TC-455
fn ureg_legal(data: Reg, a: &Addr) -> bool {
    dag(data).is_some() && !same_dag(data, a) && ureg_addr(a)
}

/// The one access that replaces the pair `x; y` (a load and a move into a DAG register, or a
/// move from one and a store), when the data register between them is `dead` afterwards.
// TRLC-LINKS: REQ-TC-052, REQ-TC-455
fn fold_pair(x: &MI, y: &MI, dead: impl Fn(&Reg) -> bool) -> Option<MI> {
    match (x, y) {
        (MI::Ld(t, pm, a), MI::Mov(None, d, s)) if s == t && dead(t) && ureg_legal(*d, a) => {
            Some(MI::Ld(*d, *pm, a.clone()))
        }
        (MI::Mov(None, t, s), MI::St(x, pm, a)) if x == t && dead(t) && ureg_legal(*s, a) => {
            Some(MI::St(*s, *pm, a.clone()))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-455
pub fn fold(mf: &mut MFunc) {
    let live = crate::peep_proven::liveness(&mf.insts);
    let n = mf.insts.len();
    let mut out: Vec<MI> = Vec::with_capacity(n);
    let mut k = 0;
    while k < n {
        let dead = |r: &Reg| matches!(r, Reg::R(x) if live[k + 1] & (1 << x) == 0);
        let pair = mf
            .insts
            .get(k + 1)
            .and_then(|y| fold_pair(&mf.insts[k], y, dead));
        match pair {
            Some(m) => {
                out.push(m);
                k += 2;
            }
            None => {
                out.push(mf.insts[k].clone());
                k += 1;
            }
        }
    }
    mf.insts = out;
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-455
    /// A pointer stored or loaded through a post-modify by an immediate keeps its data
    /// register: `PM(I12, 1) = I5` has no encoding (type 4 takes only data registers);
    /// with an M-register post-modify the pair folds.
    #[test]
    fn no_fold_into_post_modify_immediate() {
        let st = |a: Addr| {
            let mut mf = MFunc {
                insts: vec![
                    MI::Mov(None, Reg::R(8), Reg::I(5)),
                    MI::St(Reg::R(8), true, a),
                    MI::Li(Reg::R(8), crate::mir::Imm::Num(0)),
                    MI::Ret,
                ],
                ..Default::default()
            };
            fold(&mut mf);
            mf.insts.len()
        };
        assert_eq!(st(Addr::PostImm(Reg::I(12), 1)), 4);
        assert_eq!(st(Addr::Post(Reg::I(12), Reg::M(14))), 3);
        let mut mf = MFunc {
            insts: vec![
                MI::Ld(Reg::R(8), true, Addr::PostImm(Reg::I(12), 1)),
                MI::Mov(None, Reg::I(5), Reg::R(8)),
                MI::Li(Reg::R(8), crate::mir::Imm::Num(0)),
                MI::Ret,
            ],
            ..Default::default()
        };
        fold(&mut mf);
        assert_eq!(mf.insts.len(), 4);
    }
}
