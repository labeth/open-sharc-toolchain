// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! The table of compiler builtins. To add one: add a [`Builtin`] variant
//! and a row in [`BUILTINS`]; the semantic checks are table driven.

/// A compiler builtin function (`__builtin_*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Builtin {
    /// `int __builtin_abs(int)`.
    Abs,
    /// `float __builtin_fabsf(float)`.
    Fabsf,
    /// `float __builtin_sqrtf(float)`: correctly rounded square root.
    Sqrtf,
    /// `__f40 __builtin_sqrtf40(__f40)`: correctly rounded at the 40-bit boundary.
    Sqrtf40,
    /// `__f40 __builtin_fabsf40(__f40)`.
    Fabsf40,
    /// `int __builtin_min(int, int)`.
    Min,
    /// `int __builtin_max(int, int)`.
    Max,
    /// `float __builtin_fmin(float, float)`.
    Fmin,
    /// `float __builtin_fmax(float, float)`.
    Fmax,
    /// `float __builtin_copysignf(float x, float y)`: |x| with the sign of y (one
    /// `Fn = Fx COPYSIGN Fy`, PGR 11-45).
    Copysignf,
    /// `float __builtin_fdiv_fast(float n, float d)`: `div.fast` whatever the build flags
    /// (RECIPS and two Newton steps, PGR 11-41; at most 4 ulp from correct rounding for any
    /// seed table of the documented accuracy, sir::arith::fdiv_fast).
    FdivFast,
    /// `float __builtin_scalbnf(float x, int n)`: x 2^n, one `Fn = SCALB Fx BY Ry`
    /// (PGR 11-34): exact while the result is normal, infinity on overflow, a zero below
    /// 2^-126.
    Scalbnf,
    /// `int __builtin_sat_add(int, int)`: saturating addition.
    SatAdd,
    /// `long __builtin_expect(long v, long expected)`: returns `v`.
    Expect,
    /// `void __builtin_unreachable(void)`.
    Unreachable,
    /// `void __builtin_idle(void)`: wait for an interrupt.
    Idle,
    /// `void __builtin_nop(void)`.
    Nop,
    /// `unsigned __builtin_sysreg_read(int reg)`; `reg` is an integer
    /// constant expression (see `SYSREG_*` in `<sharc.h>`).
    SysregRead,
    /// `void __builtin_sysreg_write(int reg, unsigned value)`.
    SysregWrite,
    /// `void __builtin_sysreg_bit_set(int reg, unsigned mask)`.
    SysregBitSet,
    /// `void __builtin_sysreg_bit_clr(int reg, unsigned mask)`.
    SysregBitClr,
    /// `void __builtin_sysreg_bit_tgl(int reg, unsigned mask)`.
    SysregBitTgl,
    /// `int __builtin_circindex(int index, int incr, unsigned len)`.
    CircIndex,
    /// `T *__builtin_circptr(T *ptr, int incr, T *base, unsigned len)`:
    /// result has the type of `ptr`; `base` may be any object pointer.
    CircPtr,
    /// `_Accum __builtin_mac(_Accum acc, _Fract x, _Fract y)`: `acc + x*y`
    /// (fractional multiply-accumulate).
    Mac,
    /// `_Accum __builtin_msub(_Accum acc, _Fract x, _Fract y)`: `acc - x*y`.
    Msub,
    /// `_Fract __builtin_acc_sat_fract(_Accum)`: saturate to the `_Fract`
    /// range and take bits 63..32.
    AccSatFract,
    /// `_Fract __builtin_mul_fract_rnd(_Fract, _Fract)`: rounding fractional multiply.
    MulFractRnd,
    /// `void __builtin_va_start(va_list ap, last)`: `ap` an lvalue of type
    /// `va_list`, `last` the last named parameter (kept as an argument).
    VaStart,
    /// `T __builtin_va_arg(va_list ap, T)`: the type operand is in
    /// [`crate::ast::ExprKind::Builtin`]'s third field; `ap` is an lvalue.
    VaArg,
    /// `void __builtin_va_end(va_list ap)` (`ap` an lvalue).
    VaEnd,
    /// `void __builtin_va_copy(va_list dest, va_list src)` (`dest` an lvalue).
    VaCopy,
}

/// Parameter kinds for table-driven checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Param {
    /// Converted as if by assignment to `int`.
    Int,
    /// Converted to `unsigned int`.
    UInt,
    /// Converted to `long`.
    Long,
    /// Converted to `float`.
    Float,
    /// Converted to `__f40`.
    F40,
    /// Converted to `_Fract`.
    Fract,
    /// Converted to `_Accum`.
    Accum,
    /// Integer constant expression, converted to `int`.
    ConstInt,
    /// An object pointer (any pointee).
    ObjPtr,
    /// An lvalue of type `va_list` (kept as lvalue).
    VaListLvalue,
    /// An rvalue of type `va_list`.
    VaList,
    /// Any expression (kept as rvalue, unconverted).
    Any,
}

/// Result kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ret {
    /// `void`.
    Void,
    /// `int`.
    Int,
    /// `unsigned int`.
    UInt,
    /// `long`.
    Long,
    /// `float`.
    Float,
    /// `__f40`.
    F40,
    /// `_Fract`.
    Fract,
    /// `_Accum`.
    Accum,
    /// The type of the first argument.
    Arg0,
    /// The type operand (`__builtin_va_arg`).
    TypeArg,
}

/// One builtin's signature.
#[derive(Clone, Copy, Debug)]
pub struct BuiltinDef {
    /// Spelling.
    pub name: &'static str,
    /// Id.
    pub id: Builtin,
    /// Result.
    pub ret: Ret,
    /// Parameters.
    pub params: &'static [Param],
}

use Param as P;

/// All builtins.
pub const BUILTINS: &[BuiltinDef] = &[
    BuiltinDef {
        name: "__builtin_abs",
        id: Builtin::Abs,
        ret: Ret::Int,
        params: &[P::Int],
    },
    BuiltinDef {
        name: "__builtin_fabsf",
        id: Builtin::Fabsf,
        ret: Ret::Float,
        params: &[P::Float],
    },
    BuiltinDef {
        name: "__builtin_sqrtf",
        id: Builtin::Sqrtf,
        ret: Ret::Float,
        params: &[P::Float],
    },
    BuiltinDef {
        name: "__builtin_sqrtf40",
        id: Builtin::Sqrtf40,
        ret: Ret::F40,
        params: &[P::F40],
    },
    BuiltinDef {
        name: "__builtin_fabsf40",
        id: Builtin::Fabsf40,
        ret: Ret::F40,
        params: &[P::F40],
    },
    BuiltinDef {
        name: "__builtin_min",
        id: Builtin::Min,
        ret: Ret::Int,
        params: &[P::Int, P::Int],
    },
    BuiltinDef {
        name: "__builtin_max",
        id: Builtin::Max,
        ret: Ret::Int,
        params: &[P::Int, P::Int],
    },
    BuiltinDef {
        name: "__builtin_fmin",
        id: Builtin::Fmin,
        ret: Ret::Float,
        params: &[P::Float, P::Float],
    },
    BuiltinDef {
        name: "__builtin_fmax",
        id: Builtin::Fmax,
        ret: Ret::Float,
        params: &[P::Float, P::Float],
    },
    BuiltinDef {
        name: "__builtin_copysignf",
        id: Builtin::Copysignf,
        ret: Ret::Float,
        params: &[P::Float, P::Float],
    },
    BuiltinDef {
        name: "__builtin_fdiv_fast",
        id: Builtin::FdivFast,
        ret: Ret::Float,
        params: &[P::Float, P::Float],
    },
    BuiltinDef {
        name: "__builtin_scalbnf",
        id: Builtin::Scalbnf,
        ret: Ret::Float,
        params: &[P::Float, P::Int],
    },
    BuiltinDef {
        name: "__builtin_sat_add",
        id: Builtin::SatAdd,
        ret: Ret::Int,
        params: &[P::Int, P::Int],
    },
    BuiltinDef {
        name: "__builtin_expect",
        id: Builtin::Expect,
        ret: Ret::Long,
        params: &[P::Long, P::Long],
    },
    BuiltinDef {
        name: "__builtin_unreachable",
        id: Builtin::Unreachable,
        ret: Ret::Void,
        params: &[],
    },
    BuiltinDef {
        name: "__builtin_idle",
        id: Builtin::Idle,
        ret: Ret::Void,
        params: &[],
    },
    BuiltinDef {
        name: "__builtin_nop",
        id: Builtin::Nop,
        ret: Ret::Void,
        params: &[],
    },
    BuiltinDef {
        name: "__builtin_sysreg_read",
        id: Builtin::SysregRead,
        ret: Ret::UInt,
        params: &[P::ConstInt],
    },
    BuiltinDef {
        name: "__builtin_sysreg_write",
        id: Builtin::SysregWrite,
        ret: Ret::Void,
        params: &[P::ConstInt, P::UInt],
    },
    BuiltinDef {
        name: "__builtin_sysreg_bit_set",
        id: Builtin::SysregBitSet,
        ret: Ret::Void,
        params: &[P::ConstInt, P::UInt],
    },
    BuiltinDef {
        name: "__builtin_sysreg_bit_clr",
        id: Builtin::SysregBitClr,
        ret: Ret::Void,
        params: &[P::ConstInt, P::UInt],
    },
    BuiltinDef {
        name: "__builtin_sysreg_bit_tgl",
        id: Builtin::SysregBitTgl,
        ret: Ret::Void,
        params: &[P::ConstInt, P::UInt],
    },
    BuiltinDef {
        name: "__builtin_circindex",
        id: Builtin::CircIndex,
        ret: Ret::Int,
        params: &[P::Int, P::Int, P::UInt],
    },
    BuiltinDef {
        name: "__builtin_circptr",
        id: Builtin::CircPtr,
        ret: Ret::Arg0,
        params: &[P::ObjPtr, P::Int, P::ObjPtr, P::UInt],
    },
    BuiltinDef {
        name: "__builtin_mac",
        id: Builtin::Mac,
        ret: Ret::Accum,
        params: &[P::Accum, P::Fract, P::Fract],
    },
    BuiltinDef {
        name: "__builtin_msub",
        id: Builtin::Msub,
        ret: Ret::Accum,
        params: &[P::Accum, P::Fract, P::Fract],
    },
    BuiltinDef {
        name: "__builtin_acc_sat_fract",
        id: Builtin::AccSatFract,
        ret: Ret::Fract,
        params: &[P::Accum],
    },
    BuiltinDef {
        name: "__builtin_mul_fract_rnd",
        id: Builtin::MulFractRnd,
        ret: Ret::Fract,
        params: &[P::Fract, P::Fract],
    },
    BuiltinDef {
        name: "__builtin_va_start",
        id: Builtin::VaStart,
        ret: Ret::Void,
        params: &[P::VaListLvalue, P::Any],
    },
    BuiltinDef {
        name: "__builtin_va_arg",
        id: Builtin::VaArg,
        ret: Ret::TypeArg,
        params: &[P::VaListLvalue],
    },
    BuiltinDef {
        name: "__builtin_va_end",
        id: Builtin::VaEnd,
        ret: Ret::Void,
        params: &[P::VaListLvalue],
    },
    BuiltinDef {
        name: "__builtin_va_copy",
        id: Builtin::VaCopy,
        ret: Ret::Void,
        params: &[P::VaListLvalue, P::VaList],
    },
];

// TRLC-LINKS: REQ-TC-051
/// Looks up a builtin by name.
pub fn lookup(name: &str) -> Option<&'static BuiltinDef> {
    BUILTINS.iter().find(|b| b.name == name)
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-051
    #[test]
    fn every_builtin_has_a_row() {
        let all = [
            Builtin::Abs,
            Builtin::Fabsf,
            Builtin::Min,
            Builtin::Max,
            Builtin::Fmin,
            Builtin::Fmax,
            Builtin::Copysignf,
            Builtin::FdivFast,
            Builtin::Scalbnf,
            Builtin::SatAdd,
            Builtin::Expect,
            Builtin::Unreachable,
            Builtin::Idle,
            Builtin::Nop,
            Builtin::SysregRead,
            Builtin::SysregWrite,
            Builtin::SysregBitSet,
            Builtin::SysregBitClr,
            Builtin::SysregBitTgl,
            Builtin::CircIndex,
            Builtin::CircPtr,
            Builtin::Mac,
            Builtin::Msub,
            Builtin::AccSatFract,
            Builtin::MulFractRnd,
            Builtin::VaStart,
            Builtin::VaArg,
            Builtin::VaEnd,
            Builtin::VaCopy,
            Builtin::Sqrtf,
            Builtin::Sqrtf40,
            Builtin::Fabsf40,
        ];
        for b in all {
            assert_eq!(BUILTINS.iter().filter(|d| d.id == b).count(), 1, "{b:?}");
        }
        assert_eq!(BUILTINS.len(), all.len());
    }
}
