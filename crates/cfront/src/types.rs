// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! C types under the target model (CHAR_BIT = 32, word addressed).
//!
//! Sizes are in 32-bit words (`sizeof` units). Every type has alignment 1.

use std::sync::Arc;

/// Index into [`crate::ast::TranslationUnit::records`].
pub type RecordId = u32;
/// Index into [`crate::ast::TranslationUnit::enums`].
pub type EnumId = u32;

/// Address space of an object (SHARC extension `__pm` / `__dm`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum AddrSpace {
    /// No address-space qualifier (data memory by default).
    #[default]
    Default,
    /// `__pm`: program-memory data.
    Pm,
    /// `__dm`: data memory, explicitly.
    Dm,
    /// `__dm40`: a native 40-bit object in data memory (one 48-bit memory word an element,
    /// in a block with 40-bit data-register accesses; docs/abi.md).
    Dm40,
    /// `__pm40`: the same, addressed through DAG2.
    Pm40,
}

impl AddrSpace {
    // TRLC-LINKS: REQ-TC-1526
    /// `__dm40` or `__pm40`.
    pub fn native40(self) -> bool {
        matches!(self, AddrSpace::Dm40 | AddrSpace::Pm40)
    }
    // TRLC-LINKS: REQ-TC-1526
    /// Addressed through DAG2 and the PM bus.
    pub fn is_pm(self) -> bool {
        matches!(self, AddrSpace::Pm | AddrSpace::Pm40)
    }
}

/// Type qualifiers (6.7.3) plus the address space.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Quals {
    /// `const`.
    pub is_const: bool,
    /// `volatile`.
    pub is_volatile: bool,
    /// `restrict` (pointers only).
    pub is_restrict: bool,
    /// `_Atomic` used as a qualifier (accepted, no atomic semantics).
    pub is_atomic: bool,
    /// Address space.
    pub space: AddrSpace,
}

impl Quals {
    /// No qualifiers.
    pub const NONE: Quals = Quals {
        is_const: false,
        is_volatile: false,
        is_restrict: false,
        is_atomic: false,
        space: AddrSpace::Default,
    };
    // TRLC-LINKS: REQ-TC-051
    /// Union of two qualifier sets (the address space of `o` wins if set).
    pub fn union(self, o: Quals) -> Quals {
        Quals {
            is_const: self.is_const || o.is_const,
            is_volatile: self.is_volatile || o.is_volatile,
            is_restrict: self.is_restrict || o.is_restrict,
            is_atomic: self.is_atomic || o.is_atomic,
            space: if o.space != AddrSpace::Default {
                o.space
            } else {
                self.space
            },
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// `self` has all qualifiers of `o` (const/volatile/restrict).
    pub fn contains(self, o: Quals) -> bool {
        let has = |mine: bool, theirs: bool| mine || !theirs;
        [
            has(self.is_const, o.is_const),
            has(self.is_volatile, o.is_volatile),
            has(self.is_restrict, o.is_restrict),
        ]
        .iter()
        .all(|&b| b)
    }
    // TRLC-LINKS: REQ-TC-051
    /// True if no qualifier is set.
    pub fn is_empty(self) -> bool {
        self == Quals::NONE
    }
}

/// Integer types (6.2.5). All are 32 bits except `long long`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum IntKind {
    /// `_Bool` (one word, values 0/1).
    Bool,
    /// Plain `char` (signed, 32 bits).
    Char,
    /// `signed char` (32 bits).
    SChar,
    /// `unsigned char` (32 bits).
    UChar,
    /// `short` (32 bits).
    Short,
    /// `unsigned short` (32 bits).
    UShort,
    /// `int` (32 bits).
    Int,
    /// `unsigned int` (32 bits).
    UInt,
    /// `long` (32 bits).
    Long,
    /// `unsigned long` (32 bits).
    ULong,
    /// `long long` (64 bits, two words).
    LongLong,
    /// `unsigned long long` (64 bits, two words).
    ULongLong,
}

impl IntKind {
    // TRLC-LINKS: REQ-TC-051
    /// Signedness (plain char is signed on this target).
    pub fn is_signed(self) -> bool {
        matches!(
            self,
            IntKind::Char
                | IntKind::SChar
                | IntKind::Short
                | IntKind::Int
                | IntKind::Long
                | IntKind::LongLong
        )
    }
    // TRLC-LINKS: REQ-TC-051
    /// Integer conversion rank (6.3.1.1).
    pub fn rank(self) -> u8 {
        match self {
            IntKind::Bool => 0,
            IntKind::Char | IntKind::SChar | IntKind::UChar => 1,
            IntKind::Short | IntKind::UShort => 2,
            IntKind::Int | IntKind::UInt => 3,
            IntKind::Long | IntKind::ULong => 4,
            IntKind::LongLong | IntKind::ULongLong => 5,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Width in bits (value bits plus sign; `_Bool` is 1).
    pub fn bits(self) -> u32 {
        match self {
            IntKind::Bool => 1,
            IntKind::LongLong | IntKind::ULongLong => 64,
            _ => 32,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Storage size in words.
    pub fn words(self) -> u64 {
        if self.bits() == 64 {
            2
        } else {
            1
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// The unsigned type of the same rank.
    pub fn to_unsigned(self) -> IntKind {
        match self {
            IntKind::Char | IntKind::SChar => IntKind::UChar,
            IntKind::Short => IntKind::UShort,
            IntKind::Int => IntKind::UInt,
            IntKind::Long => IntKind::ULong,
            IntKind::LongLong => IntKind::ULongLong,
            k => k,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Minimum value.
    pub fn min(self) -> i128 {
        if self.is_signed() {
            -(1i128 << (self.bits() - 1))
        } else {
            0
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Maximum value.
    pub fn max(self) -> i128 {
        if self.is_signed() {
            (1i128 << (self.bits() - 1)) - 1
        } else {
            (1i128 << self.bits()) - 1
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// C spelling.
    pub fn name(self) -> &'static str {
        // Indexed by the declaration order of the variants.
        const NAMES: [&str; 12] = [
            "_Bool",
            "char",
            "signed char",
            "unsigned char",
            "short",
            "unsigned short",
            "int",
            "unsigned int",
            "long",
            "unsigned long",
            "long long",
            "unsigned long long",
        ];
        NAMES[self as usize]
    }
}

/// Real floating types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FloatKind {
    /// `float`: IEEE single.
    Float,
    /// `double`: IEEE single by default, IEEE double with `double64`.
    Double,
    /// `long double`: same representation as `double` (or `__f40` with
    /// [`crate::ast::Target::long_double40`]).
    LongDouble,
    /// `__f40`: the SHARC 40-bit extended float (sign, 8-bit exponent, 31-bit fraction,
    /// PGR 3-37), two words in memory (bits 7-0 in the top byte of the first, then bits 39-8).
    Ext40,
}

/// The format of C `double` or `long double` (`-fdouble=N`, `-flong-double=N`), ordered by
/// the values it holds: every value of a format is a value of the formats after it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FloatFormat {
    /// IEEE single, the same as `float` (the default).
    #[default]
    F32,
    /// The SHARC 40-bit extended float (`__f40`).
    F40,
    /// IEEE double, in software (SHARC+: in hardware).
    F64,
}

impl FloatFormat {
    // TRLC-LINKS: REQ-TC-1460
    /// Bits of the representation: 32, 40 or 64 (the `N` of `-fdouble=N`).
    pub fn bits(self) -> u32 {
        match self {
            FloatFormat::F32 => 32,
            FloatFormat::F40 => 40,
            FloatFormat::F64 => 64,
        }
    }

    // TRLC-LINKS: REQ-TC-1460
    /// The format of `bits` (32, 40 or 64).
    pub fn from_bits(bits: u32) -> Option<FloatFormat> {
        match bits {
            32 => Some(FloatFormat::F32),
            40 => Some(FloatFormat::F40),
            64 => Some(FloatFormat::F64),
            _ => None,
        }
    }
}

/// Size variant of a fixed-point type (`short`, plain, `long`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FixedSize {
    /// `short _Fract` / `short _Accum`.
    Short,
    /// Plain.
    Normal,
    /// `long _Fract` / `long _Accum`.
    Long,
}

/// A TR 18037 fixed-point type. On this target every `_Fract` is one word
/// (signed 1.31, unsigned 0.32); every `_Accum` is three words
/// (signed s16.63, unsigned 16.63; the 80-bit multiplier result register, whose sign bit is a
/// padding bit of the unsigned types, TR 18037 6.2.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FixedKind {
    /// `_Accum` rather than `_Fract`.
    pub accum: bool,
    /// Size keyword.
    pub size: FixedSize,
    /// `unsigned`.
    pub unsigned: bool,
    /// `_Sat` (saturating).
    pub sat: bool,
}

impl FixedKind {
    // TRLC-LINKS: REQ-TC-051
    /// Number of fractional bits.
    pub fn fbits(self) -> u32 {
        match (self.accum, self.unsigned) {
            (false, false) => 31,
            (false, true) => 32,
            (true, _) => 63,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Number of integral bits (excluding the sign).
    pub fn ibits(self) -> u32 {
        if self.accum {
            16
        } else {
            0
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Total storage bits (32 or 80).
    pub fn bits(self) -> u32 {
        if self.accum {
            80
        } else {
            32
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Size in words.
    pub fn words(self) -> u64 {
        if self.accum {
            3
        } else {
            1
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Rank used for the simplified TR 18037 conversion rules
    /// (accum above fract, then by size).
    pub fn rank(self) -> u8 {
        (self.accum as u8) * 4 + self.size as u8
    }
    // TRLC-LINKS: REQ-TC-051
    /// Smallest representable value as raw bits.
    pub fn min_bits(self) -> i128 {
        if self.unsigned {
            0
        } else {
            -(1i128 << (self.ibits() + self.fbits()))
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Largest representable value as raw bits.
    pub fn max_bits(self) -> i128 {
        (1i128 << (self.ibits() + self.fbits())) - 1
    }
    // TRLC-LINKS: REQ-TC-051
    /// Converts a real value to raw bits, rounding to nearest and saturating.
    pub fn from_f64(self, v: f64) -> i128 {
        let scaled = v * 2f64.powi(self.fbits() as i32);
        let r = scaled.round();
        if r.is_nan() {
            return 0;
        }
        if r >= self.max_bits() as f64 {
            self.max_bits()
        } else if r <= self.min_bits() as f64 {
            self.min_bits()
        } else {
            r as i128
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Converts raw bits to a real value.
    pub fn to_f64(self, bits: i128) -> f64 {
        bits as f64 / 2f64.powi(self.fbits() as i32)
    }
    // TRLC-LINKS: REQ-TC-051
    /// C spelling.
    pub fn name(self) -> String {
        let mut s = String::new();
        if self.sat {
            s.push_str("_Sat ");
        }
        if self.unsigned {
            s.push_str("unsigned ");
        }
        match self.size {
            FixedSize::Short => s.push_str("short "),
            FixedSize::Long => s.push_str("long "),
            FixedSize::Normal => {}
        }
        s.push_str(if self.accum { "_Accum" } else { "_Fract" });
        s
    }
}

/// A function type.
#[derive(Clone, Debug, PartialEq)]
pub struct FuncType {
    /// Return type.
    pub ret: Type,
    /// Parameter types after adjustment (arrays and functions become
    /// pointers, top-level qualifiers removed). Empty for `()` without prototype.
    pub params: Vec<Type>,
    /// Ends with `, ...`.
    pub variadic: bool,
    /// Declared with a prototype (`(void)` or a parameter type list).
    pub prototype: bool,
}

/// The shape of a type.
#[derive(Clone, Debug, PartialEq)]
pub enum TypeKind {
    /// `void`.
    Void,
    /// An integer type (enumerated types are represented by their
    /// compatible integer type, see [`crate::ast::EnumDef`]).
    Int(IntKind),
    /// A real floating type.
    Float(FloatKind),
    /// A fixed-point type.
    Fixed(FixedKind),
    /// Pointer to the given (possibly qualified) type.
    Pointer(Box<Type>),
    /// Array of `elem`, with `len` elements if known.
    Array(Box<Type>, Option<u64>),
    /// Function type.
    Function(Arc<FuncType>),
    /// Structure or union, by id.
    Record(RecordId),
    /// `__builtin_va_list` (one word; the lowering decides its contents).
    VaList,
}

/// A qualified type.
#[derive(Clone, Debug, PartialEq)]
pub struct Type {
    /// Shape.
    pub kind: TypeKind,
    /// Qualifiers of this level.
    pub quals: Quals,
}

impl Type {
    // TRLC-LINKS: REQ-TC-921
    /// The number of pointer, array and function derivations from the type's base type (the
    /// return types of functions followed; REQ-TC-921), and that base type.
    pub fn derivations(&self) -> (usize, &Type) {
        let mut n = 0;
        let mut t = self;
        loop {
            t = match &t.kind {
                TypeKind::Pointer(p) => p,
                TypeKind::Array(e, _) => e,
                TypeKind::Function(f) => &f.ret,
                _ => return (n, t),
            };
            n += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Unqualified type of a kind.
    pub fn new(kind: TypeKind) -> Type {
        Type {
            kind,
            quals: Quals::NONE,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// `void`.
    pub fn void() -> Type {
        Type::new(TypeKind::Void)
    }
    // TRLC-LINKS: REQ-TC-051
    /// An integer type.
    pub fn int(k: IntKind) -> Type {
        Type::new(TypeKind::Int(k))
    }
    // TRLC-LINKS: REQ-TC-051
    /// `int`.
    pub fn int_() -> Type {
        Type::int(IntKind::Int)
    }
    // TRLC-LINKS: REQ-TC-051
    /// `size_t` (unsigned int).
    pub fn size_t() -> Type {
        Type::int(IntKind::UInt)
    }
    // TRLC-LINKS: REQ-TC-051
    /// `ptrdiff_t` (int).
    pub fn ptrdiff_t() -> Type {
        Type::int(IntKind::Int)
    }
    // TRLC-LINKS: REQ-TC-051
    /// A floating type.
    pub fn float(k: FloatKind) -> Type {
        Type::new(TypeKind::Float(k))
    }
    // TRLC-LINKS: REQ-TC-051
    /// Pointer to `t`.
    pub fn ptr(t: Type) -> Type {
        Type::new(TypeKind::Pointer(Box::new(t)))
    }
    // TRLC-LINKS: REQ-TC-051
    /// Array of `t`.
    pub fn array(t: Type, n: Option<u64>) -> Type {
        Type::new(TypeKind::Array(Box::new(t), n))
    }
    // TRLC-LINKS: REQ-TC-051
    /// This type without qualifiers.
    pub fn unqual(&self) -> Type {
        Type {
            kind: self.kind.clone(),
            quals: Quals::NONE,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// This type with extra qualifiers.
    pub fn qualified(&self, q: Quals) -> Type {
        Type {
            kind: self.kind.clone(),
            quals: self.quals.union(q),
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// `void`?
    pub fn is_void(&self) -> bool {
        matches!(self.kind, TypeKind::Void)
    }
    // TRLC-LINKS: REQ-TC-051
    /// Integer type (incl. `_Bool`)?
    pub fn is_integer(&self) -> bool {
        matches!(self.kind, TypeKind::Int(_))
    }
    // TRLC-LINKS: REQ-TC-051
    /// The integer kind, if an integer type.
    pub fn int_kind(&self) -> Option<IntKind> {
        match self.kind {
            TypeKind::Int(k) => Some(k),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// `_Bool`?
    pub fn is_bool(&self) -> bool {
        matches!(self.kind, TypeKind::Int(IntKind::Bool))
    }
    // TRLC-LINKS: REQ-TC-051
    /// Real floating type?
    pub fn is_float(&self) -> bool {
        matches!(self.kind, TypeKind::Float(_))
    }
    // TRLC-LINKS: REQ-TC-051
    /// Fixed-point type?
    pub fn is_fixed(&self) -> bool {
        matches!(self.kind, TypeKind::Fixed(_))
    }
    // TRLC-LINKS: REQ-TC-051
    /// The fixed-point kind, if any.
    pub fn fixed_kind(&self) -> Option<FixedKind> {
        match self.kind {
            TypeKind::Fixed(k) => Some(k),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Arithmetic type (integer, floating or fixed-point)?
    pub fn is_arith(&self) -> bool {
        self.is_integer() || self.is_float() || self.is_fixed()
    }
    // TRLC-LINKS: REQ-TC-051
    /// Pointer?
    pub fn is_pointer(&self) -> bool {
        matches!(self.kind, TypeKind::Pointer(_))
    }
    // TRLC-LINKS: REQ-TC-051
    /// Scalar (arithmetic or pointer)?
    pub fn is_scalar(&self) -> bool {
        self.is_arith() || self.is_pointer()
    }
    // TRLC-LINKS: REQ-TC-051
    /// Array?
    pub fn is_array(&self) -> bool {
        matches!(self.kind, TypeKind::Array(..))
    }
    // TRLC-LINKS: REQ-TC-051
    /// Function?
    pub fn is_function(&self) -> bool {
        matches!(self.kind, TypeKind::Function(_))
    }
    // TRLC-LINKS: REQ-TC-051
    /// Structure or union?
    pub fn is_record(&self) -> bool {
        matches!(self.kind, TypeKind::Record(_))
    }
    // TRLC-LINKS: REQ-TC-051
    /// Pointed-to type of a pointer.
    pub fn pointee(&self) -> Option<&Type> {
        match &self.kind {
            TypeKind::Pointer(t) => Some(t),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Element type of an array.
    pub fn elem(&self) -> Option<&Type> {
        match &self.kind {
            TypeKind::Array(t, _) => Some(t),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Function type, if any.
    pub fn func(&self) -> Option<&Arc<FuncType>> {
        match &self.kind {
            TypeKind::Function(f) => Some(f),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Is this `char`, `signed char` or `unsigned char` (string element types)?
    pub fn is_char_like(&self) -> bool {
        matches!(
            self.kind,
            TypeKind::Int(IntKind::Char | IntKind::SChar | IntKind::UChar)
        )
    }
}

// TRLC-LINKS: REQ-TC-051
/// The SHARC 40-bit extended float (`__f40`, PGR 3-37: sign bit 39, 8-bit biased exponent in
/// bits 38-31, 31-bit fraction) nearest to `v`, ties to even, like the hardware's rounding
/// at the 40-bit boundary: values below the smallest normal become signed zero, values
/// beyond the largest finite one infinity, NaN all ones (PGR 3-38, 11-24).
pub fn f64_to_f40_bits(v: f64) -> u64 {
    if v.is_nan() {
        return 0xFF_FFFF_FFFF;
    }
    let neg = (v.is_sign_negative() as u64) << 39;
    if v.is_infinite() {
        return neg | 0xFF << 31;
    }
    let b = v.abs().to_bits();
    let e64 = ((b >> 52) & 0x7FF) as i32;
    // Zero, and f64 subnormals (far below the range), become signed zero.
    if e64 == 0 {
        return neg;
    }
    // Significand with the hidden bit at bit 52.
    let (sig, e) = round_f40_sig(b & ((1u64 << 52) - 1) | 1u64 << 52, e64 - 1023);
    f40_pack(neg, sig, e)
}

// TRLC-LINKS: REQ-TC-051
/// The 32-bit significand (hidden bit 31) of a 53-bit one with exponent `e`: drop 21 bits,
/// round to nearest even, renormalise on carry out.
fn round_f40_sig(sig53: u64, e: i32) -> (u64, i32) {
    let rest = sig53 & ((1u64 << 21) - 1);
    let sig = sig53 >> 21;
    let half = 1u64 << 20;
    let up = rest > half || (rest == half && sig & 1 == 1);
    let sig = sig + up as u64;
    if sig >> 32 != 0 {
        (sig >> 1, e + 1)
    } else {
        (sig, e)
    }
}

// TRLC-LINKS: REQ-TC-051
/// The 40-bit float of sign bit `neg`, rounded significand `sig` and unbiased exponent `e`:
/// infinity above the range, signed zero below it.
fn f40_pack(neg: u64, sig: u64, e: i32) -> u64 {
    if e > 127 {
        return neg | 0xFF << 31;
    }
    if e < -126 {
        return neg;
    }
    neg | ((e + 127) as u64) << 31 | (sig & 0x7FFF_FFFF)
}

// TRLC-LINKS: REQ-TC-051
/// The value of 40-bit float bits as an `f64` (exact: 32 significant bits).
pub fn f40_bits_to_f64(b: u64) -> f64 {
    let neg = b >> 39 & 1 == 1;
    let e = (b >> 31 & 0xFF) as i32;
    let f = b & 0x7FFF_FFFF;
    let m = match e {
        0 => 0.0,
        255 if f == 0 => f64::INFINITY,
        255 => return f64::NAN,
        _ => (f | 1 << 31) as f64 * 2f64.powi(e - 127 - 31),
    };
    if neg {
        -m
    } else {
        m
    }
}
