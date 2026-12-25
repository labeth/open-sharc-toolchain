// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
//! `libsharc-rt`: the run-time library for code compiled by `sharc-cc`, written in C and
//! SHARC assembly for our own toolchain (docs/abi.md).
//!
//! * [`CRT0_S`]: reset entry `_start`, interrupt vector table (section `.ivt`), interrupt
//!   dispatcher.
//! * [`RT_C`]: helper routines the backend calls (32/64-bit division, 64-bit shifts and
//!   compares, float division and square root, conversions), the memory functions and
//!   `sharc_install_isr`. [`RT40_C`]: the 40-bit float helpers. [`STRING_C`]: the string
//!   functions.
//! * [`SOFTDOUBLE_C`]: IEEE binary64 helpers for `-fdouble64` (`__sharc_d*`).
//! * [`DSP_C`]: DSP kernels (FIR, biquad IIR, FFT).
//! * [`ACCEL_C`], [`ACCEL_H`]: polling drivers for the ADSP-2146x FIR, IIR and FFT
//!   accelerators (built with a register header `adsp2146x.h` on the include path).
//!
//! * [`CRT0_PLUS_S`], [`SEC_PLUS_C`], [`DP_PLUS_S`]: the SHARC+ (ADSP-2156x) start-up code, SEC
//!   dispatch and native double helpers, used instead of `crt0.s` with `-mcpu=adsp-2156x`.
//!
//! * [`LIBM`]: the `<math.h>` functions, one family per source (docs/libm.md), linked as
//!   lazy members so a program pulls in only the families it calls; [`LIBM_H`] is their
//!   internal helper header. [`LIBM_F40`]: the 40-bit functions (`-fdouble=40`), with
//!   [`LIBM_F40_CORE_H`].
//!
//! * [`LIBC`]: formatted output and number conversion (`snprintf`, `printf`, `puts`, `strtof`,
//!   `strtod`, `strtol`, the shortest round-trip decimal; docs/stdio.md), lazy link members
//!   too; [`LIBC_H`] is their internal header.
//!
//! The sources are embedded so the driver can build them without a file-system layout.

/// Start-up code and interrupt dispatch (assembly). The vectors push the status stack, so the
/// dispatcher pops it.
pub const CRT0_S: &str = concat!(
    include_str!("crt0.s"),
    include_str!("dispatch.s"),
    "    POP STS;\n    RTI;\n"
);
/// Start-up code of a program with native 40-bit objects, for both processors (assembly): a
/// lazy link member the linker pulls into such a program (sharc_ld IMDW_INIT).
pub const IMDW_S: &str = include_str!("imdw.s");
/// Compiler helper routines and the memory functions (C).
pub const RT_C: &str = include_str!("rt.c");
/// The compiler's helper routines for 40-bit floats (C); they call those of [`RT_C`].
pub const RT40_C: &str = include_str!("rt40.c");
/// The string functions (C).
pub const STRING_C: &str = include_str!("string.c");
/// Soft double (IEEE binary64) helper routines (C).
pub const SOFTDOUBLE_C: &str = include_str!("softdouble.c");
/// DSP kernels: FIR (fract), biquad cascade (float), radix-2 FFT (float).
pub const DSP_C: &str = include_str!("dsp.c");
/// Drivers for the FIR/IIR/FFT hardware accelerators (C; needs `adsp2146x.h` and `accel.h`).
pub const ACCEL_C: &str = include_str!("accel.c");
/// Public API of the accelerator drivers.
pub const ACCEL_H: &str = include_str!("accel.h");

/// SHARC+ (-mcpu=adsp-2156x) start-up code, vector table and dispatcher (assembly).
/// `RTI` pops the status stack (PRM 4-74).
pub const CRT0_PLUS_S: &str = concat!(
    include_str!("sharcplus/crt0.s"),
    include_str!("dispatch.s"),
    "    RTI;\n"
);
/// SHARC+ System Event Controller dispatch (C).
pub const SEC_PLUS_C: &str = include_str!("sharcplus/sec.c");
/// SHARC+ native binary64 helpers that replace their softdouble.c versions (assembly).
pub const DP_PLUS_S: &str = include_str!("sharcplus/dp.s");

/// Internal helper header of the libm sources (spliced in for `#include "libm.h"`).
pub const LIBM_H: &str = include_str!("libm/libm.h");
/// Internal helper header of the 40-bit libm sources (`f40_*.c`; spliced in for
/// `#include "f40_core.h"`).
pub const LIBM_F40_CORE_H: &str = include_str!("libm/f40_core.h");
/// The libm sources: (file name, C source). Each one becomes one lazy link member.
pub const LIBM: &[(&str, &str)] = &[
    ("fabsf.c", include_str!("libm/fabsf.c")),
    ("fround.c", include_str!("libm/fround.c")),
    ("fexp.c", include_str!("libm/fexp.c")),
    ("fmodf.c", include_str!("libm/fmodf.c")),
    ("fminmax.c", include_str!("libm/fminmax.c")),
    ("nextafterf.c", include_str!("libm/nextafterf.c")),
    ("sqrtf.c", include_str!("libm/sqrtf.c")),
    ("exp.c", include_str!("libm/exp.c")),
    ("log.c", include_str!("libm/log.c")),
    ("trig.c", include_str!("libm/trig.c")),
    ("atan.c", include_str!("libm/atan.c")),
    ("hyp.c", include_str!("libm/hyp.c")),
    ("invhyp.c", include_str!("libm/invhyp.c")),
    ("pow.c", include_str!("libm/pow.c")),
];
/// The 40-bit libm sources (the `__sharc_<name>40` functions `<math.h>` names under
/// `-fdouble=40`; docs/libm.md): (file name, C source), lazy link members like [`LIBM`]. A
/// list of its own because the C is written over `__f40`, which only sharc-cc compiles: the
/// float sources of [`LIBM`] are also built with the host's C compiler by the tests.
pub const LIBM_F40: &[(&str, &str)] = &[
    // the exact functions and the inverse trigonometry
    ("f40_round.c", include_str!("libm/f40_round.c")),
    ("f40_fexp.c", include_str!("libm/f40_fexp.c")),
    ("f40_minmax.c", include_str!("libm/f40_minmax.c")),
    ("f40_fmod.c", include_str!("libm/f40_fmod.c")),
    ("f40_atan.c", include_str!("libm/f40_atan.c")),
    ("f40_exp.c", include_str!("libm/f40_exp.c")),
    ("f40_log.c", include_str!("libm/f40_log.c")),
    ("f40_trig.c", include_str!("libm/f40_trig.c")),
    ("f40_pow.c", include_str!("libm/f40_pow.c")),
    ("f40_root.c", include_str!("libm/f40_root.c")),
    ("f40_hyp.c", include_str!("libm/f40_hyp.c")),
    ("f40_invhyp.c", include_str!("libm/f40_invhyp.c")),
];

// TRLC-LINKS: REQ-TC-1487
/// Whether a 40-bit libm member defines the link symbol (`___sharc_<name>40`): its C name
/// opens a line of a [`LIBM_F40`] source that starts in the first column, as every definition
/// there does. Other `*40` names (the division and square root helpers, the conversions of
/// the C library) are not the members' and give false.
pub fn libm_f40_defines(symbol: &str) -> bool {
    let Some(c_name) = symbol.strip_prefix('_') else {
        return false;
    };
    if !(c_name.starts_with("__sharc_") && c_name.ends_with("40")) {
        return false;
    }
    let head = format!("{c_name}(");
    let starts_a_definition =
        |l: &str| !l.starts_with([' ', '\t', '/', '*', '#']) && l.contains(&head);
    LIBM_F40
        .iter()
        .flat_map(|(_, src)| src.lines())
        .any(starts_a_definition)
}

// TRLC-LINKS: REQ-TC-062
/// A libm source with its `#include "libm.h"` line replaced by [`LIBM_H`] and its
/// `#include "f40_core.h"` line by [`LIBM_F40_CORE_H`] (the sources are embedded, so there is
/// no include directory to find them in).
pub fn libm_source(src: &str) -> String {
    src.replace("#include \"libm.h\"", LIBM_H)
        .replace("#include \"f40_core.h\"", LIBM_F40_CORE_H)
}

/// Internal header of the stdio and conversion sources (spliced in for `#include "libc.h"`).
pub const LIBC_H: &str = include_str!("libc/libc.h");
/// The stdio and number conversion sources (docs/stdio.md): (file name, C source), each one
/// lazy link member. The `float` and `__f40` interfaces are in members of their own, so the
/// rest also builds with the host cc (tests/conv_host.rs).
pub const LIBC: &[(&str, &str)] = &[
    ("fpbits.c", include_str!("libc/fpbits.c")),
    ("fpdec.c", include_str!("libc/fpdec.c")),
    ("fpfmt.c", include_str!("libc/fpfmt.c")),
    ("fpscan.c", include_str!("libc/fpscan.c")),
    ("shortest.c", include_str!("libc/shortest.c")),
    ("put.c", include_str!("libc/put.c")),
    ("vformat.c", include_str!("libc/vformat.c")),
    ("fpprintf.c", include_str!("libc/fpprintf.c")),
    ("iprintf.c", include_str!("libc/iprintf.c")),
    ("printf.c", include_str!("libc/printf.c")),
    ("printf40.c", include_str!("libc/printf40.c")),
    ("printf_ld40.c", include_str!("libc/printf_ld40.c")),
    ("puts.c", include_str!("libc/puts.c")),
    ("putchar_hook.c", include_str!("libc/putchar_hook.c")),
    ("strtof.c", include_str!("libc/strtof.c")),
    ("strtof40.c", include_str!("libc/strtof40.c")),
    ("ftoa.c", include_str!("libc/ftoa.c")),
    ("strtol.c", include_str!("libc/strtol.c")),
];

/// The members of [`LIBC`] that use only integer operations (no `float` or `__f40`
/// interface): the conversion core the host tests build with the system cc.
pub const LIBC_HOST: &[&str] = &[
    "fpbits.c",
    "fpdec.c",
    "fpfmt.c",
    "fpscan.c",
    "shortest.c",
    "put.c",
    "vformat.c",
    "fpprintf.c",
    "iprintf.c",
];

// TRLC-LINKS: REQ-TC-1497
/// A [`LIBC`] source with its `#include "libc.h"` line replaced by [`LIBC_H`].
pub fn libc_source(src: &str) -> String {
    src.replace("#include \"libc.h\"", LIBC_H)
}
