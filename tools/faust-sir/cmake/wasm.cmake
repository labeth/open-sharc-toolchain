# SPDX-License-Identifier: GPL-3.0-or-later
# The WebAssembly build (tools/faust-sir/build-wasm.sh), after backends.cmake and targets.cmake:
# a static library with the SIR, C and WebAssembly backends, which the script links.
set ( SIR_BACKEND  STATIC CACHE STRING "Include SIR backend" FORCE )
set ( C_BACKEND    STATIC CACHE STRING "Include C backend" FORCE )
set ( WASM_BACKEND STATIC CACHE STRING "Include WASM backend" FORCE )
set ( FIR_BACKEND  OFF CACHE STRING "Include FIR backend" FORCE )
set ( INCLUDE_EXECUTABLE  OFF CACHE STRING  "Include Faust compiler" FORCE )
set ( INCLUDE_STATIC      ON  CACHE STRING  "Include static Faust library" FORCE )
