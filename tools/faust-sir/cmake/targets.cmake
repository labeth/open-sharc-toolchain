# SPDX-License-Identifier: GPL-3.0-or-later
# Targets of the faust-sir build (tools/faust-sir/build.sh): the faust executable only.
set ( INCLUDE_EXECUTABLE  ON  CACHE STRING  "Include Faust compiler" FORCE )
set ( INCLUDE_STATIC      OFF CACHE STRING  "Include static Faust library" FORCE )
set ( INCLUDE_DYNAMIC     OFF CACHE STRING  "Include dynamic Faust library" FORCE )
set ( INCLUDE_OSC         OFF CACHE STRING  "Include Faust OSC static library" FORCE )
set ( INCLUDE_HTTP        OFF CACHE STRING  "Include Faust HTTPD static library" FORCE )
set ( OSCDYNAMIC          OFF CACHE STRING  "Include Faust OSC dynamic library" FORCE )
set ( HTTPDYNAMIC         OFF CACHE STRING  "Include Faust HTTP dynamic library" FORCE )
set ( INCLUDE_ITP         OFF CACHE STRING  "Include Faust Machine library" FORCE )
set ( ITPDYNAMIC          OFF CACHE STRING  "Include Faust Machine library" FORCE )
set ( INCLUDE_EMCC        OFF CACHE STRING  "Include emcc targets" FORCE )
set ( INCLUDE_WASM_GLUE   OFF CACHE STRING  "Include wasm glue targets" FORCE )
