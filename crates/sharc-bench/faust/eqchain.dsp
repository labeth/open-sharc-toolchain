// Benchmark source (GPL-3.0-or-later, this repository): an EQ and filter chain from faustlibraries
// (filters.lib, vaeffects.lib: MIT-style STK-4.3 licence): resonant high-pass, two peaking bands,
// a fourth-order low-pass and a Moog-style ladder (moog_vcf_2b), 1 in, 1 out.
import("stdfaust.lib");
process = fi.resonhp(80, 0.707, 1) : fi.peak_eq(4, 400, 200) : fi.peak_eq(-3, 2500, 800)
        : fi.lowpass(4, 9000) : ve.moog_vcf_2b(0.5, 1200);
