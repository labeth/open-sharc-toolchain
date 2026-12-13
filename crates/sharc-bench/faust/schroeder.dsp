// Benchmark source (GPL-3.0-or-later, this repository): a Schroeder reverberator written here from its
// published structure (M. R. Schroeder, "Natural sounding artificial reverberation", JAES
// 10(3) 1962): four parallel feedback combs (mutually prime delays, 30-45 ms) summed into
// two series allpasses. Primitives from faustlibraries only: delays.lib de.delay (LGPL with
// the Faust exception) and filters.lib fi.allpass_comb (MIT-style STK-4.3). 1 in, 1 out.
import("stdfaust.lib");
comb(d, g) = + ~ (de.delay(2048, d - 1) * g);
process = _ <: (comb(1557, 0.84), comb(1617, 0.83), comb(1491, 0.85), comb(1422, 0.86)) :> *(0.25)
        : fi.allpass_comb(512, 225, -0.7) : fi.allpass_comb(512, 341, -0.7);
