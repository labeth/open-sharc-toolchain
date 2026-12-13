// Benchmark source (GPL-3.0-or-later, this repository): a plucked-string waveguide written here from
// the Karplus-Strong / single-delay-loop structure (J. O. Smith, Physical Audio Signal
// Processing, 2010) with faustlibraries primitives only (delays.lib de.fdelay: LGPL with
// the Faust exception; filters.lib fi.lowpass: MIT-style STK-4.3): the input excites a
// loop of a fractional delay, a one-pole loss filter and a loss gain. 1 in, 1 out.
import("stdfaust.lib");
f0 = 110.0;
n = 48000.0 / f0;
process = + ~ (de.fdelay(1024, n - 1.0) : fi.lowpass(1, 4000) : *(0.995));
