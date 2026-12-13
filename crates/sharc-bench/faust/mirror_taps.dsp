// Test source (GPL-3.0-or-later, this repository) for the mirrored delay lines of the SIR backend
// (tools/faust-sir guard words, sir ring::delay_taps): plain Faust, no library functions.
declare name "mirror_taps";
// A delay line read by a group of four adjacent modulated taps (as a cubic interpolation reads
// them) and a pair of adjacent fixed taps: the line gets guard words, the taps one anchor each.
rate = hslider("rate", 0.7, 0.1, 5, 0.01);
depth = hslider("depth", 40, 0, 100, 1);
phase = (+(rate / 48000) : \(p).(p - floor(p))) ~ _;
d = int(110 + depth * sin(6.2831853 * phase));
taps(x) = 0.1 * x@d + 0.2 * x@(d + 1) + 0.3 * x@(d + 2) + 0.4 * x@(d + 3) + 0.5 * x@60 - 0.25 * x@61;
process = taps;
