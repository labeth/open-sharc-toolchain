// Test source (GPL-3.0-or-later, this repository) for the lane groups of the SIR backend
// (tools/faust-sir/README.md, Lanes): plain Faust, no library functions.
declare name "lanes_stereo";
// One channel strip run on L and R alike: a one-pole smoother, a feedback comb on a delay line
// long enough for a ring buffer, and a second smoother. The two channels are lanes.
g = hslider("smooth", 0.6, 0, 0.95, 0.01);
q = hslider("feedback", 0.3, 0, 0.9, 0.01);
onepole = *(1 - g) : + ~ *(g);
comb = + ~ (@(40) : *(q));
chan = onepole : comb : onepole;
process = par(i, 2, chan);
