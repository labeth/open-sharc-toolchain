// Test source (GPL-3.0-or-later, this repository) for the lane pairs of the SIR backend
// (tools/faust-sir/README.md, Lanes): plain Faust, no library functions.
declare name "lanes_svf";
// Four cascades of two state-variable filters (Zavalishin, "The Art of VA Filter Design",
// 2012) on one input, summed: bands that differ only in their constants run in PEx/PEy.
SR = fconstant(int fSamplingFreq, <math.h>);
PI = 3.14159265;
svf(g, k) = loop ~ (_, _) : !, !, _
with {
  loop(ic1, ic2, x) = 2 * v1 - ic1, 2 * v2 - ic2, v1
  with {
    a1 = 1 / (1 + g * (g + k)); a2 = g * a1; a3 = g * a2;
    v3 = x - ic2; v1 = a1 * ic1 + a2 * v3; v2 = ic2 + a2 * ic1 + a3 * v3;
  };
};
band(i) = svf(PI * 200 * (2 ^ i) / SR, 1.4) : svf(PI * 200 * (2 ^ i) / SR, 0.7);
process = _ <: par(i, 4, band(i)) :> _;
