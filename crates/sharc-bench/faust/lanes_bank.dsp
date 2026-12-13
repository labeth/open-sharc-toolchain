// Test source (GPL-3.0-or-later, this repository) for the lane groups of the SIR backend
// (tools/faust-sir/README.md, Lanes): plain Faust, no library functions.
declare name "lanes_bank";
// A bank of four two-pole resonators on one input, summed into one output: the bands are
// lanes (same structure, their own coefficients).
res(a1, a2) = + ~ (_ <: *(a1), (mem : *(0 - a2)) :> _);
band(i) = res(1.7 - 0.2 * i, 0.81 + 0.03 * i) : *(0.05 + 0.01 * i);
process = _ <: par(i, 4, band(i)) :> _;
