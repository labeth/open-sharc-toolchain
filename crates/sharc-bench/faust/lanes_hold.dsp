// Test source (GPL-3.0-or-later, this repository) for the lane groups of the SIR backend
// (tools/faust-sir/README.md, Lanes): plain Faust, no library functions.
declare name "lanes_hold";
// Two channels alike, each holding values on its own clock (a rising zero crossing): lanes
// together with event regions.
sah(c, v) = f ~ _ with { f(p) = select2(c, p, v); };
chan(x) = x * float(ok) + 0.001 * per
with {
    up = (x > 0.0) * (x' <= 0.0);
    cnt = (+(1) : *(1 - up)) ~ _;
    frac = sah(up, x' / (x' + float(x' == x) - x));
    per = sah(up, float(cnt') + frac - frac');
    ok = sah(up, per > 2.0);
};
process = par(i, 2, chan);
