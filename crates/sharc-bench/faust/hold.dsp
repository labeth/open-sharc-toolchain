// Test source (GPL-3.0-or-later, this repository): sample-and-hold structure in plain Faust (no
// library functions) for the event rewrite of the SIR backend (tools/faust-sir): a rising zero
// crossing is the clock; on it the sub-sample crossing position (a division), the period, the
// previous period and a stability flag are held; a value selected from held states is used on
// every sample. Modelled on the pitch tracker's bands (faust-backend/DESIGN.md 4.3). 1 in, 2 out.
sah(c, v) = f ~ _ with { f(p) = select2(c, p, v); };
process(x) = out1, out2
with {
    up = (x > 0.0) * (x' <= 0.0);
    cnt = (+(1) : *(1 - up)) ~ _;
    frac = sah(up, x' / (x' + float(x' == x) - x));
    per = sah(up, float(cnt') + frac - frac');
    p1 = sah(up, per');
    ok = sah(up, (abs(per - p1) < 0.05 * per) * (per > 2.0));
    sel = select2(ok, p1, per + p1);
    out1 = x * float(ok) + 0.001 * sel;
    out2 = float(float(cnt) < 1.6 * sel);
};
