// Test source (GPL-3.0-or-later, this repository): a per-sample comparison with a part that only a
// crossing changes (the pitch tracker's `cnt < 1.6 * (good ? pm + pp : pm)`), for the held
// subexpressions of the SIR backend's event rewrite (tools/faust-sir, REQ-TC-311). 1 in, 2 out.
sah(c, v) = f ~ _ with { f(p) = select2(c, p, v); };
process(x) = out1, out2
with {
    up = (x > 0.0) * (x' <= 0.0);
    cnt = (+(1) : *(1 - up)) ~ _;
    per = sah(up, float(cnt') + 1.0);
    p1 = sah(up, per');
    ok = sah(up, abs(per - p1) < 0.05 * per);
    out1 = x * float(ok);
    out2 = float(float(cnt) < 1.6 * select2(ok, per, per + p1)) + 0.001 * float(cnt);
};
