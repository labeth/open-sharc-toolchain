// Test source (GPL-3.0-or-later, this repository): the pitch tracker's crossing bookkeeping (an armed
// flag cleared by a crossing and set again below a negative threshold, a counter reset by the crossing)
// for the value-range facts of the SIR backend (tools/faust-sir, REQ-TC-410..413). 1 in, 2 out.
process(x) = out1, out2
with {
    env = abs(x) : max ~ *(0.999);
    armed = loop ~ _ with {
        loop(a) = select2(x < 0.0 - 0.3 * env, a * (1 - (x > 0.0) * a * (x' <= 0.0)), 1);
    };
    cross = (x > 0.0) * armed' * (x' <= 0.0);
    cnt = (+(1) : *(1 - cross)) ~ _;
    out1 = x * float(cross != 0) + float(armed);
    out2 = float(cnt) * 0.001;
};
