// Benchmark source (GPL-3.0-or-later, this repository): a feed-forward compressor written here in plain
// Faust (no library functions): peak envelope with attack and release coefficients, level in
// dB, threshold -20 dB and ratio 4 (D. Giannoulis, M. Massberg and J. D. Reiss, JAES 60(6)
// 2012, log-domain gain computer), gain back to linear. 1 in, 1 out.
att = exp(-1.0 / (0.005 * 48000.0));
rel = exp(-1.0 / (0.1 * 48000.0));
coef(e, x) = select2(x > e, rel, att);
step(e, x) = coef(e, x) * e + (1.0 - coef(e, x)) * x;
follower = abs : (step ~ _);
gain(e) = pow(10.0, 0.0 - max(20.0 * log10(max(e, 1.0e-9)) + 20.0, 0.0) * 0.75 / 20.0);
process = _ <: (_, (follower : gain)) : *;
