/* User kernel: one-layer LSTM amp model (NAM LSTM with input skip), per sample: the gate
 * matrix-vector product over [x; h], the DSP tanh/sigmoid, the cell update and the head.
 * Source: the project's own DSP reference code (Lstm::step, tanh_dsp, sigmoid_dsp, TANH_C),
 * written here in C with the same operations in the same order.
 *
 *
 * Size: hidden 16, input 1, 32-sample block (4H = 64 gate rows of 17 MACs per sample). */
#define H 16
#define COLS (1 + H)
#define N 32

const float TANH_C[8] = {
    7.0f, 0.9999957f, 0.12302094f, 0.0022768945f, 3.9294965e-6f,
    0.45633946f, 0.021071778f, 0.0001423397f,
};

float tanh_dsp(float x)
{
    const float *c = TANH_C;
    if (x < -c[0]) x = -c[0];
    if (x > c[0]) x = c[0];
    float x2 = x * x;
    float p = ((c[4] * x2 + c[3]) * x2 + c[2]) * x2 + c[1];
    float q = ((c[7] * x2 + c[6]) * x2 + c[5]) * x2 + 1.0f;
    return (p * x) / q;
}

float sigmoid_dsp(float x) { return 0.5f * tanh_dsp(0.5f * x) + 0.5f; }

float w[4 * H * COLS];
float b[4 * H];
float head_w[H];
float head_b;
float hs[H], cs[H];
float g[4 * H];
float x[N];
float out[N + 2 * H];
unsigned seed = 8086u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

float lstm_step(float xin)
{
    for (int r = 0; r < 4 * H; r++) {
        const float *row = &w[r * COLS];
        float s = b[r];
        s += row[0] * xin;
        for (int j = 0; j < H; j++)
            s += row[1 + j] * hs[j];
        g[r] = s;
    }
    for (int u = 0; u < H; u++) {
        float i = sigmoid_dsp(g[u]);
        float f = sigmoid_dsp(g[H + u]);
        float gg = tanh_dsp(g[2 * H + u]);
        float o = sigmoid_dsp(g[3 * H + u]);
        float c = f * cs[u] + i * gg;
        cs[u] = c;
        hs[u] = o * tanh_dsp(c);
    }
    float y = head_b;
    for (int u = 0; u < H; u++)
        y += head_w[u] * hs[u];
    return y + xin;
}

void bench_init(void)
{
    for (int k = 0; k < 4 * H * COLS; k++)
        w[k] = 0.25f * rnd();
    for (int k = 0; k < 4 * H; k++)
        b[k] = 0.125f * rnd();
    for (int u = 0; u < H; u++) {
        head_w[u] = 0.25f * rnd();
        hs[u] = 0.0f;
        cs[u] = 0.0f;
    }
    head_b = 0.0f;
    for (int i = 0; i < N; i++)
        x[i] = rnd();
}

void bench_run(void)
{
    for (int i = 0; i < N; i++)
        out[i] = lstm_step(x[i]);
    for (int u = 0; u < H; u++) {
        out[N + u] = hs[u];
        out[N + H + u] = cs[u];
    }
}
