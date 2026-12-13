// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* libsharc-rt: polling drivers for the ADSP-2146x FIR, IIR and FFT accelerators, written
 * from the ADSP-214xx SHARC Processor Hardware Reference rev 1.1 ("HWR"). API and
 * conventions: accel.h. Compile with an ADSP-2146x register header <adsp2146x.h> on the
 * include path; every register access below is one volatile 32-bit DM access. */

#include <adsp2146x.h>
#include "accel.h"

/* Chain pointer fields (HWR table 3-11, 3-13; table 3-14, 3-14). */
#define CP_ADDR 0x7FFFFu
#define CP_PCI (1u << 19)
#define CP_COEFFSEL (1u << 20)

/* Waits at least four CCLK cycles: the gap required after selecting an accelerator and
 * after an FFT reset (HWR 7-22, 7-49, 7-73), which also covers the 2 PCLK effect latency
 * of an accelerator register write (PCLK = CCLK / 2; HWR 7-22, 7-49, 7-73). Each pass
 * stores and loads a volatile word, so the loop takes well over four cycles. */
// TRLC-LINKS: REQ-TC-061
static void accel_delay(void)
{
    volatile int i;
    for (i = 0; i < 4; i++)
        ;
}

// TRLC-LINKS: REQ-TC-061
unsigned sharc_accel_addr(const volatile void *p)
{
    /* Internal addresses are 19-bit offsets from 0x80000 (HWR 3-4, 3-12). */
    return (unsigned)p & CP_ADDR;
}

// TRLC-LINKS: REQ-TC-061
void sharc_accel_select(int which)
{
    /* PMCTL1: ACCSEL bits 18-17, ACCOFF bit 16 (HWR table A-4, A-13). Read-modify-write:
     * the other bits gate the clocks of unrelated peripherals. */
    unsigned v = *pPMCTL1;
    v &= ~(PMCTL1_ACCSEL | PMCTL1_ACCOFF);
    v |= ((unsigned)which << PMCTL1_ACCSEL_SHIFT) & PMCTL1_ACCSEL;
    *pPMCTL1 = v;
    accel_delay();
}

// TRLC-LINKS: REQ-TC-061
static unsigned field16(int v)
{
    return (unsigned)v & 0xFFFFu;
}

/* ---------------------------------------------------------------- FIR */

// TRLC-LINKS: REQ-TC-061
unsigned sharc_fir_accel_cp(const sharc_fir_tcb *t)
{
    /* The chain pointer addresses the highest TCB word (HWR 3-35). */
    return sharc_accel_addr(&t->ctl2);
}

// TRLC-LINKS: REQ-TC-061
int sharc_fir_accel_tcb(sharc_fir_tcb *t, const void *coef_rev, int taps,
                        const void *in_base, int in_len, const void *in_first,
                        void *out_base, int out_len, int window, unsigned ctl2_extra)
{
    volatile sharc_fir_tcb *v = t;
    /* TAPLEN 11-0 = taps - 1, WINDOW 23-14 (HWR table A-46, A-81); circular buffer lengths
     * and modifiers are 16-bit fields. */
    if (taps < 1 || taps > 4096 || window < 1 || window > 1023 || in_len < 1 ||
        in_len > 0xFFFF || out_len < 1 || out_len > 0xFFFF)
        return -1;
    v->cp = sharc_fir_accel_cp(t);
    /* CCFIR counts the coefficient loads; loading stops after TAPLEN + 1 whatever it
     * holds (HWR 3-17, 3-18). */
    v->cc = (unsigned)taps;
    v->cm = 1;
    v->ci = sharc_accel_addr(coef_rev);
    v->ob = sharc_accel_addr(out_base);
    v->oc = field16(out_len);
    v->om = 1;
    v->oi = sharc_accel_addr(out_base);
    v->ib = sharc_accel_addr(in_base);
    v->ic = field16(in_len);
    v->im = 1;
    v->ii = sharc_accel_addr(in_first);
    v->ctl2 = ((unsigned)(taps - 1) << FIRCTL2_TAPLEN_SHIFT) |
              ((unsigned)window << FIRCTL2_WINDOW_SHIFT) |
              (ctl2_extra & (FIRCTL2_FIR_RATIO | FIRCTL2_FIR_SRCEN | FIRCTL2_FIR_UPSAMP));
    return 0;
}

// TRLC-LINKS: REQ-TC-061
void sharc_fir_accel_link(sharc_fir_tcb *t, const sharc_fir_tcb *next)
{
    volatile sharc_fir_tcb *v = t;
    v->cp = (v->cp & CP_PCI) | sharc_fir_accel_cp(next);
}

// TRLC-LINKS: REQ-TC-061
void sharc_fir_accel_start(const sharc_fir_tcb *first, int channels, unsigned ctl1_flags)
{
    unsigned keep = FIRCTL1_FIR_CAI | FIRCTL1_FIR_CCINTR | FIRCTL1_FIR_FXD | FIRCTL1_FIR_TC |
                    FIRCTL1_FIR_RND;
    sharc_accel_select(SHARC_ACCEL_FIR);
    /* A new run starts from a disabled accelerator; reading FIRDMASTAT clears the sticky
     * done bits of an earlier run (HWR A-84, A-85). */
    *pFIRCTL1 = 0;
    (void)*pFIRDMASTAT;
    /* HWR 7-52 step 3: the first TCB into CPFIR, then enable. */
    *pCPFIR = sharc_fir_accel_cp(first);
    accel_delay();
    *pFIRCTL1 = (ctl1_flags & keep) |
                (((unsigned)(channels - 1) << 1) & 0x3Eu) | /* FIR_CH, bits 5-1 (A-79) */
                FIRCTL1_FIR_DMAEN | FIRCTL1_FIR_EN;
}

// TRLC-LINKS: REQ-TC-061
int sharc_fir_accel_poll(void)
{
    return (*pFIRDMASTAT & FIRDMASTAT_FIR_DMAACDONE) != 0;
}

// TRLC-LINKS: REQ-TC-061
void sharc_fir_accel_wait(void)
{
    while (!sharc_fir_accel_poll())
        ;
}

// TRLC-LINKS: REQ-TC-061
void sharc_fir_accel_stop(void)
{
    *pFIRCTL1 = 0;
}

/* Lays out the coefficients in storage order and the input stream (state, then x) for the
 * block functions (HWR 7-37); returns the input stream. */
// TRLC-LINKS: REQ-TC-061
static unsigned *fir_layout(const unsigned *x, int n, const unsigned *h, int taps,
                            const unsigned *state, unsigned *work)
{
    unsigned *in = work + taps;
    int k;
    for (k = 0; k < taps; k++)
        work[k] = h[taps - 1 - k];
    for (k = 0; k < taps - 1; k++)
        in[k] = state[k];
    for (k = 0; k < n; k++)
        in[taps - 1 + k] = x[k];
    return in;
}

/* Keeps the last taps-1 inputs of the stream of n + taps - 1 words. */
// TRLC-LINKS: REQ-TC-061
static void fir_keep_state(const unsigned *in, int n, int taps, unsigned *state)
{
    int k;
    for (k = 0; k < taps - 1; k++)
        state[k] = in[n + k];
}

/* Runs one channel, a window of w outputs (out_words words) from in[pos] to out, and
 * waits. The TCB fields are set for every window (the accelerator also writes II and OI
 * back, HWR 7-45). */
// TRLC-LINKS: REQ-TC-061
static void fir_window(sharc_fir_tcb *t, const unsigned *in, int pos, void *out,
                       int out_words, int w, int taps, unsigned flags)
{
    volatile sharc_fir_tcb *v = t;
    v->ii = sharc_accel_addr(in + pos);
    v->ob = sharc_accel_addr(out);
    v->oc = field16(out_words);
    v->oi = v->ob;
    v->ctl2 = ((unsigned)(taps - 1) << FIRCTL2_TAPLEN_SHIFT) |
              ((unsigned)w << FIRCTL2_WINDOW_SHIFT);
    sharc_fir_accel_start(t, 1, flags);
    sharc_fir_accel_wait();
    sharc_fir_accel_stop();
}

#define FIR_F_CHUNK 512

// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) int sharc_fir_accel_f(const float *x, float *y, int n, const float *h, int taps,
                      float *state, float *work)
{
    sharc_fir_tcb t;
    unsigned *in;
    int done, len;
    if (n < 0 || taps < 1 || taps > 4096 || n + taps - 1 > 0xFFFF)
        return -1;
    if (n == 0)
        return 0;
    in = fir_layout((const unsigned *)x, n, (const unsigned *)h, taps,
                    (const unsigned *)state, (unsigned *)work);
    len = n + taps - 1;
    if (sharc_fir_accel_tcb(&t, work, taps, in, len, in, y, n, 1, 0) != 0)
        return -1;
    /* Float mode, round to nearest even (FIR_RND = 000, HWR table A-45, A-80). */
    for (done = 0; done < n; done += FIR_F_CHUNK) {
        int w = n - done < FIR_F_CHUNK ? n - done : FIR_F_CHUNK;
        fir_window(&t, in, done, y + done, w, w, taps, 0);
    }
    fir_keep_state(in, n, taps, (unsigned *)state);
    return 0;
}

/* The 80-bit fixed-point result (LSW, MSW, 16-bit overflow word, HWR 7-44) of a 1.31 x
 * 1.31 dot product, doubled, saturated to 64 bits and truncated to its top 32 bits: the
 * 1.31 value sharc_fir_fr stores. 2v fits in 64 bits iff bits 79..62 of v are all equal. */
// TRLC-LINKS: REQ-TC-061
static unsigned fx80_to_fract(unsigned lsw, unsigned msw, unsigned ovf)
{
    unsigned top = ovf & 0xFFFFu;
    unsigned hi2 = msw >> 30;
    if ((top == 0 && hi2 == 0) || (top == 0xFFFFu && hi2 == 3))
        return (msw << 1) | (lsw >> 31);
    return (top & 0x8000u) ? 0x80000000u : 0x7FFFFFFFu;
}

// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) int sharc_fir_accel_fr(const fract *x, fract *y, int n, const fract *h, int taps,
                       fract *state, unsigned *work)
{
    sharc_fir_tcb t;
    unsigned *in, *out;
    unsigned *yu = (unsigned *)y;
    int done, len, i;
    if (n < 0 || taps < 1 || taps > 1024 || n + taps - 1 > 0xFFFF)
        return -1;
    if (n == 0)
        return 0;
    in = fir_layout((const unsigned *)x, n, (const unsigned *)h, taps,
                    (const unsigned *)state, work);
    len = n + taps - 1;
    out = in + len;
    if (sharc_fir_accel_tcb(&t, work, taps, in, len, in, out,
                            3 * SHARC_FIR_ACCEL_FR_CHUNK, 1, 0) != 0)
        return -1;
    /* Fixed point, signed (FIR_FXD, FIR_TC, HWR table A-45, A-80). WINDOW counts output
     * samples, three words each (HWR 7-44, 7-45: OIFIR + 3W). */
    for (done = 0; done < n; done += SHARC_FIR_ACCEL_FR_CHUNK) {
        int w = n - done < SHARC_FIR_ACCEL_FR_CHUNK ? n - done : SHARC_FIR_ACCEL_FR_CHUNK;
        volatile unsigned *o = out;
        fir_window(&t, in, done, out, 3 * w, w, taps, FIRCTL1_FIR_FXD | FIRCTL1_FIR_TC);
        for (i = 0; i < w; i++)
            yu[done + i] = fx80_to_fract(o[3 * i], o[3 * i + 1], o[3 * i + 2]);
    }
    fir_keep_state(in, n, taps, (unsigned *)state);
    return 0;
}

/* ---------------------------------------------------------------- IIR */

// TRLC-LINKS: REQ-TC-061
unsigned sharc_iir_accel_cp(const sharc_iir_tcb *t)
{
    return sharc_accel_addr(&t->ctl2);
}

// TRLC-LINKS: REQ-TC-061
int sharc_iir_accel_tcb(sharc_iir_tcb *t, float *coef, int biquads,
                        const void *in_base, int in_len, const void *in_first,
                        void *out_base, int out_len, int window)
{
    volatile sharc_iir_tcb *v = t;
    /* IIR_BIQUADS 3-0 = biquads - 1 (up to 12), IIR_WINDOW 23-14 (HWR table A-51, A-89);
     * window at most 64 (HWR 7-75). */
    if (biquads < 1 || biquads > 12 || window < 1 || window > 64 || in_len < 1 ||
        in_len > 0xFFFF || out_len < 1 || out_len > 0xFFFF)
        return -1;
    v->cp = sharc_iir_accel_cp(t);
    v->cc = (unsigned)(7 * biquads); /* A0, A1, B1, A2, B2, D2, D1 per biquad (HWR 7-66) */
    v->cm = 1;
    v->ci = sharc_accel_addr(coef);
    v->ob = sharc_accel_addr(out_base);
    v->oc = field16(out_len);
    v->om = 1;
    v->oi = sharc_accel_addr(out_base);
    v->ib = sharc_accel_addr(in_base);
    v->ic = field16(in_len);
    v->im = 1;
    v->ii = sharc_accel_addr(in_first);
    v->ctl2 = ((unsigned)(biquads - 1) << IIRCTL2_IIR_BIQUADS_SHIFT) |
              ((unsigned)window << IIRCTL2_IIR_WINDOW_SHIFT);
    return 0;
}

// TRLC-LINKS: REQ-TC-061
void sharc_iir_accel_link(sharc_iir_tcb *t, const sharc_iir_tcb *next)
{
    volatile sharc_iir_tcb *v = t;
    v->cp = (v->cp & CP_PCI) | sharc_iir_accel_cp(next);
}

// TRLC-LINKS: REQ-TC-061
void sharc_iir_accel_start(const sharc_iir_tcb *first, int channels, unsigned ctl1_flags)
{
    unsigned keep = IIRCTL1_IIR_CAI | IIRCTL1_IIR_CCINTR | IIRCTL1_IIR_FORTYBIT |
                    IIRCTL1_IIR_RND;
    sharc_accel_select(SHARC_ACCEL_IIR);
    *pIIRCTL1 = 0;
    (void)*pIIRDMASTAT; /* clears stale sticky done bits (HWR A-91) */
    *pCPIIR = sharc_iir_accel_cp(first);
    accel_delay();
    *pIIRCTL1 = (ctl1_flags & keep) |
                (((unsigned)(channels - 1) << IIRCTL1_IIR_NCH_SHIFT) & IIRCTL1_IIR_NCH) |
                IIRCTL1_IIR_DMAEN | IIRCTL1_IIR_EN;
}

// TRLC-LINKS: REQ-TC-061
int sharc_iir_accel_poll(void)
{
    return (*pIIRDMASTAT & IIRDMASTAT_IIR_DMAACDONE) != 0;
}

// TRLC-LINKS: REQ-TC-061
void sharc_iir_accel_wait(void)
{
    while (!sharc_iir_accel_poll())
        ;
}

// TRLC-LINKS: REQ-TC-061
void sharc_iir_accel_save_state(void)
{
    unsigned c = *pIIRCTL1;
    *pIIRCTL1 = c | IIRCTL1_IIR_SS;
    accel_delay();
    /* Complete when IIR_DMACPL and IIR_DMASVDk are both clear (HWR table A-53, A-91). */
    while (*pIIRDMASTAT & (IIRDMASTAT_IIR_DMACPL | IIRDMASTAT_IIR_DMASVDk))
        ;
    *pIIRCTL1 = c;
}

// TRLC-LINKS: REQ-TC-061
void sharc_iir_accel_stop(void)
{
    *pIIRCTL1 = 0;
}

// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) int sharc_biquad_accel_f(const float *x, float *y, int n, const float *coef, float *state,
                         int sections, float *work)
{
    sharc_iir_tcb t;
    volatile sharc_iir_tcb *v = &t;
    int s, done;
    if (n < 0 || sections < 1 || sections > 12)
        return -1;
    if (n == 0)
        return 0;
    /* b0, b1, b2, a1, a2 and s1, s2 -> A0 = b0, A1 = b1, B1 = -a1, A2 = b2, B2 = -a2,
     * D2 = s1, D1 = s2 (HWR 7-66, figure 7-10, 7-63). */
    for (s = 0; s < sections; s++) {
        const float *c = coef + 5 * s;
        float *w = work + 7 * s;
        w[0] = c[0];
        w[1] = c[1];
        w[2] = -c[3];
        w[3] = c[2];
        w[4] = -c[4];
        w[5] = state[2 * s];
        w[6] = state[2 * s + 1];
    }
    if (sharc_iir_accel_tcb(&t, work, sections, x, n, x, y, n, 1) != 0)
        return -1;
    /* The accelerator loads coefficients and states at every enable (HWR 7-76), so each
     * window ends by saving the states back into `work` for the next one. */
    for (done = 0; done < n; done += SHARC_IIR_ACCEL_CHUNK) {
        int w = n - done < SHARC_IIR_ACCEL_CHUNK ? n - done : SHARC_IIR_ACCEL_CHUNK;
        v->ii = sharc_accel_addr(x + done);
        v->oi = sharc_accel_addr(y + done);
        v->ctl2 = ((unsigned)(sections - 1) << IIRCTL2_IIR_BIQUADS_SHIFT) |
                  ((unsigned)w << IIRCTL2_IIR_WINDOW_SHIFT);
        /* round to nearest even (IIR_RND = 000), 32-bit (HWR table A-50, A-88) */
        sharc_iir_accel_start(&t, 1, 0);
        sharc_iir_accel_wait();
        sharc_iir_accel_save_state();
        sharc_iir_accel_stop();
    }
    for (s = 0; s < sections; s++) {
        volatile float *w = work + 7 * s;
        state[2 * s] = w[5];
        state[2 * s + 1] = w[6];
    }
    return 0;
}

/* ---------------------------------------------------------------- FFT */

// TRLC-LINKS: REQ-TC-061
void sharc_fft_accel_coefs(float *cf, const float *tw, int n, int inverse)
{
    int k;
    for (k = 0; k < n / 2; k++) {
        /* tw holds cos and -sin of 2 pi k / n. The forward FFT takes cosine, sine, -sine,
         * cosine, the inverse cosine, -sine, sine, cosine (HWR 7-14), i.e. Re CF, Im CF,
         * -Im CF, Re CF (HWR 7-8) with CF = exp(+2 pi i k / n) forward. */
        float c = tw[2 * k], s = -tw[2 * k + 1];
        if (inverse)
            s = -s;
        cf[4 * k] = c;
        cf[4 * k + 1] = s;
        cf[4 * k + 2] = -s;
        cf[4 * k + 3] = c;
    }
}

// TRLC-LINKS: REQ-TC-061
static int log2_pow2(int n)
{
    int l = 0;
    if (n <= 0 || (n & (n - 1)) != 0)
        return -1;
    while ((1 << l) < n)
        l++;
    return l;
}

// TRLC-LINKS: REQ-TC-061
static void fft_tcb(volatile sharc_fft_tcb *t, unsigned cp, const volatile void *buf,
                    int words)
{
    t->cp = cp;
    t->b = sharc_accel_addr(buf);
    t->l = (unsigned)words;
    t->c = (unsigned)words;
    t->m = 1;
    t->i = sharc_accel_addr(buf);
}

// TRLC-LINKS: REQ-TC-061
int sharc_fft_accel_start(const float *in, float *out, int n, const float *cf,
                          sharc_fft_tcb *t)
{
    int lg = log2_pow2(n);
    volatile sharc_fft_tcb *v = t;
    if (lg < 4 || lg > 8)
        return -1;
    /* Input chain: coefficient TCB, then the data TCB, end of chain (a zero chain
     * pointer, HWR 3-35). COEFFSEL in a chain pointer marks the TCB it designates as a
     * coefficient TCB (HWR table 3-14, 3-14; 3-19). Output chain: one TCB. 2n words each:
     * n/2 twiddles of four words, n packed complex points (HWR 7-8, 7-23). */
    fft_tcb(v, sharc_accel_addr(&t[1].i), cf, 2 * n);
    fft_tcb(v + 1, 0, in, 2 * n);
    fft_tcb(v + 2, 0, out, 2 * n);
    /* HWR 7-22 "N <= 256, No Repeat": select, FFTCTL2, reset >= 4 CCLK, enable and start,
     * then the DMAs. VDIM = N/16, LOG2VDIM = log2 N, HDIM = LOG2HDIM = NOVER256 = 0,
     * FFT_RPT = 0, packed input and output. */
    sharc_accel_select(SHARC_ACCEL_FFT);
    *pFFTCTL2 = (((unsigned)(n / 16) << FFTCTL2_VDIM_SHIFT) & FFTCTL2_VDIM) |
                (((unsigned)lg << FFTCTL2_FFT_LOG2VDIM_SHIFT) & FFTCTL2_FFT_LOG2VDIM) |
                FFTCTL2_FFT_CPACKIN | FFTCTL2_FFT_CPACKOUT;
    *pFFTCTL1 = FFTCTL1_FFT_RST;
    accel_delay();
    *pFFTCTL1 = FFTCTL1_FFT_EN | FFTCTL1_FFT_START | FFTCTL1_FFT_DMAEN;
    (void)*pFFTDMASTAT; /* clears stale sticky channel interrupt bits (HWR table A-43, A-77) */
    accel_delay();
    /* Writing a chain pointer starts the chained DMA (HWR 3-35). */
    *pCPOFFT = sharc_accel_addr(&t[2].i);
    *pCPIFFT = sharc_accel_addr(&t[0].i) | CP_COEFFSEL;
    return 0;
}

// TRLC-LINKS: REQ-TC-061
int sharc_fft_accel_poll(void)
{
    return (*pFFTDMASTAT & FFTDMASTAT_ODMACHIRPT) != 0;
}

// TRLC-LINKS: REQ-TC-061
void sharc_fft_accel_wait(void)
{
    while (!sharc_fft_accel_poll())
        ;
}

// TRLC-LINKS: REQ-TC-061
void sharc_fft_accel_stop(void)
{
    *pFFTCTL1 = 0;
}

// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) int sharc_fft_accel_f(const float *in, float *out, int n, const float *cf)
{
    sharc_fft_tcb t[3];
    if (sharc_fft_accel_start(in, out, n, cf, t) != 0)
        return -1;
    sharc_fft_accel_wait();
    sharc_fft_accel_stop();
    return 0;
}
