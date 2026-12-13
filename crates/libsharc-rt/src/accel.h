// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* libsharc-rt drivers for the ADSP-2146x FIR, IIR and FFT accelerators (ADSP-214xx SHARC
 * Processor Hardware Reference rev 1.1, chapter 7 and the TCB tables 3-19..3-22 on pages
 * 3-17..3-19; cited "HWR").
 *
 * Polling drivers: a block call programs the accelerator through a TCB chain in internal
 * memory, enables it and polls the DMA status register until the work is done. The
 * accelerators share one clock and register path selected by PMCTL1.ACCSEL (HWR A-13), so
 * only one of them runs at a time; every start function selects its accelerator.
 *
 * All buffers and TCBs must be in internal memory, normal-word (32-bit) data space (HWR
 * 3-15: accelerator DMA reaches internal memory only). The accelerator registers hold 19-bit
 * internal addresses (HWR 3-4: offset 0x80000); sharc_accel_addr() converts a pointer.
 *
 * Register/bit flag arguments are FIRCTL1/IIRCTL1/FIRCTL2 bits; their names are in the
 * register header <adsp2146x.h> (e.g. FIRCTL1_FIR_FXD, FIRCTL1_FIR_RND). accel.c is compiled with
 * that header on the include path. */
#ifndef SHARC_ACCEL_H
#define SHARC_ACCEL_H

#include <stdfix.h>

/* PMCTL1.ACCSEL values (HWR table A-4, A-13). */
#define SHARC_ACCEL_FIR 0
#define SHARC_ACCEL_IIR 1
#define SHARC_ACCEL_FFT 2

/* Selects an accelerator and turns its clock on (clears ACCOFF), then waits the four CCLK
 * cycles required before its registers are accessed (HWR 7-22, 7-49, 7-73). */
void sharc_accel_select(int which);

/* 19-bit internal-memory address of p as the accelerator DMA registers take it (HWR 3-4,
 * 3-12). */
unsigned sharc_accel_addr(const volatile void *p);

/* ---------------------------------------------------------------- FIR (HWR 7-29..7-59) */

/* One FIR channel TCB, words in ascending address order (HWR table 3-19). The chain
 * pointer of a TCB is the address of its last word, ctl2 (HWR 3-35). */
typedef struct sharc_fir_tcb {
    unsigned cp;   /* CPFIR: next channel's TCB (bits 18-0), PCI (bit 19) */
    unsigned cc;   /* CCFIR: coefficient count */
    unsigned cm;   /* CMFIR: coefficient modifier */
    unsigned ci;   /* CIFIR: coefficient index, points at C[N-1] */
    unsigned ob;   /* OBFIR: output circular buffer base */
    unsigned oc;   /* OCFIR: output circular buffer length */
    unsigned om;   /* OMFIR: output modifier */
    unsigned oi;   /* OIFIR: output index (written back +W, or +3W fixed point) */
    unsigned ib;   /* IBFIR: input circular buffer base */
    unsigned ic;   /* ICFIR: input circular buffer length */
    unsigned im;   /* IMFIR: input modifier */
    unsigned ii;   /* IIFIR: input index (written back +W, +W*M, +W/L) */
    unsigned ctl2; /* FIRCTL2: TAPLEN, WINDOW, FIR_RATIO, FIR_SRCEN, FIR_UPSAMP */
} sharc_fir_tcb;

/* Fills a channel TCB. coef_rev holds the taps coefficients in the accelerator's storage
 * order C[N-1], ..., C[0] (HWR 7-37). The input is a circular buffer [in_base, in_base +
 * in_len) whose processing starts at in_first = x[n-(N-1)] (HWR 7-37); outputs go to the
 * circular buffer [out_base, out_base + out_len) from its start. `window` outputs per
 * channel slot (FIRCTL2.WINDOW, 1..1023); ctl2_extra adds FIR_RATIO/FIR_SRCEN/FIR_UPSAMP.
 * The TCB chains to itself; sharc_fir_accel_link() changes that. Returns 0, or -1 when a
 * field does not fit (taps 1..4096, window 1..1023, lengths 1..65535). */
int sharc_fir_accel_tcb(sharc_fir_tcb *t, const void *coef_rev, int taps,
                        const void *in_base, int in_len, const void *in_first,
                        void *out_base, int out_len, int window, unsigned ctl2_extra);

/* The chain pointer value designating TCB t (HWR 3-35). */
unsigned sharc_fir_accel_cp(const sharc_fir_tcb *t);

/* Makes t chain to next (HWR 7-52: one channel's TCB points to the next). */
void sharc_fir_accel_link(sharc_fir_tcb *t, const sharc_fir_tcb *next);

/* Starts TDM processing of `channels` (1..32) channels from TCB `first` with the FIRCTL1
 * mode bits ctl1_flags (FIR_FXD, FIR_TC, FIR_RND, FIR_CAI, FIR_CCINTR); selects the FIR
 * accelerator and clears stale status first (HWR 7-50..7-52). */
void sharc_fir_accel_start(const sharc_fir_tcb *first, int channels, unsigned ctl1_flags);

/* Nonzero once all channels are done (FIRDMASTAT.FIR_DMAACDONE, read-to-clear: the
 * completion is reported by exactly one call, HWR A-85). */
int sharc_fir_accel_poll(void);

/* Polls until all channels are done. */
void sharc_fir_accel_wait(void);

/* Disables the accelerator (FIRCTL1 = 0). */
void sharc_fir_accel_stop(void);

/* Block FIR in IEEE single precision on the accelerator, the semantics of a direct FIR:
 *   y[i] = sum_{k=0}^{taps-1} h[k] * x[i-k],  i < n,
 * with `state` the last taps-1 inputs (oldest first), updated so consecutive calls filter a
 * continuous stream. h is in natural order. Products and sums are IEEE single precision
 * in the accelerator's order (four MACs, HWR 7-35), round to nearest even. taps 1..4096
 * (above 1024 the accelerator iterates, HWR 7-39). work: SHARC_FIR_ACCEL_F_WORK(n, taps)
 * words. Returns 0, or -1 for invalid sizes. */
#define SHARC_FIR_ACCEL_F_WORK(n, taps) (2 * (taps) - 1 + (n))
int sharc_fir_accel_f(const float *x, float *y, int n, const float *h, int taps,
                      float *state, float *work);

/* The same in 1.31 fract on the accelerator's fixed-point MACs (FIR_FXD, FIR_TC): exact
 * 80-bit accumulation, then the result doubled (the MAC does not drop the redundant sign
 * bit, HWR 7-44), saturated and truncated to 1.31: bit-identical to sharc_fir_fr in dsp.c.
 * taps 1..1024 (no multi-iteration in fixed point, HWR 7-39). work:
 * SHARC_FIR_ACCEL_FR_WORK(n, taps) words. Returns 0, or -1 for invalid sizes. */
#define SHARC_FIR_ACCEL_FR_CHUNK 128
#define SHARC_FIR_ACCEL_FR_WORK(n, taps) (2 * (taps) - 1 + (n) + 3 * SHARC_FIR_ACCEL_FR_CHUNK)
int sharc_fir_accel_fr(const fract *x, fract *y, int n, const fract *h, int taps,
                       fract *state, unsigned *work);

/* ---------------------------------------------------------------- IIR (HWR 7-59..7-78) */

/* One IIR channel TCB, ascending address order (HWR table 3-20); chain pointer = address of
 * ctl2 (HWR 3-35). */
typedef struct sharc_iir_tcb {
    unsigned cp;   /* CPIIR: next channel's TCB, PCI (bit 19) */
    unsigned cc;   /* CCIIR: coefficient count */
    unsigned cm;   /* CMIIR: coefficient modifier */
    unsigned ci;   /* CIIIR: coefficient/state buffer */
    unsigned ob, oc, om, oi; /* OBIIR, OCIIR, OMIIR, OIIIR */
    unsigned ib, ic, im, ii; /* IBIIR, ICIIR, IMIIR, IIIIR */
    unsigned ctl2; /* IIRCTL2: IIR_BIQUADS, IIR_WINDOW */
} sharc_iir_tcb;

/* Fills a channel TCB. coef holds per biquad A0, A1, B1, A2, B2, D2, D1 (seven words; with
 * b/a transfer-function coefficients: b0, b1, -a1, b2, -a2, then the states, HWR 7-66).
 * biquads 1..12, window 1..64 (HWR 7-75), circular input/output buffers as for the FIR.
 * Chains to itself. Returns 0 or -1. */
int sharc_iir_accel_tcb(sharc_iir_tcb *t, float *coef, int biquads,
                        const void *in_base, int in_len, const void *in_first,
                        void *out_base, int out_len, int window);

unsigned sharc_iir_accel_cp(const sharc_iir_tcb *t);

/* Makes t chain to next; the last channel's TCB must chain to the first (HWR 7-69). */
void sharc_iir_accel_link(sharc_iir_tcb *t, const sharc_iir_tcb *next);

/* Starts `channels` (1..24) channels from `first` with IIRCTL1 mode bits (IIR_RND,
 * IIR_CAI, IIR_CCINTR; 40-bit mode IIR_FORTYBIT needs packed 40-bit buffers, HWR 7-67).
 * The accelerator first loads the coefficients and states of all channels, then processes
 * one window per channel (HWR 7-75). */
void sharc_iir_accel_start(const sharc_iir_tcb *first, int channels, unsigned ctl1_flags);

/* Nonzero once all channels are done (IIRDMASTAT.IIR_DMAACDONE, read-to-clear). */
int sharc_iir_accel_poll(void);
void sharc_iir_accel_wait(void);

/* After completion: writes the biquad states (D2, D1) of all channels back into their
 * coefficient buffers (IIRCTL1.IIR_SS) and polls until the save is over (IIR_DMACPL and
 * IIR_DMASVDk clear, HWR A-91). */
void sharc_iir_accel_save_state(void);

void sharc_iir_accel_stop(void);

/* Biquad cascade on the accelerator with the semantics of sharc_biquad_f in dsp.c: coef
 * per section b0, b1, b2, a1, a2; state per section s1, s2 (transposed direct form II),
 * updated. IEEE single precision, round to nearest even: bit-identical to sharc_biquad_f
 * for inputs whose intermediate results stay normal (the core flushes denormals). sections
 * 1..12. work: SHARC_IIR_ACCEL_F_WORK(sections) words. Returns 0 or -1. */
#define SHARC_IIR_ACCEL_CHUNK 64
#define SHARC_IIR_ACCEL_F_WORK(sections) (7 * (sections))
int sharc_biquad_accel_f(const float *x, float *y, int n, const float *coef, float *state,
                         int sections, float *work);

/* ---------------------------------------------------------------- FFT (HWR 7-3..7-29) */

/* FFT input or output TCB, ascending address order (HWR tables 3-21, 3-22): chain
 * pointer, base, length, count, modifier, index; chain pointer = address of the index word
 * (HWR 3-35). */
typedef struct sharc_fft_tcb {
    unsigned cp; /* CPIFFT/CPOFFT: next TCB, PCI (bit 19), COEFFSEL (bit 20, input only) */
    unsigned b;  /* IBFFT/OBFFT */
    unsigned l;  /* ILFFT/OLFFT */
    unsigned c;  /* ICFFT/OCFFT */
    unsigned m;  /* IMFFT/OMFFT */
    unsigned i;  /* IIFFT/OIFFT */
} sharc_fft_tcb;

/* Accelerator coefficient buffer (2n words, HWR 7-8): for k < n/2 the four words cos,
 * sin, -sin, cos of 2 pi k / n for the forward transform X[k] = sum x[j] exp(-2 pi i jk/n),
 * cos, -sin, sin, cos for the inverse (HWR 7-14), from a twiddle table made by
 * sharc_fft_twiddles(tw, n) (tw[2k] = cos, tw[2k+1] = -sin). */
void sharc_fft_accel_coefs(float *cf, const float *tw, int n, int inverse);

/* Starts one complex FFT of n points (16 <= n <= 256, a power of two: the small-FFT model,
 * HWR 7-22) from `in` to `out`, both interleaved re/im (2n words, packed, HWR 7-8), with
 * the coefficient buffer cf. Three TCBs (coefficients, input data, output) go in t[0..2]
 * and must stay untouched until completion. The transform is unscaled; an inverse needs a
 * 1/n scaling by the caller (HWR 7-14). Returns 0, or -1 for an unsupported n. */
int sharc_fft_accel_start(const float *in, float *out, int n, const float *cf,
                          sharc_fft_tcb *t);

/* Nonzero once the output DMA chain completed (FFTDMASTAT.ODMACHIRPT, read-to-clear). */
int sharc_fft_accel_poll(void);
void sharc_fft_accel_wait(void);
void sharc_fft_accel_stop(void);

/* Blocking small FFT: start, wait, stop. Returns 0 or -1. */
int sharc_fft_accel_f(const float *in, float *out, int n, const float *cf);

#endif
