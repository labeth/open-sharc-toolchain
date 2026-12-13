/* SPDX-License-Identifier: MIT
 * Test-only subset of the ADSP-2146x register definitions the libsharc-rt accelerator drivers
 * (accel.c) and their simulator tests use: register addresses and bit fields from the ADSP-214xx
 * SHARC Processor Hardware Reference rev 1.1 (appendix B and the accelerator chapters) and the
 * SHARC Processor Programming Reference rev 2.4. A full register header is supplied by the user
 * of the toolchain (<adsp2146x.h> on the include path); this one has the same names and values,
 * with comments in our own words. */
#ifndef ADSP2146X_DEFS_H
#define ADSP2146X_DEFS_H

#define PMCTL1                   0x02001 /* power and clock control word 1; reset 0; HWR p. B-1 */
#define FFTCTL2                  0x0530C /* FFT channel setup; reset 0x0; HWR p. B-23 */
#define IIFFT                    0x05310 /* FFT DMA in: index; reset 0x0; HWR p. B-23 */
#define IMFFT                    0x05311 /* FFT DMA in: step; reset 0x0; HWR p. B-23 */
#define ICFFT                    0x05312 /* FFT DMA in: count; reset 0x0; HWR p. B-23 */
#define ILFFT                    0x05313 /* FFT DMA in: circular length; reset 0x0; HWR p. B-23 */
#define IBFFT                    0x05314 /* FFT DMA in: circular base; reset 0x0; HWR p. B-23 */
#define CPIFFT                   0x05315 /* FFT DMA in: chain pointer; reset 0x0; HWR p. B-23 */
#define OIFFT                    0x05318 /* FFT DMA out: index; reset 0x0; HWR p. B-23 */
#define OMFFT                    0x05319 /* FFT DMA out: step; reset 0x0; HWR p. B-23 */
#define OCFFT                    0x0531A /* FFT DMA out: count; reset 0x0; HWR p. B-23 */
#define OLFFT                    0x0531B /* FFT DMA out: circular length; reset 0x0; HWR p. B-23 */
#define OBFFT                    0x0531C /* FFT DMA out: circular base; reset 0x0; HWR p. B-23 */
#define CPOFFT                   0x0531D /* FFT DMA out: chain pointer; reset 0x0; HWR p. B-23 */
#define FFTDMASTAT               0x05320 /* FFT DMA state; reset 0x0; HWR p. B-23 */
#define FIRCTL1                  0x05000 /* FIR unit setup; reset 0x0; HWR p. B-23 */
#define FIRDMASTAT               0x05001 /* FIR DMA state; reset 0x0; HWR p. B-23 */
#define FIRCTL2                  0x05010 /* FIR per-channel setup; reset 0x0; HWR p. B-24 */
#define IIFIR                    0x05011 /* FIR samples in: index; reset 0x0; HWR p. B-24 */
#define IMFIR                    0x05012 /* FIR samples in: step; reset 0x0; HWR p. B-24 */
#define ICFIR                    0x05013 /* FIR samples in: count; reset 0x0; HWR p. B-24 */
#define IBFIR                    0x05014 /* FIR samples in: base; reset 0x0; HWR p. B-24 */
#define OIFIR                    0x05015 /* FIR samples out: index; reset 0x0; HWR p. B-24 */
#define OMFIR                    0x05016 /* FIR samples out: step; reset 0x0; HWR p. B-24 */
#define OCFIR                    0x05017 /* FIR samples out: count; reset 0x0; HWR p. B-24 */
#define OBFIR                    0x05018 /* FIR samples out: base; reset 0x0; HWR p. B-24 */
#define CIFIR                    0x05019 /* FIR taps: index; reset 0x0; HWR p. B-24 */
#define CMFIR                    0x0501A /* FIR taps: step; reset 0x0; HWR p. B-24 */
#define CCFIR                    0x0501B /* FIR taps: count; reset 0x0; HWR p. B-24 */
#define CPFIR                    0x0501C /* FIR channel chain pointer; reset 0x0; HWR p. B-24 */
#define IIRCTL1                  0x05200 /* IIR unit setup; reset 0x0; HWR p. B-24 */
#define IIRDMASTAT               0x05201 /* IIR DMA state; reset 0x0; HWR p. B-24 */
#define IIRCTL2                  0x05210 /* IIR per-channel setup; reset 0x0; HWR p. B-24 */
#define IIIIR                    0x05211 /* IIR samples in: index; reset 0x0; HWR p. B-25 */
#define IMIIR                    0x05212 /* IIR samples in: step; reset 0x0; HWR p. B-25 */
#define ICIIR                    0x05213 /* IIR samples in: count; reset 0x0; HWR p. B-25 */
#define IBIIR                    0x05214 /* IIR samples in: base; reset 0x0; HWR p. B-25 */
#define OIIIR                    0x05215 /* IIR samples out: index; reset 0x0; HWR p. B-25 */
#define OMIIR                    0x05216 /* IIR samples out: step; reset 0x0; HWR p. B-25 */
#define OCIIR                    0x05217 /* IIR samples out: count; reset 0x0; HWR p. B-25 */
#define OBIIR                    0x05218 /* IIR samples out: base; reset 0x0; HWR p. B-25 */
#define CIIIR                    0x05219 /* IIR coefficients: index; reset 0x0; HWR p. B-25 */
#define CMIIR                    0x0521A /* IIR coefficients: step; reset 0x0; HWR p. B-25 */
#define CCIIR                    0x0521B /* IIR coefficients: count; reset 0x0; HWR p. B-25 */
#define CPIIR                    0x0521C /* IIR channel chain pointer; reset 0x0; HWR p. B-25 */
#define PMCTL1_ACCOFF                    0x00010000 /* gate off the accelerator clock */
#define PMCTL1_ACCSEL                    0x00060000 /* which accelerator is connected */
#define PMCTL1_ACCSEL_SHIFT              17
#define FFTCTL1_FFT_RST                  0x00000001 /* hold the FFT unit in reset */
#define FFTCTL1_FFT_EN                   0x00000002 /* FFT unit on */
#define FFTCTL1_FFT_START                0x00000004 /* FFT start */
#define FFTCTL1_FFT_DMAEN                0x00000008 /* FFT DMA on */
#define FFTCTL2_FFT_CPACKIN              0x00000002 /* packed complex input (short transforms) */
#define FFTCTL2_FFT_CPACKOUT             0x00000004 /* packed complex output (short transforms) */
#define FFTCTL2_FFT_LOG2VDIM             0x00000078 /* log2 of the column count */
#define FFTCTL2_FFT_LOG2VDIM_SHIFT       3
#define FFTCTL2_VDIM                     0x00000F80 /* column count / 16 */
#define FFTCTL2_VDIM_SHIFT               7
#define FFTDMASTAT_ODMACHIRPT            0x00000020 /* output DMA interrupt pending */
#define FIRCTL1_FIR_EN                   0x00000001 /* FIR unit on */
#define FIRCTL1_FIR_DMAEN                0x00000100 /* FIR DMA on */
#define FIRCTL1_FIR_CAI                  0x00000200 /* step through channels automatically */
#define FIRCTL1_FIR_CCINTR               0x00000800 /* interrupt after each channel */
#define FIRCTL1_FIR_FXD                  0x00001000 /* fixed-point mode */
#define FIRCTL1_FIR_TC                   0x00002000 /* signed input in fixed-point mode */
#define FIRCTL1_FIR_RND                  0x0001C000 /* float rounding mode */
#define FIRCTL2_TAPLEN_SHIFT             0
#define FIRCTL2_WINDOW_SHIFT             14
#define FIRCTL2_FIR_RATIO                0x0E000000 /* resampling ratio */
#define FIRCTL2_FIR_SRCEN                0x20000000 /* resampling on */
#define FIRCTL2_FIR_UPSAMP               0x40000000 /* upsample (else downsample) */
#define FIRDMASTAT_FIR_DMAACDONE         0x00000040 /* every channel finished (clears when read) */
#define IIRCTL1_IIR_EN                   0x00000001 /* IIR unit on */
#define IIRCTL1_IIR_NCH                  0x0000003E /* channel count minus one */
#define IIRCTL1_IIR_NCH_SHIFT            1
#define IIRCTL1_IIR_DMAEN                0x00000100 /* IIR DMA on */
#define IIRCTL1_IIR_CAI                  0x00000200 /* step through channels automatically */
#define IIRCTL1_IIR_SS                   0x00000400 /* write biquad state back to memory */
#define IIRCTL1_IIR_CCINTR               0x00000800 /* interrupt after each channel */
#define IIRCTL1_IIR_FORTYBIT             0x00001000 /* 40-bit float mode */
#define IIRCTL1_IIR_RND                  0x0001C000 /* float rounding mode */
#define IIRCTL2_IIR_BIQUADS_SHIFT        0
#define IIRCTL2_IIR_WINDOW_SHIFT         14
#define IIRDMASTAT_IIR_DMACPL            0x00000001 /* chain pointer being loaded */
#define IIRDMASTAT_IIR_DMASVDk           0x00000010 /* biquad state being saved */
#define IIRDMASTAT_IIR_DMAACDONE         0x00000040 /* every channel finished (clears when read) */
#define pPMCTL1                  ((volatile unsigned int *)0x02001)
#define pFFTCTL1                 ((volatile unsigned int *)0x05300)
#define pFFTCTL2                 ((volatile unsigned int *)0x0530C)
#define pCPIFFT                  ((volatile unsigned int *)0x05315)
#define pCPOFFT                  ((volatile unsigned int *)0x0531D)
#define pFFTDMASTAT              ((volatile unsigned int *)0x05320)
#define pFIRCTL1                 ((volatile unsigned int *)0x05000)
#define pFIRDMASTAT              ((volatile unsigned int *)0x05001)
#define pCPFIR                   ((volatile unsigned int *)0x0501C)
#define pIIRCTL1                 ((volatile unsigned int *)0x05200)
#define pIIRDMASTAT              ((volatile unsigned int *)0x05201)
#define pCPIIR                   ((volatile unsigned int *)0x0521C)

#endif
