// Open SPI-slave boot kernel for the ADSP-2146x (open-sharc-toolchain, MIT).
// SPDX-License-Identifier: MIT
//
// Written for this project from the public descriptions of the boot process: Loader and
// Utilities Manual ch. 5 (block format 5-23..5-28, FINAL_INIT 5-29..5-32) and ADSP-214xx HWR
// ch. 24 (SPI slave boot, 24-15..24-27) and appendix A (SPI and system registers).
//
// The boot DMA loads these 256 instructions to 0x8C000 (IVT_START_ADDRESS, HWR 24-27) and
// raises P1I; the RTI at the P1I vector returns into the kernel. The kernel then reads the
// block stream with SPI receive DMA into a bounce buffer inside its own (IVT) memory, and
// stores every block with core writes in the block's own address view, so blocks may start
// at any address and nothing outside the IVT area is touched except by the blocks themselves.
// FINAL_INIT reloads the IVT by DMA over the kernel and ends with the self-modifying sequence
// of loader manual listing 5-3: RTI at the P1I vector (placed there by the loader), then the
// loader's patch instruction at the reset vector, then the saved P1I instruction restored.
//
// External memory: blocks are stored with core writes, so external blocks need the external
// memory controller to be set up first (e.g. by an earlier INIT_L32 block to its IOP registers).

// IOP registers (HWR appendix A, SPI register list and SYSCTL)
.equ SYSCTL,  0x30024
.equ IISPI,   0x1080
.equ IMSPI,   0x1081
.equ CSPI,    0x1082
.equ SPIDMAC, 0x1084

// SPIDMAC bits (HWR table A-116)
.equ DMA_RX,      0x3          // SPIDEN | SPIRCV
.equ DMA_RX_INT,  0x7          // SPIDEN | SPIRCV | INTEN
.equ SPIDMAS_BIT, 15           // DMA in progress

.equ IMDW0_BIT, 9              // SYSCTL: block 0 internal memory data width 48 (PGR A-45)
// External memory: a block written to DDR2CTL0 (normally with DDR2PSS set) starts the DDR2
// power-up sequence (HWR table 4-14); before the next block the kernel waits for the
// controller to report it done (DDR2STAT0, HWR table A-24: DDR2CI = 1, DDR2PUA = 0, DDR2RS = 0,
// DDR2DLLCAL = 0, DDR2DLLCALDONE = 1). The mask/value may be overridden with -D.
.equ DDR2CTL0,  0x1812
.equ DDR2STAT0, 0x181E
#ifndef DDR2_WAIT_MASK
#define DDR2_WAIT_MASK 0x18D
#endif
#ifndef DDR2_WAIT_VALUE
#define DDR2_WAIT_VALUE 0x101
#endif

.equ P1I_BIT, 0x1000           // IRPTL/IMASK bit 12 (PGR table B-2, vector 0x30)
.equ IRPTEN,  0x1000           // MODE1 bit 12

// The IVT as normal words: 256 instructions = 384 words from 0x92000 (HWR 24-27, data sheet
// table 3). Scratch lives in the top of that area, above the kernel code (instruction offset
// 0xFA = normal word 0x92177): a 3-word header buffer and a 6-word bounce buffer (only odd
// starts, IOP/external addresses and padded last words use it).
.equ IVT_NW,   0x92000
.equ IVT_WORDS, 0x180
.equ HDR,      0x92177
.equ BOUNCE,   0x9217A
.equ CHUNK,    6              // multiple of 3 (two packed instructions) and of 2

.global ivt
.section .ivt
ivt:        nop;                // 0x00
            nop;
            nop;
final_top:  nop;                // 0x03: first instruction of the FINAL_INIT loop
reset_vec:  nop;                // 0x04: not executed at boot; the FINAL_INIT patch goes here
            jump start;         // 0x05: execution starts here after the boot interrupt

// Instructions 0x06-0x2F: jump table and subroutines (never fallen into).
// Block tags (manual table 5-12) -> handlers.
jtab:       jump final;                 // 0x0 FINAL_INIT
            jump zero_data;             // 0x1 ZERO_LDATA
            jump zero48;                // 0x2 ZERO_L48
            jump init16;                // 0x3 INIT_L16
            jump init32;                // 0x4 INIT_L32
            jump init48;                // 0x5 INIT_L48
            jump init64;                // 0x6 INIT_L64
            jump zero_data;             // 0x7 ZERO_EXT8 (32-bit words)
            jump zero_data;             // 0x8 ZERO_EXT16 (32-bit words)
            jump init32;                // 0x9 INIT_EXT8 (32-bit words)
            jump init32;                // 0xA INIT_EXT16 (32-bit words)
            jump next;                  // 0xB MULTI_PROC: single processor, ignored

// SPI receive DMA of R5 words to normal-word address R4, by polling (HWR 16-37, A-228):
// wait for the count to reach zero and the channel to go idle.
dma:        r6 = 0;
            dm(SPIDMAC) = r6;
            dm(IISPI) = r4;
            dm(CSPI) = r5;              // IMSPI = 1 is set once at start
            r6 = DMA_RX;
            dm(SPIDMAC) = r6;
dma_cnt:    r6 = dm(CSPI);
            r6 = pass r6;
            if ne jump dma_cnt;
dma_busy:   r6 = dm(SPIDMAC);
            btst r6 by SPIDMAS_BIT;
            if not sz jump dma_busy;
            rts;

// R5 words from the bounce buffer to normal words at I1
st32:       r6 = dm(i0, m6);
            r5 = r5 - 1, dm(i1, m6) = r6;
            if ne jump st32;
            rts;

// R5 payload words to short words at I1, low half first; R1 = shorts still to store
st16:       r6 = dm(i0, m6);
            r1 = r1 - 1, dm(i1, m6) = r6;
            if eq rts;
            r6 = lshift r6 by -16;
            r1 = r1 - 1, dm(i1, m6) = r6;
            if eq rts;
            r5 = r5 - 1;
            if ne jump st16;
            rts;
            .space 0x30 - (. - ivt)
p1i:        rti;                // 0x30: P1I (SPI) vector: return into the kernel
            .space 0x34 - 0x31

start:      imask = 0;          // no interrupts until FINAL_INIT
            r11 = dm(SYSCTL);   // kept for the FINAL_INIT patch (PM(I12,M13) = R11)
            r6 = 1;
            dm(IMSPI) = r6;
            .abi_exempt mconst, "boot kernel: sets the constant M registers";
            m5 = 0;
            m13 = 0;
            m6 = 1;
            m14 = 1;
            .abi_exempt_end;
            l0 = 0;
            l1 = 0;
            l4 = 0;
            l8 = 0;
            l9 = 0;
            l12 = 0;
            l13 = 0;
            r15 = 3;
            r10 = 0;                    // blocks to go before waiting for the DDR2 power-up

// ---- next block header: R0 = tag, R1 = count, R2 = address (manual 5-23) ----
next:       r10 = pass r10;
            if ne call ddr2_tick;
            r4 = HDR;
            r5 = 3;
            call dma;
            r0 = dm(HDR);
            r1 = dm(HDR + 1);
            r2 = dm(HDR + 2);
            r0 = pass r0;
            if lt jump halt;            // unknown tag
            r3 = 0xC;
            comp(r0, r3);
            if ge jump halt;
            m8 = r0;
            i8 = jtab;
            jump (m8, i8);              // jtab + tag
halt:       idle;                       // unknown tag: stop
            jump halt;

// ---- ZERO_LDATA: count words in the view of the address (data sheet table 3) ----
zero_data:  r1 = pass r1;
            if eq jump next;
            r3 = 0x200000;
            comp(r2, r3);
            if ge jump zd_go;           // external: normal words
            r3 = 0x100000;
            comp(r2, r3);
            if ge jump zd_go;           // short words: 16-bit stores
            r3 = 0x80000;
            comp(r2, r3);
            if ge jump zd_go;           // normal words
            r3 = 0x40000;
            comp(r2, r3);
            if lt jump zd_go;           // IOP space: normal words
            r2 = r2 + r2;               // long words: two normal words each
            r1 = r1 + r1;
zd_go:      i1 = r2;
            r4 = 0;
            lcntr = r1, do zd_loop until lce;   // one word a cycle: the host keeps sending
zd_loop:    dm(i1, m6) = r4;
            jump next;

// ---- ZERO_L48: count 48-bit words ----
zero48:     r1 = pass r1;
            if eq jump next;
            i9 = r2;
            r4 = 0;
            px1 = r4;
            px2 = r4;
            lcntr = r1, do z48_loop until lce;
z48_loop:   pm(i9, m14) = px;
            jump next;

// ---- INIT blocks ----
// Where the payload maps word for word onto normal words of internal memory, it is received
// by DMA straight into place, so the SPI stream sees no gaps longer than a header. Other
// payload (IOP or external addresses, odd short/instruction starts, the last padded word or
// instruction) goes through the bounce buffer and core stores: R7 = payload words,
// I13 = store routine.
init32:     r3 = 0x80000;
            comp(r2, r3);
            if lt jump slow32;          // IOP space
            r3 = 0x100000;
            comp(r2, r3);
            if ge jump slow32;          // short-word or external address
            r4 = pass r2;
            r5 = pass r1;
            call dma;
            jump next;
slow32:     r3 = DDR2CTL0;
            comp(r2, r3);
            if eq r10 = r15 - 1;        // 2: wait before the block after the padding block
            i1 = r2;
            r7 = pass r1;
            i13 = st32;
            jump stream;
init64:     r4 = r2 + r2;               // long word L = normal words 2L (low), 2L+1 (high)
            r5 = r1 + r1;
            call dma;
            jump next;
init16:     btst r2 by 0;
            if not sz jump slow16;      // odd short-word start
            r5 = lshift r1 by -1;       // whole payload words
            r5 = pass r5;
            if eq jump slow16;
            r4 = lshift r2 by -1;       // short address s = normal word s/2, low half first
            call dma;
            r2 = r2 + r5;
            r2 = r2 + r5;
            r1 = r1 - r5;
            r1 = r1 - r5;
            if eq jump next;
slow16:     i1 = r2;                    // short words, two per payload word (5-27)
            r7 = r1 + 1;
            r7 = lshift r7 by -1;
            i13 = st16;
            jump stream;
init48:     btst r2 by 0;
            if not sz jump slow48;      // odd offset in the block: pairs straddle columns
            r5 = lshift r1 by -1;       // whole instruction pairs
            r5 = pass r5;
            if eq jump slow48;
            r3 = 0x1FFFF;               // block bases are multiples of 0x20000 (table 3)
            r6 = r2 and r3;             // offset in block (even)
            r3 = r2 - r6;               // block base B
            r4 = lshift r6 by -1;
            r6 = r4 + r4;
            r4 = r4 + r6;
            r4 = r4 + r3;               // normal word B + offset * 3/2 (HWR 24-27)
            r6 = r5 + r5;
            r5 = r6 + r5;               // 3 words per pair
            call dma;
            r6 = lshift r1 by -1;
            r6 = r6 + r6;               // instructions stored
            r2 = r2 + r6;
            r1 = r1 - r6;
            if eq jump next;
slow48:     i9 = r2;                    // instructions, two per three payload words (5-26)
            r7 = r1 + 1;
            r7 = lshift r7 by -1;
            r6 = r7 + r7;
            r7 = r6 + r7;
            i13 = st48;

stream:     r7 = pass r7;
            if eq jump next;
chunk:      r5 = CHUNK;
            comp(r7, r5);
            if lt r5 = pass r7;         // R5 = min(remaining, CHUNK)
            r7 = r7 - r5;
            r4 = BOUNCE;
            call dma;
            i0 = BOUNCE;
            call (m13, i13);            // M13 = 0
            r7 = pass r7;
            if ne jump chunk;
            jump next;

// R5 payload words (triples) to instructions at I9; R1 = instructions still to store.
// Triple w0 w1 w2 holds A = w1[15:0]:w0 and B = w2:w1[31:16] (manual table 5-13). A 48-bit
// store of PX writes PX bits 63..16 (PGR 2-11): PX2 = bits 47..16, PX1 = bits 15..0 << 16.
st48:       r6 = dm(i0, m6);            // w0
            r8 = dm(i0, m6);            // w1
            r12 = dm(i0, m6);           // w2
            r13 = lshift r8 by 16;
            r14 = lshift r6 by -16;
            r13 = r13 or r14;
            px2 = r13;
            r14 = lshift r6 by 16;
            px1 = r14;
            r1 = r1 - 1, pm(i9, m14) = px;
            if eq rts;
            px2 = r12;
            r14 = lshift r8 by -16;
            r14 = lshift r14 by 16;
            px1 = r14;
            r1 = r1 - 1, pm(i9, m14) = px;
            if eq rts;
            r5 = r5 - r15;
            if ne jump st48;
            rts;

// After the DDR2CTL0 block comes the loader's padding block (received by DMA while the
// controller powers up); before the block after it, wait for the power-up sequence and DLL
// calibration to complete.
ddr2_tick:  r10 = r10 - 1;
            if ne rts;
ddr2_wait:  r6 = dm(DDR2STAT0);
            r3 = DDR2_WAIT_MASK;
            r6 = r6 and r3;
            r3 = DDR2_WAIT_VALUE;
            comp(r6, r3);
            if ne jump ddr2_wait;
            r10 = 0;
            rts;

// ---- FINAL_INIT (manual 5-29..5-32) ----
// R1/R2 = the saved instruction for the P1I vector (header count = 16 LSBs << 16, address =
// 32 MSBs), i.e. exactly PX1/PX2 for a 48-bit store.
final:      px1 = r1;
            px2 = r2;
            i8 = p1i;                   // the restore instruction stores PX at the P1I vector
            r9 = 0xB16B0000;            // "PM(0, I8) = PX" (0xB16B00000000) for the patch to store
            i4 = reset_vec;             // the patch "DM(I4, M5) = R9" overwrites itself
            i12 = SYSCTL;               // and "PM(I12, M13) = R11" restores SYSCTL
            r6 = bset r11 by IMDW0_BIT; // block 0 data accesses 48 bits wide, so that the
            dm(SYSCTL) = r6;            // patch's DM store of R9 writes an instruction (5-30)
            r6 = 0;
            dm(SPIDMAC) = r6;
            r6 = IVT_NW;
            dm(IISPI) = r6;             // IMSPI is still 1
            r6 = IVT_WORDS;
            dm(CSPI) = r6;
            r9 = pass r9;               // AZ = 0: the loop below must not end yet
            do reset_vec until eq;      // loop end = reset vector; the patch sets AZ
            // The patch rewrites its own address. The instructions after it are in the pipeline
            // by then, and a loop of one instruction ends after three more passes (PGR 4-58):
            // all of them would run the old word, and the P1I vector would keep its RTI. With
            // the NOP in front (EE-345 listing 7) the last pass fetches the new word.
            pcstk = final_top;
            bit clr irptl P1I_BIT;
            bit set imask P1I_BIT;
            bit set mode1 IRPTEN;
            flush cache;
            r6 = DMA_RX_INT;
            dm(SPIDMAC) = r6;           // the last DMA overwrites this code with the IVT
            jump final_top (db);
            idle;                       // P1I at DMA end: RTI (new IVT) returns to final_top
            imask = 0;
kernel_end:
