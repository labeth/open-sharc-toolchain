// One example per instruction type and addressing form, written for this repository to cover
// the same encodings as the instruction-type list of the SHARC Programming Reference, ch. 9.
// Section A: the disassembly of the assembled word must equal the line (modulo spacing, case
// and number base). Section B (after "// B"): lines with program labels or user constants;
// must assemble.
R2=BSET R9 BY R3, DM(I1,M2)=R8, PM(I8,M14)=R10;
R11=DM(I3,M6);
IF MV R10=SAT MRF (UI);
R1=R4-R9, DM(I2,M5)=ASTATx;
IF NOT SV F3=CLIP F5 BY F12, F9=PM(I13,M10);
IF NOT SV F3=CLIP F5 BY F12, F9=PM(I10,M10);
IF FLAG0_IN F4=F9*F2, F13=PM(I14,5);
R5=R8 AND R2, DM(3,I6)=R14;
If FLAG0_IN F6=F0*F11, F2=PM(I12,7);
IF TF MRF=R7*R1(SSFR), M2=R13;
LCNTR=L3;
IF GT R9 = LSHIFT R1 BY 0x6, DM(I5,M3)=R12;
IF NOT SZ R7 = FEXT R10 BY 12:6;
R14 = LSHIFT R3 BY 0x2, F6=DM(I2,M0);
IF NOT FLAG2_IN R8=R1*R5(SUF), MODIFY(I13,M9);
IF FLAG2_IN R8=R1*R5(SUF), I11 = MODIFY(I13,M9);
IF NOT LCE MODIFY(I5,M7);
IF NOT LCE I2 = MODIFY(I5,M7);
MODIFY(I12,M13);
I8 = MODIFY(I14,M11);
I6 = MODIFY(I1,M4);
IF AV JUMP(PC,0x0058) (LA);
JUMP (PC,5) (DB,CI);
JUMP(M10,I9), R3=R3-1;
IF EQ CALL(PC,9)(DB), ELSE R2=R2-1;
IF TF JUMP(M12, I10), ELSE R4=DM(I3, M2);
IF TF JUMP(M9,I15), ELSE R11=DM(I7,M6);
RTI, R0=R7 XOR R4;
IF ge RTS(DB);
IF sz RTS, ELSE R5=LSHIFT R2 BY R9;
LCNTR=R3, DO (PC,11) UNTIL LCE;
DO (PC,4) UNTIL AC;
LCNTR=PM(0x91200);
DM(18,I3)=TCOUNT;
DM(I6,M5)=27051;
ASTATx=0x4;
FLUSH CACHE;
BIT SET MODE1 0x00001000;
BIT TST STKYx 0x00000010;
MODIFY (I6, 1025);
I5 = MODIFY (I7,0x2F0);
I4 = BITREV (I0,57);
I9 =BITREV(I14,0x40);
PUSH  LOOP ,PUSH   STS ,  PUSH PCSTK ,   FLUSH CACHE ;
PUSH STS, PUSH PCSTK;
POP LOOP, FLUSH CACHE;
NOP ;
IDLE ;
EMUIDLE ;
RFRAME ;
R7=FADDR;
R12=DADDR;
// B
I13 = MODIFY (I13,0x3);
I6 = MODIFY(I6,M1); /* the same word as MODIFY(I6,M1) */;
CALL setup (DB);           /* setup is a program label */
LCNTR=64, DO peak UNTIL LCE;        /* peak is a program label */
DO done UNTIL FLAG1_IN;        /* done is a program label */
DM(saved)=MODE2;          /* saved is a program label */
USTAT2=PM(base,I11);            /* "base" is a user-defined constant */
PM(I10,M8)=limit;           /* limit is a user-defined constant */
M12=step;      /* step is a user-defined constant */
BITREV (I3, span);
CJUMP        handler              (DB) ;
x:R4=FADDR;
