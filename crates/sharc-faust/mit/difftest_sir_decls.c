/* SPDX-License-Identifier: MIT */

#include <math.h>
typedef struct { float w[@words@]; } @name@;
void init@name@(@name@* dsp, int sample_rate);
void instanceClear@name@(@name@* dsp);
void buildUserInterface@name@(@name@* dsp, UIGlue* ui_interface);
void compute@name@(@name@* dsp, int count, FAUSTFLOAT** inputs, FAUSTFLOAT** outputs);
