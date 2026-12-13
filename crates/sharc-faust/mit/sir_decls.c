/* SPDX-License-Identifier: MIT */

#include <math.h>
typedef struct { float w[@words@]; } @name@;
void metadata@name@(MetaGlue* m);
int getSampleRate@name@(@name@* dsp);
int getNumInputs@name@(@name@* dsp);
int getNumOutputs@name@(@name@* dsp);
void classInit@name@(int sample_rate);
void instanceResetUserInterface@name@(@name@* dsp);
void instanceClear@name@(@name@* dsp);
void instanceConstants@name@(@name@* dsp, int sample_rate);
void instanceInit@name@(@name@* dsp, int sample_rate);
void init@name@(@name@* dsp, int sample_rate);
void buildUserInterface@name@(@name@* dsp, UIGlue* ui_interface);
void compute@name@(@name@* dsp, int count, FAUSTFLOAT** inputs, FAUSTFLOAT** outputs);
