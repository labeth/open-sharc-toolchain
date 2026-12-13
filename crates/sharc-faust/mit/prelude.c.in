/* SPDX-License-Identifier: MIT */

/* ---- faust2sharc prelude (MIT, this repository) ---- */
#define FAUSTFLOAT float
/* The UI and metadata interfaces of Faust's C output, declared from the calls it makes. */
typedef struct {
    void *uiInterface;
    void (*openTabBox)(void *ui, const char *label);
    void (*openHorizontalBox)(void *ui, const char *label);
    void (*openVerticalBox)(void *ui, const char *label);
    void (*closeBox)(void *ui);
    void (*addButton)(void *ui, const char *label, FAUSTFLOAT *zone);
    void (*addCheckButton)(void *ui, const char *label, FAUSTFLOAT *zone);
    void (*addVerticalSlider)(void *ui, const char *label, FAUSTFLOAT *zone, FAUSTFLOAT init,
                              FAUSTFLOAT min, FAUSTFLOAT max, FAUSTFLOAT step);
    void (*addHorizontalSlider)(void *ui, const char *label, FAUSTFLOAT *zone, FAUSTFLOAT init,
                                FAUSTFLOAT min, FAUSTFLOAT max, FAUSTFLOAT step);
    void (*addNumEntry)(void *ui, const char *label, FAUSTFLOAT *zone, FAUSTFLOAT init,
                        FAUSTFLOAT min, FAUSTFLOAT max, FAUSTFLOAT step);
    void (*addHorizontalBargraph)(void *ui, const char *label, FAUSTFLOAT *zone, FAUSTFLOAT min,
                                  FAUSTFLOAT max);
    void (*addVerticalBargraph)(void *ui, const char *label, FAUSTFLOAT *zone, FAUSTFLOAT min,
                                FAUSTFLOAT max);
    void (*declare)(void *ui, FAUSTFLOAT *zone, const char *key, const char *value);
} UIGlue;
typedef struct {
    void *metaInterface;
    void (*declare)(void *meta, const char *key, const char *value);
} MetaGlue;
/* Integer max and min, which Faust's C output calls and its architecture files define. */
static inline int max(int a, int b) { return a < b ? b : a; }
static inline int min(int a, int b) { return a < b ? a : b; }
/* ---- Faust output ---- */
