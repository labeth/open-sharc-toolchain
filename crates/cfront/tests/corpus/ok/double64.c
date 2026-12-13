// OPTION: double64
#include <float.h>
_Static_assert(sizeof(double) == 2 && DBL_MANT_DIG == 53, "double64");
double pi = 3.14159265358979;
long double ld = 1.0L;
float f = 1.5;
double mix(float a, double b) { return a * b; }
