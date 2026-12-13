#define F(a, b) a + b
int x = F(1); // ERROR: passed 1 arguments, but takes 2
#if 1 +
#endif
// ERROR: expected value in preprocessor expression
#error custom failure // ERROR: #error custom failure
#include "does_not_exist.h" // ERROR: file not found
