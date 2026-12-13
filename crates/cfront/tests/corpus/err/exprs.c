struct S { int a; } s;
int *p;
float f;
void fn(void) {
    s + 1; // ERROR: invalid operands to binary +
    f % 2; // ERROR: invalid operands to binary %
    *f; // ERROR: invalid type argument of unary '*'
    s.zz; // ERROR: has no member named 'zz'
    p->a; // ERROR: invalid type argument of '->'
    &1; // ERROR: lvalue required as unary '&'
    (struct S)1; // ERROR: conversion to non-scalar type
    p = f; // ERROR: incompatible types in assignment
    fn(1); // ERROR: function call expects 0 argument(s), 1 given
    (float *)f; // ERROR: invalid cast between pointer and non-integer
    _Generic(1, float: 2); // ERROR: not compatible with any association
    __builtin_va_arg(p, int); // ERROR: lvalue of type 'va_list'
}
