void f(int x) {
    continue; // ERROR: continue statement not within a loop
    case 1: ; // ERROR: 'case' label not within a switch
    switch (1.0) { } // ERROR: switch quantity not an integer
    switch (x) { default: ; default: ; } // ERROR: multiple default labels
    if (x) goto missing; // ERROR: label 'missing' used but not defined
dup: ;
dup: ; // ERROR: duplicate label
    int y; int y; // ERROR: redeclaration of 'y'
    struct T t; // ERROR: storage size of 't' isn't known
}
int g(int a, ...) { return 0; }
void h(void) { __builtin_va_list ap; __builtin_va_start(ap, 0); } // ERROR: fixed arguments
