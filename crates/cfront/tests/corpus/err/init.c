int a[2] = { [5] = 1 }; // ERROR: exceeds array bounds
struct P { int x; } p = { .y = 1 }; // ERROR: unknown field 'y'
int local(void) { return 1; }
int n = local(); // ERROR: not constant
int arr[3] = 5; // ERROR: array initializer must be
typedef int T = 1; // ERROR: is initialized
