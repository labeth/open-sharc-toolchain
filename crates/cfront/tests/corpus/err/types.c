int x;
float x; // ERROR: conflicting types
long short int y; // ERROR: invalid combination
_Complex float z; // ERROR: complex types are not supported
int int w; // ERROR: invalid combination
unsigned float uf; // ERROR: invalid combination
_Sat int si; // ERROR: _Sat requires
void v; // ERROR: declared void
struct S { int a; int a; }; // ERROR: duplicate member
union U { int f[]; int g; }; // ERROR: flexible array member not at end
