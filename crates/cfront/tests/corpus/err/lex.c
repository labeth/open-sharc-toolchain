int a = 1.2.3; // ERROR: invalid numeric constant
int b = 0x; // ERROR: invalid integer constant
int c = 1 $$ 2;
int d = 99999999999999999999; // ERROR: too large
char e = '';  // ERROR: empty character constant
int f = 12abc; // ERROR: invalid suffix
