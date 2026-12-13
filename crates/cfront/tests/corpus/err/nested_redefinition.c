/* A tag redefined inside its own body (fuzz artifact crash-e67bcaab, CI run 46100803419): the
   inner definition made the outer type contain itself through an anonymous member, and
   member lookup recursed without end. */
union v { int i;
    union v { int j; struct { unsigned t : 4; } bits; };   // ERROR: nested redefinition of 'v'
};
struct s { struct s { int k; } m; };                        // ERROR: nested redefinition of 's'
