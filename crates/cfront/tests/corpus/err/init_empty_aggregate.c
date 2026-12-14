/* Brace elision into aggregates without elements (fuzz artifact timeout-7b90586a, CI run
   46083136990): each entry is reported and skipped instead of looping. A member of incomplete
   type is not a member (REQ-TC-924), so it takes no initializer. */
struct p { };
struct r { struct p tl, br; };
static struct r r1 = { .br = 1 };  // ERROR: initializer for an aggregate without elements
struct s { struct q m; };          // ERROR: field has incomplete type
static struct s s1 = { .m = 1 };   // ERROR: unknown field 'm' specified in initializer
