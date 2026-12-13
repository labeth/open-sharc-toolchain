typedef int T;
typedef T *TP;
typedef int (*cmp_fn)(const void *, const void *);
typedef struct node node_t;
struct node { node_t *left, *right; T key; };
extern int ext_var;
extern int ext_arr[];
int ext_arr[4];
static int internal(void);
static int internal(void) { return 1; }
int proto(int, char *, ...);
int noproto();
int noproto(a) int a; { return a; }
void shadow(void) { T T = 1; T++; { typedef char T; T c = 'x'; (void)c; } }
int arr_param(int a[static 4], const int n[]) { return a[0] + n[1]; }
inline int il(int x) { return x + 1; }
_Noreturn void stop(void);
_Alignas(4) int al;
_Thread_local int tls;
enum color { RED, GREEN = 5, BLUE };
enum color col = BLUE;
_Static_assert(BLUE == 6, "enum");
enum { BIG = 0xffffffff } big_enum;
void (*handlers[4])(int);
char *const cpa[2] = { 0, 0 };
const volatile int cv;
int implicit_call(void) { return undeclared_fn(1); }
int __attribute__((section("seg_dmda"), aligned(2), unused)) attr_var;
int f_ret_ptr_to_arr(void) { static int x[3]; int (*p)[3] = &x; return (*p)[1]; }
typedef void fn_t(int);
fn_t fdecl;
void fdecl(int x) { (void)x; }
struct incomplete *iptr;
int vla_free[] = { 1, 2 };
