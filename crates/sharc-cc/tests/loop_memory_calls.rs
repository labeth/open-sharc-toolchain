// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Loop memory promotion across libm calls: the `<math.h>` functions are declared
//! `__attribute__((const))`, their calls carry `call.nomem`, and a loop that calls `sinf`
//! keeps its struct state in registers. The results are bit-identical to the same loop with
//! a volatile access that blocks the promotion (same libm calls in the same order).

mod simrun;

fn src(block: bool) -> String {
    let barrier = if block { "(void)guard;" } else { "" };
    format!(
        r#"
#include <math.h>
typedef struct {{ float ph, inc, g, y; int n; }} osc_t;
osc_t o = {{0.0f, 0.03125f, 0.75f, 0.0f, 0}};
volatile int guard;
float out[64];

void run(osc_t *s, float *dst, int n)
{{
    for (int i = 0; i < n; i++) {{
        {barrier}
        s->ph = s->ph + s->inc;
        if (s->ph > 3.0f)
            s->ph = s->ph - 6.0f;
        s->y = s->g * sinf(s->ph) + 0.5f * s->y;
        s->n = s->n + 1;
        dst[i] = s->y + cosf(s->ph);
    }}
}}

int main(void)
{{
    run(&o, out, 60);
    out[60] = o.ph;
    out[61] = o.y;
    out[62] = (float)o.n;
    return 9;
}}
"#
    )
}

fn outputs(src: &str) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program(&[("osc.c", src)]).unwrap();
    assert_eq!(code, 9);
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..64).map(|k| s.read_dm32(a + k).unwrap()).collect()
}

/// Calls and memory accesses of one block.
fn calls_and_accesses(b: &sir::BlockData) -> (usize, usize) {
    let count = |p: &dyn Fn(&sir::Inst) -> bool| b.insts.iter().filter(|i| p(i)).count();
    (
        count(&|i| i.op == sir::Opcode::Call),
        count(&|i| matches!(i.op, sir::Opcode::Load | sir::Opcode::Store)),
    )
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-143
#[test]
fn libm_calls_keep_struct_state_in_registers() {
    let o = sharc_cc::driver::Opts::default();
    let m = sharc_cc::c_to_sir(&src(false), "osc.c", &o).unwrap();
    let f = m.func("_run").unwrap();
    let calls: Vec<&sir::Inst> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == sir::Opcode::Call)
        .collect();
    assert!(!calls.is_empty(), "{f}");
    assert!(calls.iter().all(|i| i.flags.nomem), "{f}");
    // `dst` may point into `*s`, so the loop is versioned on that: its promoted copy keeps
    // only the output store in the body (the block with both calls); the other copy is the
    // unpromoted fallback.
    let promoted = f.blocks.iter().any(|b| calls_and_accesses(b) == (2, 1));
    assert!(promoted, "{f}");
    assert_eq!(outputs(&src(false)), outputs(&src(true)));
}
