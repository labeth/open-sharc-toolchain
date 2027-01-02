// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `-mcpu=adsp-2137x`: the objects and programs of the ADSP-21371, the instructions and
//! accesses it does not have, and the pragmas and options that come with it.

use sharc_cc::driver::{assemble, link, parse_args, to_asm, Opts};

// TRLC-LINKS: REQ-TC-052, REQ-TC-414
#[test]
fn unsigned_predicate_counts_need_a_proven_bound() {
    let opts = parse_args(&["-mcpu=adsp-21371".into(), "-Os".into()]).unwrap();
    let ends = ["i!=32", "i<32"];
    let seeds = [("0u", true), ("0x80000000u", false)];
    for (end, (seed, exact)) in ends.iter().flat_map(|e| seeds.map(|s| (e, s))) {
        let src = format!(
            "float count(unsigned bits) {{
            unsigned n = {seed};
            for (unsigned i=0; {end}; ++i) n += (bits & (1u << i)) != 0;
            return (float)n;
        }}"
        );
        let asm = to_asm(&src, "count.c", &opts).unwrap();
        let conversion = asm.lines().find(|s| s.contains("FLOAT")).unwrap();
        assert_eq!(!conversion.contains(" BY "), exact, "{asm}");
    }
    let src = "void fill(float *out) {
        for (unsigned i=0; i!=257; ++i) out[i] = (float)i;
    }";
    let asm = to_asm(src, "fill.c", &opts).unwrap();
    let conversion = asm.lines().find(|s| s.contains("FLOAT")).unwrap();
    assert!(!conversion.contains(" BY "), "{asm}");
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn size_word_address_and_low_mask() {
    let src = r#"
        __pm unsigned table[16];
        volatile unsigned result[5];
        void setup(unsigned bits) {
            result[0] = ((unsigned)&table[8] + 3u) & 0x7ffffu;
            result[1] = (unsigned)&table[2] + 5u;
            result[2] = bits & 0x7fffffffu;
            result[3] = bits & 0x705ffu;
            result[4] = bits * 8u;
        }"#;
    let main = r#"
        void setup(unsigned);
        extern volatile unsigned result[5];
        int main(void) { setup(0xdeadbeefu); return 0; }"#;
    let opts = parse_args(&["-mcpu=adsp-21371".into(), "-Os".into()]).unwrap();
    let asm = to_asm(src, "setup.c", &opts).unwrap();
    assert!(
        asm.contains("_table + 11") && asm.contains("BY 0:19"),
        "{asm}"
    );
    let (_, _, sim, exe) =
        sharc_bench::simrun::run_c_program_opts(&[("setup.c", src), ("main.c", main)], &opts)
            .unwrap();
    let addr = |name: &str| exe.symbols.iter().find(|s| s.name == name).unwrap().value;
    let table = addr("_table");
    let result = addr("_result");
    let expected = [
        (table + 11) & 0x7ffff,
        table + 7,
        0x5eadbeef,
        0xdeadbeef & 0x705ff,
        0xf56df778,
    ];
    for (i, word) in expected.into_iter().enumerate() {
        assert_eq!(sim.read_dm32(result + i as u32).unwrap(), word);
    }
}

// TRLC-LINKS: REQ-TC-133
#[test]
fn countdown_reloads_decrements_and_expires() {
    let row = "typedef struct { float a,b,threshold,reset,release; int ticks; } Row;";
    let update = format!(
        "{row}{}",
        "
        void update(Row *r, int *count, float *y, int n) {
            for(int i=0;i<n;i++) {
                float v = r[i].a > 0 ? r[i].a * r[i].b : r[i].b - r[i].a;
                float z = 0; int h=count[i];
                if (v > r[i].threshold) { z = r[i].reset; h = r[i].ticks; }
                else if(h>0) h--;
                else z = r[i].release;
                count[i]=h; y[i]=z;
            }
        }"
    );
    let main = format!(
        "{row}{}",
        "
        void update(Row*,int*,float*,int);
        Row r[]={{2,3,5,7,9,8},{-1,3,4,1,2,3},{2,1,5,4,6,8},{-1,1,3,5,7,9}};
        int h[]={1,2,0,-3}; float y[4];
        int main(void){
            update(r,h,y,4);
            return h[0]==8 && y[0]==7 && h[1]==1 && y[1]==0 &&
                   h[2]==0 && y[2]==6 && h[3]==-3 && y[3]==7;
        }"
    );
    for cpu in ["21371", "21489"] {
        let opts = parse_args(&[
            format!("-mcpu=adsp-{cpu}"),
            "-O2".into(),
            "-finternal-pointers".into(),
        ])
        .unwrap();
        let asm = to_asm(&update, "update.c", &opts).unwrap();
        assert!(
            asm.lines()
                .any(|l| l.contains("IF LE R") && l.contains("M(")),
            "{asm}"
        );
        let (result, ..) = sharc_bench::simrun::run_c_program_opts(
            &[("main.c", &main), ("update.c", &update)],
            &opts,
        )
        .unwrap();
        assert_eq!(result, 1, "{cpu}");
    }
}

// TRLC-LINKS: REQ-TC-133
#[test]
fn threshold_loads_keep_the_unselected_pointer_untouched() {
    let select = "float high(float a,float b,float *p){ return a>b ? p[2] : b; }
                  float low(float a,float b,float *p){ return a>b ? b : p[3]; }";
    let main = "float high(float,float,float*); float low(float,float,float*);
        float data[4]={1,2,7,9};
        int main(void){return high(4,3,data)==7 && high(3,3,0)==3 &&
                              low(2,3,data)==9 && low(5,3,0)==3;}";
    for cpu in ["21371", "21489"] {
        let opts = parse_args(&[format!("-mcpu=adsp-{cpu}"), "-O2".into()]).unwrap();
        let asm = to_asm(select, "select.c", &opts).unwrap();
        assert_eq!(
            asm.lines()
                .filter(|l| l.contains("IF ") && l.contains("M("))
                .count(),
            2,
            "{asm}"
        );
        let (result, ..) = sharc_bench::simrun::run_c_program_opts(
            &[("main.c", main), ("select.c", select)],
            &opts,
        )
        .unwrap();
        assert_eq!(result, 1, "{cpu}");
    }
}

// TRLC-LINKS: REQ-TC-053
#[test]
fn masked_gather_keeps_wrapped_taps_in_order() {
    let gather = "float gather(float *p,unsigned *age,unsigned head,unsigned mask){
        float sum=0; for(int i=0;i<15;i++) sum+=p[(head-age[i])&mask]; return sum;
    }";
    let main = "float gather(float*,unsigned*,unsigned,unsigned);
        float p[]={1,16777216,4,8,16,32,64,-16777216};
        unsigned age[]={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14};
        int main(void){return gather(p,age,1,7)==244; }";
    for cpu in ["21371", "21489"] {
        let opts = parse_args(&[format!("-mcpu=adsp-{cpu}"), "-O2".into()]).unwrap();
        let (result, ..) = sharc_bench::simrun::run_c_program_opts(
            &[("main.c", main), ("gather.c", gather)],
            &opts,
        )
        .unwrap();
        assert_eq!(result, 1, "{cpu}");
    }
}

const PEAK: &str = "#include <math.h>
        float peak(const float *p, float best) {
            for (int i=0; i<16; ++i) {
                float v=fabsf(p[i]); if (v>best) best=v;
            }
            return best;
        }";

const ENERGY: &str = "float energy(const float *p) { float s=0;
        for(int i=0;i<16;++i) s+=p[i]*p[i]; return s; }";

// TRLC-LINKS: REQ-TC-054
/// Whether `src` compiles to a loop with both processing elements on.
fn paired(src: &str, flags: &[String]) -> bool {
    to_asm(src, "block.c", &parse_args(flags).unwrap())
        .unwrap()
        .contains("BIT SET MODE1")
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-091
/// The peak of 16 samples with NaN, infinity, denormal and zero ties returns 42; one that reads
/// 17 samples fails the first check.
fn check_peaks(opts: &Opts, cpu: &str) {
    let main = "float peak(const float *, float);
        float a[17]; union Bits {unsigned bits; float f;} nanval = {0x7fc00000u};
        int main(void) {
            a[3]=nanval.f; a[14]=-6; a[15]=4; a[16]=10;
            if (peak(a,1)!=6 || peak(a,7)!=7) return 1;
            a[15]=-8;
            if (peak(a,1)!=8) return 2;
            for (int i=0;i<16;i++) a[i]=nanval.f;
            if (peak(a,-3)!=-3) return 3;
            union Bits v={1}; a[2]=v.f; a[8]=-0.0f;
            v.f=peak(a,-0.0f); if (v.bits!=0x80000000u) return 4;
            v.bits=0xff800000u; a[12]=v.f;
            v.f=peak(a,1); if (v.bits!=0x7f800000u) return 5;
            v.f=peak(a,nanval.f); if (v.bits!=nanval.bits) return 6;
            return 42;
        }";
    for (count, expected) in [(16, 42), (17, 1)] {
        let src = PEAK.replace("i<16", &format!("i<{count}"));
        let (result, ..) =
            sharc_bench::simrun::run_c_program_opts(&[("main.c", main), ("peak.c", &src)], opts)
                .unwrap();
        assert_eq!(result, expected, "{cpu}, {count}");
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-091
/// Each unit square rounds away after 4096^2. An even/odd split
/// instead retains the odd lane's units. Exercise the drain with a
/// distinct final square and a sentinel beyond the input.
fn check_strict_sum(opts: &Opts, cpu: &str) {
    let main = "float energy(const float *); float x[17];
            int main(void) {
                x[0]=4096; for(int i=1;i<15;i++) x[i]=1; x[15]=-2; x[16]=99;
                if (energy(x)!=16777220.0f) return 1;
                for(int i=0;i<16;i++) x[i]=i+1;
                return energy(x)==1496 ? 42 : 2;
            }";
    let (result, ..) =
        sharc_bench::simrun::run_c_program_opts(&[("main.c", main), ("sum.c", ENERGY)], opts)
            .unwrap();
    assert_eq!(result, 42, "{cpu}");
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-091
#[test]
fn short_reductions_keep_ordered_peaks_and_strict_sums() {
    for cpu in ["21371", "21489"] {
        let mut flags = vec![format!("-mcpu=adsp-{cpu}"), "-O2".into()];
        if cpu == "21371" {
            assert!(!paired(PEAK, &flags));
        }
        flags.push("-finternal-pointers".into());
        let opts = parse_args(&flags).unwrap();
        assert!(paired(PEAK, &flags), "{cpu}");
        check_peaks(&opts, cpu);
        assert!(!paired(ENERGY, &flags));
        check_strict_sum(&opts, cpu);
        flags.push("-ffast-math".into());
        assert!(paired(ENERGY, &flags));
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-171, REQ-TC-456
#[test]
fn one_pole_keeps_two_cycles_per_sample_with_ten_cycles_of_overhead() {
    let filter = "float x[256], y[256]; void empty(void) {} void filter(void) {
        float s = 0;
        for (int i = 0; i < 256; ++i) { s = s * 0.75f + x[i] * 0.25f; y[i] = s; }
    }";
    let main = r#"extern float x[256]; void filter(void); void empty(void);
        #define CLOCK(t) __asm volatile ("%0 = emuclk;" : "=r" (t))
        int main(void) {
            for (int i = 0; i < 256; i++) x[i] = (float)(i - 113) * 0.03125f;
            int a,b,c,d;
            CLOCK(a); empty(); CLOCK(b); CLOCK(c); filter(); CLOCK(d);
            return (d - c) - (b - a);
        }"#;
    for cpu in ["21371", "21489"] {
        let o = parse_args(&[format!("-mcpu=adsp-{cpu}"), "-O2".into()]).unwrap();
        let (cycles, _, sim, exe) =
            sharc_bench::simrun::run_c_program_opts(&[("main.c", main), ("filter.c", filter)], &o)
                .unwrap();
        let y = exe.symbols.iter().find(|s| s.name == "_y").unwrap().value;
        let mut state = 0.0f32;
        for i in 0..256 {
            state = state * 0.75 + (i as f32 - 113.0) * 0.0078125;
            assert_eq!(
                sim.read_dm32(y + i),
                Some(state.to_bits()),
                "{cpu} sample {i}"
            );
        }
        assert!(cycles > 0 && cycles <= 2 * 256 + 10, "{cpu}: {cycles}");
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-053, REQ-TC-054
#[test]
fn in_place_stereo_pole_runs_at_two_cycles_per_frame() {
    let filter = "float x[512], st[2]; void filter(void) {
        float l = st[0], r = st[1];
        for (int i = 0; i < 256; ++i) {
            l = l * 0.75f + x[2*i] * 0.25f;
            r = r * 0.75f + x[2*i+1] * 0.25f;
            x[2*i] = l; x[2*i+1] = r;
        }
        st[0] = l; st[1] = r;
    }";
    let main = r#"extern float x[512], st[2]; void filter(void);
        int main(void) {
            for (int i = 0; i < 512; i++) x[i] = (float)(i - 113) * 0.03125f;
            st[0] = 0.125f; st[1] = -0.5f;
            int a,b;
            __asm volatile ("%0 = emuclk;" : "=r" (a));
            filter();
            __asm volatile ("%0 = emuclk;" : "=r" (b));
            return b - a;
        }"#;
    for cpu in ["21371", "21489"] {
        let o = parse_args(&[format!("-mcpu=adsp-{cpu}"), "-O2".into()]).unwrap();
        let (cycles, _, sim, exe) =
            sharc_bench::simrun::run_c_program_opts(&[("main.c", main), ("filter.c", filter)], &o)
                .unwrap();
        let addr = |name: &str| exe.symbols.iter().find(|s| s.name == name).unwrap().value;
        let mut state = [0.125f32, -0.5];
        for i in 0..512 {
            let s = &mut state[i % 2];
            *s = *s * 0.75 + (i as f32 - 113.0) * 0.0078125;
            assert_eq!(
                sim.read_dm32(addr("_x") + i as u32),
                Some(s.to_bits()),
                "{cpu} word {i}"
            );
        }
        assert_eq!(sim.read_dm32(addr("_st")), Some(state[0].to_bits()));
        assert_eq!(sim.read_dm32(addr("_st") + 1), Some(state[1].to_bits()));
        // Allow setup, drain and call overhead, but not a third cycle per frame.
        assert!(cycles > 0 && cycles <= 2 * 256 + 64, "{cpu}: {cycles}");
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-148, REQ-TC-420
#[test]
fn send_matrix_pairs_adjacent_buses_only() {
    let route = "float x[32][32], send[32][16], bus[32][16];
        void route(void) {
            for (int i = 0; i < 32; ++i) for (int j = 0; j < 16; ++j) {
                float sum = 0;
                for (int c = 0; c < 32; ++c) sum += x[i][c] * send[c][j];
                bus[i][j] = sum;
            }
        }";
    let main = r#"extern float x[32][32], send[32][16]; void route(void);
        int main(void) {
            for (int c = 0; c < 32; ++c) {
                for (int i = 0; i < 32; ++i) x[i][c] = i - 2*c;
                for (int j = 0; j < 16; ++j) send[c][j] = 3*j - c;
            }
            int a,b;
            __asm volatile ("%0 = emuclk;" : "=r" (a));
            route();
            __asm volatile ("%0 = emuclk;" : "=r" (b));
            return b - a;
        }"#;
    for cpu in ["21371", "21489"] {
        let o = parse_args(&[format!("-mcpu=adsp-{cpu}"), "-O2".into()]).unwrap();
        for (stride, index, limit) in [(1, "j", 32 * 32 * 16), (2, "(2*j)%16", u32::MAX)] {
            let src = route.replace("send[c][j]", &format!("send[c][{index}]"));
            let (cycles, _, sim, exe) =
                sharc_bench::simrun::run_c_program_opts(&[("main.c", main), ("route.c", &src)], &o)
                    .unwrap();
            let bus = exe.symbols.iter().find(|s| s.name == "_bus").unwrap().value;
            (0..32 * 16).for_each(|word| {
                let (i, j) = (word / 16, word % 16);
                let col = j * stride % 16;
                let sum: i32 = (0..32).map(|c| (i - 2 * c) * (3 * col - c)).sum();
                assert_eq!(
                    sim.read_dm32(bus + word as u32),
                    Some((sum as f32).to_bits()),
                    "{cpu}: {i},{j} stride {stride}"
                );
            });
            assert!(cycles > 0 && cycles < limit, "{cpu}: {cycles}");
        }
    }
}

// TRLC-LINKS: REQ-TC-091
fn opts(more: &[&str]) -> Opts {
    let all: Vec<String> = ["-mcpu=adsp-21371", "-O2"]
        .iter()
        .chain(more)
        .map(|s| s.to_string())
        .collect();
    parse_args(&all).unwrap()
}

// TRLC-LINKS: REQ-TC-091
fn asm(src: &str, more: &[&str]) -> String {
    let o = opts(more);
    let text = to_asm(src, "t.c", &o).unwrap_or_else(|e| panic!("{e}"));
    assemble(&text, "t.s", &o).unwrap_or_else(|e| panic!("{e}\n{text}"));
    text
}

// TRLC-LINKS: REQ-TC-091
/// Code lines, without comments and directives.
fn code(text: &str) -> Vec<&str> {
    text.lines()
        .map(|l| l.split("//").next().unwrap_or("").trim())
        .filter(|l| !l.is_empty() && !l.starts_with('.'))
        .collect()
}

const SUM: &str = "float in[64], out[64];\n\
    void internal(void) { for (int i = 0; i < 64; i++) out[i] = in[i] * 2.0f; }\n";
const POINTERS: &str = "void f(float *restrict d, const float *restrict s) {\n\
    #pragma loop_count(64, 64, 2)\n\
    for (int i = 0; i < 64; i++) d[i] = s[i] * 2.0f; }\n";

// TRLC-LINKS: REQ-TC-052, REQ-TC-091
#[test]
fn word_address_round_trip_uses_direct_global_access() {
    let src = "extern unsigned a[4];
        unsigned f(void) { return *(unsigned *)((unsigned)a + 2); }";
    let text = asm(src, &["-Os"]);
    assert!(text.contains("DM(_a"), "{text}");
    let main = "unsigned a[4]={3,5,7,11}; unsigned f(void); int main(void){return f();}";
    let (result, ..) = sharc_bench::simrun::run_c_program_opts(
        &[("main.c", main), ("field.c", src)],
        &opts(&["-Os"]),
    )
    .unwrap();
    assert_eq!(result, 7);
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-1620
/// Frame addresses need in-place MODIFY even when optimisation is disabled.
#[test]
fn a_local_address_passed_to_a_call_is_legal() {
    let src = "extern void consume(int *); void f(void) { int x; consume(&x); }\n";
    for level in ["-O0", "-O2"] {
        let text = asm(src, &[level]);
        assert!(text.contains("_consume"), "{text}");
    }
}

// TRLC-LINKS: REQ-TC-090, REQ-TC-091
#[test]
fn a_program_links_into_the_21371() {
    let o = opts(&[]);
    let text = to_asm("int main(void) { return 0; }\n", "p.c", &o).unwrap();
    let obj = assemble(&text, "p.s", &o).unwrap();
    assert_eq!(obj.flags & 0xFF, sharc_obj::EF_SHARC_2137X);
    let exe = link(vec![("p.o".into(), obj)], &o).unwrap().exe;
    let ivt = exe.sections.iter().find(|s| s.name == ".ivt").unwrap();
    assert_eq!(ivt.addr, 0x9_0000);
    // A program that needs no helper takes none: the program memory is small.
    assert!(!exe.symbols.iter().any(|s| s.name == "__sharc_ddiv"));
    let other = parse_args(&[]).unwrap();
    let text = to_asm("int x;\n", "x.c", &other).unwrap();
    let old = assemble(&text, "x.s", &other).unwrap();
    assert!(link(vec![("x.o".into(), old)], &o).is_err());
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn the_predefined_macros_name_the_processor() {
    let src = "#if defined(__ADSP2137x__) && !defined(__ADSP21469__)\nint yes;\n#endif\n";
    assert!(asm(src, &[]).contains("yes"));
}

// TRLC-LINKS: REQ-TC-091
/// SIMD accesses reach internal memory only.
#[test]
fn only_internal_memory_is_paired() {
    let simd = |src: &str, more: &[&str]| asm(src, more).contains("BIT SET MODE1");
    assert!(simd(SUM, &[]));
    let external = SUM.replace("in[64], ", "in[64] __attribute__((section(\".ext\"))), ");
    assert!(!simd(&external, &[]));
    let wing = parse_args(&["-mcpu=adsp-21489".into(), "-O2".into()]).unwrap();
    let text = to_asm(&external, "external.c", &wing).unwrap();
    assert!(text.contains("BIT SET MODE1"), "{text}");
    let obj = assemble(&text, "external.s", &wing).unwrap();
    let x32 = opts(&["-nostdlib"]);
    assert!(
        matches!(link(vec![("wing.o".into(), obj)], &x32), Err(e) if e.contains("was not built for"))
    );
    assert!(!simd(POINTERS, &[]));
    assert!(simd(POINTERS, &["-finternal-pointers"]));
    let marked = POINTERS.replace("#pragma loop", "#pragma no_vectorization\n#pragma loop");
    assert!(!simd(&marked, &["-finternal-pointers"]));
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-091
#[test]
fn deinterleave_only_disjoint_internal_rows() {
    let src = r#"
        void split(unsigned *in, unsigned *out) {
            unsigned *restrict src = in;
            unsigned *restrict a = out, *restrict b = out+8;
            unsigned *restrict c = out+16, *restrict d = out+24;
            #pragma loop_count(6,6,2)
            for (int i=0; i<6; ++i) {
                a[i]=src[0]; b[i]=src[1]; c[i]=src[2]; d[i]=src[3];
                src += 4;
            }
        }"#;
    let flags = ["-finternal-pointers", "-fno-unroll-loops"];
    let text = asm(src, &flags);
    assert!(text.contains("<-> S"), "{text}");
    for other in [
        src.replace("restrict ", ""),
        src.replace("out+16", "out+17"),
        src.replace("unsigned *restrict src", "volatile unsigned *restrict src"),
        src.replace("#pragma loop_count(6,6,2)", "#pragma no_vectorization"),
    ] {
        assert!(!asm(&other, &flags).contains("<-> S"), "{other}");
    }
    assert!(!asm(src, &["-fno-unroll-loops"]).contains("<-> S"));
    let main = r#"
        void split(unsigned *, unsigned *);
        unsigned in[24], out[32];
        int main(void) {
            for (int i=0; i<24; ++i) in[i]=101+i;
            split(in,out);
            return 0;
        }"#;
    let (_, _, sim, exe) = sharc_bench::simrun::run_c_program_opts(
        &[("split.c", src), ("main.c", main)],
        &opts(&flags),
    )
    .unwrap();
    let out = exe.symbols.iter().find(|s| s.name == "_out").unwrap().value;
    for i in 0..32 {
        let expected = if i % 8 < 6 {
            101 + i / 8 + 4 * (i % 8)
        } else {
            0
        };
        assert_eq!(sim.read_dm32(out + i), Some(expected), "word {i}");
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-091
#[test]
fn paired_buffers_need_a_distance_check_only_when_they_may_overlap() {
    let pointers = POINTERS.replace("restrict ", "");
    for cpu in ["adsp-21371", "adsp-21489"] {
        let opts = parse_args(&[
            format!("-mcpu={cpu}"),
            "-O2".into(),
            "-finternal-pointers".into(),
        ])
        .unwrap();
        for (src, check) in [(SUM, false), (pointers.as_str(), true)] {
            let text = to_asm(src, "buffers.c", &opts).unwrap();
            assert!(text.contains("BIT SET MODE1"), "{text}");
            // The fixed-count multiply has no comparisons except for pointer distance.
            assert_eq!(text.contains("COMP("), check, "{cpu}: {text}");
        }
    }
}

// TRLC-LINKS: REQ-TC-091
/// An access to a memory-mapped register uses its address, and does not directly follow one
/// that may be external (anomaly 09000021).
#[test]
fn register_accesses_keep_away_from_external_ones() {
    let src = "void f(volatile int *p) { *p = 1; *(volatile int *)0x2450 = 2; }\n";
    let text = asm(src, &[]);
    let lines = code(&text);
    let at = lines
        .iter()
        .position(|l| l.contains("DM(0x2450)"))
        .unwrap_or_else(|| panic!("{text}"));
    assert!(!lines[at - 1].contains("DM("), "{text}");
}

// TRLC-LINKS: REQ-TC-091
/// The allocator can steer either load to PM. Ignore frame loads (including locals at -O0).
fn assert_loads_separated(text: &str) {
    let lines = code(text);
    let loads: Vec<_> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| (l.contains("= DM(") || l.contains("= PM(")) && !l.contains(", I6)"))
        .map(|(i, _)| i)
        .collect();
    assert_eq!(loads.len(), 2, "{text}");
    assert!(loads[1] > loads[0] + 1, "{text}");
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn a_volatile_pointer_can_reach_a_register_after_an_external_load() {
    let src = "int f(volatile int *q) { return *(volatile int *)0x200000 + *q; }\n";
    assert_loads_separated(&asm(src, &[]));
}

// TRLC-LINKS: REQ-TC-091
#[test]
fn internal_pointers_does_not_hide_a_known_external_load() {
    let src = "int f(void) { int v = *(volatile int *)0x200000;\n\
        return v + *(volatile int *)0x2450; }\n";
    for level in ["-O2", "-O0"] {
        let text = asm(src, &[level, "-finternal-pointers"]);
        assert_loads_separated(&text);
    }
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-1620
/// A mode write needs two instructions before an external access (09000022), also at O0.
#[test]
fn mode_writes_keep_away_from_external_accesses() {
    let src = "#include <sharc.h>\nextern volatile int x;\n\
        int f(void) { __builtin_sysreg_bit_set(SYSREG_MODE1, 0x1000); return x; }\n";
    for level in ["-O0", "-O2"] {
        let text = asm(src, &[level]);
        let lines = code(&text);
        let at = lines
            .iter()
            .position(|l| l.contains("BIT SET MODE1 0x1000"))
            .unwrap_or_else(|| panic!("{text}"));
        assert!(
            lines[at + 1..at + 3].iter().all(|l| !l.contains("DM(")),
            "{text}"
        );
    }
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-091
#[test]
fn an_interrupt_handler_takes_in_the_functions_it_calls() {
    let src = "volatile int n; static void step(void) { n++; }\n\
        #pragma interrupt_complete\nvoid isr(void) { step(); }\n";
    let text = asm(src, &["-Os"]);
    assert!(text.contains("RTI") && !text.contains("CJUMP"), "{text}");
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn pragmas_place_and_align() {
    let src = "#define EIGHT 8\n#pragma align EIGHT\n#pragma section(\".mine\")\nint a[4] = {1};\n";
    let o = opts(&[]);
    let obj = assemble(&to_asm(src, "t.c", &o).unwrap(), "t.s", &o).unwrap();
    let s = obj.sections.iter().find(|s| s.name == ".mine").unwrap();
    assert!(s.align >= 8);
}

// TRLC-LINKS: REQ-TC-420, REQ-TC-460, REQ-TC-020
#[test]
fn fir_broadcast_uses_only_spare_pm_words() {
    let src = include_str!("bench/fir_cab.c").replace("h[", "taps[");
    for (cpu, start, words) in [("21371", 0xc1000, 4096), ("21489", 0xc0000, 32768)] {
        let o = parse_args(&[format!("-mcpu=adsp-{cpu}"), "-O2".into()]).unwrap();
        let text = to_asm(&src, "fir.c", &o).unwrap();
        let fir = assemble(&text, "fir.s", &o).unwrap();
        for spare in [512, 511] {
            let main = format!(
                "float __pm pinned[{}]; int main(void) {{return 0;}}",
                words - spare
            );
            let obj = assemble(&to_asm(&main, "m.c", &o).unwrap(), "m.s", &o).unwrap();
            let exe = link(vec![("fir.o".into(), fir.clone()), ("m.o".into(), obj)], &o)
                .unwrap()
                .exe;
            let addr = |name: &str| exe.symbols.iter().find(|s| s.name == name).unwrap().value;
            assert_eq!(addr("_pinned"), start);
            assert_eq!(addr("_hist") >> 16, 0xb);
            assert_eq!(addr("_taps") >> 16, if spare == 512 { 0xc } else { 0xb });
        }
    }
}

// TRLC-LINKS: REQ-TC-058
#[test]
fn data_sections_hold_one_object_each() {
    let o = opts(&["-fdata-sections"]);
    let text = to_asm("int a; int b = 2;\n", "t.c", &o).unwrap();
    let obj = assemble(&text, "t.s", &o).unwrap();
    let names: Vec<&str> = obj.sections.iter().map(|s| s.name.as_str()).collect();
    assert!(
        names.contains(&".bss._a") && names.contains(&".data._b"),
        "{names:?}"
    );
}

// TRLC-LINKS: REQ-TC-051
/// A volatile pointer variable reached through another pointer: the pointer goes through a
/// data register, on every processor.
#[test]
fn volatile_pointers_load_and_store() {
    let src = "int *volatile slot[2]; int f(int i, int *p) { slot[i] = p; return *slot[1 - i]; }\n";
    asm(src, &[]);
    asm(src, &["-Os"]);
    let o = parse_args(&[]).unwrap();
    to_asm(src, "t.c", &o).unwrap();
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// Only the processors whose description says so make a frame by pushing saved registers. The
/// others keep `MODIFY(I7, -n)`: checks of the stack in a listing follow that form.
#[test]
fn frames_are_pushed_only_where_the_chip_description_says_so() {
    let src = "int next(int);
        int one(int a) { return next(a) + a; }
        int two(int a, int b) { return next(a + b) + a * b; }
        int loop(int *p, int n) { int s = 0; while (n--) s += next(p[n]); return s; }";
    for (cpu, pushes) in [
        ("adsp-21371", true),
        ("adsp-21489", true),
        ("adsp-21469", false),
        ("adsp-21569", false),
    ] {
        for level in ["-Os", "-O2"] {
            let opts = parse_args(&[format!("-mcpu={cpu}"), level.into()]).unwrap();
            let asm = to_asm(src, "frames.c", &opts).unwrap();
            let saved = |l: &str| l.contains("DM(I7, M7) = R") && !l.contains("DM(I7, M7) = R2;");
            let pushed = asm.lines().any(saved);
            assert!(pushes || !pushed, "{cpu} {level}\n{asm}");
            assert!(!pushes || level == "-O2" || pushed, "{cpu} {level}\n{asm}");
        }
    }
}
