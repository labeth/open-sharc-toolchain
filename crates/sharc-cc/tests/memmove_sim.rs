// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! libsharc-rt's `memmove` in the simulator, both directions and overlapping: its backward
//! copy (`*--dp = *--sp`) was miscompiled by the isel bug that addressed a pointer stepped
//! in place with the step again (`MODIFY(I2, -1); R2 = DM(-1, I2)`), found by the scan
//! after the -fegraph chorus fix (toolchain 0fdcd12 to 12e5edf).

mod simrun;

// TRLC-LINKS: REQ-TC-052
#[test]
fn memmove_overlapping_both_ways() {
    let src = r#"
void *memmove(void *d, const void *s, unsigned n);
int a[16], b[16];
int main(void)
{
    for (int i = 0; i < 16; i++) { a[i] = i + 1; b[i] = 100 + i; }
    memmove(a + 3, a, 10 * sizeof(int));   /* forward overlap: backward copy */
    memmove(b, b + 2, 12 * sizeof(int));   /* backward overlap: forward copy */
    int h = 0;
    for (int i = 0; i < 16; i++) h = h * 31 + a[i] * 7 + b[i];
    return h & 0x7FFFFFFF;
}
"#;
    let mut a: Vec<i32> = (1..=16).collect();
    let mut b: Vec<i32> = (100..116).collect();
    a.copy_within(0..10, 3);
    b.copy_within(2..14, 0);
    let mut h: i32 = 0;
    for i in 0..16 {
        h = h.wrapping_mul(31).wrapping_add(a[i] * 7 + b[i]);
    }
    let (r, _, _, _) = simrun::run_c_program(&[("m.c", src)]).unwrap();
    assert_eq!(r, (h & 0x7FFF_FFFF) as u32);
}
