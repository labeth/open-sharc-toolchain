// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! The marks of `Lowering::array_marks`: an array inside another object becomes a pointer that
//! says how many words the array has, also after the optimiser.

use cfront::lower::{lower_as, Lowering};
use cfront::{parse, Options};

const SRC: &str = "static struct { float a[8]; struct { int k, row[3][5]; } in[2]; } s;
static float whole[4];
void use_it(void *);
void f(int i) {
  use_it(s.a);
  use_it(&s.in[i].row);
  use_it(s.in[1].row[i]);
  use_it(whole);
  use_it(\"text\");
}
float g(void) { s.a[3] = 2.0f; return s.a[3]; }
";

fn module(array_marks: bool) -> sir::Module {
    let tu = parse(SRC, "t.c", &Options::default()).expect("parses");
    let how = Lowering {
        array_marks,
        ..Default::default()
    };
    lower_as(&tu, how).expect("lowers")
}

/// The sizes in the marks of `m`, sorted, each once.
fn sizes(m: &sir::Module) -> Vec<u32> {
    let text = m.to_string();
    let mut v: Vec<u32> = text
        .split("bitcast.")
        .skip(1)
        .map(|t| t.split(' ').next().unwrap().parse().unwrap())
        .collect();
    v.sort_unstable();
    v.dedup();
    v
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn an_array_inside_an_object_is_marked_with_its_words() {
    // in[2] has two items of 16 words
    assert_eq!(sizes(&module(true)), [5, 8, 15, 32]);
    assert_eq!(sizes(&module(false)), [0u32; 0]);
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-451
#[test]
fn the_marks_have_a_text_form() {
    let text = module(true).to_string();
    let back = sir::text::parse_module(&text).unwrap();
    assert_eq!(back.to_string(), text);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn the_optimiser_keeps_the_marks_and_sees_through_them() {
    let mut m = module(true);
    sir::opt::optimize(&mut m);
    assert_eq!(sizes(&m), [5, 8, 15, 32]);
    let text = m.to_string();
    let g = text.split("func @").find(|t| t.starts_with("_g(")).unwrap();
    assert!(g.contains("bitcast.8") && !g.contains("load"), "{g}");
}
