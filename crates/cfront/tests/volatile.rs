// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Which accesses the front end marks volatile: every access to a volatile object, however the
//! source names it, once and no more often than the source makes it.

use sir::Opcode;

/// How often `body` loads and stores volatile memory, and how often other memory.
fn accesses(body: &str) -> [usize; 4] {
    let src = format!(
        "struct bits {{ unsigned a : 4, b : 5; }};
         struct plain {{ int word, full; }};
         struct marked {{ volatile int word; int full; }};
         struct outer {{ int x; struct marked in[2]; }};
         extern volatile struct plain box, other;
         extern struct marked member;
         extern struct outer outer;
         extern volatile struct {{ int a[4], two[2][2]; struct plain s, many[2]; union {{ int i; float f; }} u; }} nest;
         extern volatile struct bits reg;
         extern volatile int row[4];
         typedef volatile int port;
         extern port pin;
         typedef int four[4];
         extern volatile four list;
         void use(struct plain);
         extern volatile struct plain boxes[3];
         extern struct {{ struct marked m[2]; volatile struct plain v; }} mix;
         struct holder {{ volatile struct plain *to; volatile int *word; }};
         void f(volatile int *p, volatile struct plain *s, int i, volatile int n, volatile int q[],
                struct marked by_value, volatile struct plain copy, struct holder *h) {{ {body} }}"
    );
    let tu = cfront::parse(&src, "v.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let f = &m.funcs[0];
    // The parameters and locals have slots of their own.
    let slots: Vec<_> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|i| i.op == Opcode::Stack)
        .filter_map(|i| i.result)
        .collect();
    let mut n = [0; 4];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        let k = match i.op {
            Opcode::Load => 0,
            Opcode::Store => 1,
            _ => continue,
        };
        if i.flags.vol {
            n[k] += 1;
        } else if !slots.contains(&i.args[0]) {
            n[2 + k] += 1;
        }
    }
    n
}

// TRLC-LINKS: REQ-TC-1622
#[test]
fn an_access_to_a_volatile_scalar_is_volatile() {
    for (body, loads, stores) in [
        ("*p;", 1, 0),
        ("p[i] = 1;", 0, 1),
        ("*p += 1;", 1, 1),
        ("(*p)++;", 1, 1),
        ("row[2] = row[1];", 1, 1),
        ("pin = 1;", 0, 1),
        ("*(volatile int *)0x400 = 1;", 0, 1),
        ("((volatile int *)0x400)[i];", 1, 0),
        ("s->full = s->word;", 1, 1),
        ("(*s).full = 1;", 0, 1),
        ("(i ? s : &box)->full = 1;", 0, 1),
        ("box.word = other.full = 1;", 0, 2),
        ("nest.a[i] = 1;", 0, 1),
        ("nest.s.full = nest.a[3];", 1, 1),
        ("nest.two[i][1] = *nest.a;", 1, 1),
        ("nest.many[i].word = 1;", 0, 1),
        ("list[i] = 1;", 0, 1),
        ("nest.u.f = 1;", 0, 1),
        ("member.word = 1;", 0, 1),
        ("outer.in[i].word = 1;", 0, 1),
        ("boxes[i].word = boxes[1].full;", 1, 1),
        ("(boxes + i)->word = 1;", 0, 1),
        ("mix.m[i].word = 1;", 0, 1),
        ("mix.v.full;", 1, 0),
        ("n = n;", 1, 1),
        ("q[i] = 1;", 0, 1),
        ("by_value.word = 1;", 0, 1),
        ("copy.full = 1;", 0, 1),
        ("s->full += 2;", 1, 1),
        ("s[i].word--;", 1, 1),
        ("++nest.a[i];", 1, 1),
        ("nest.a[i] <<= 1;", 1, 1),
        ("boxes[i].word |= 4;", 1, 1),
        ("volatile int x; x = 1; x;", 1, 1),
        ("volatile int x = 1; x;", 1, 1),
    ] {
        assert_eq!(accesses(body), [loads, stores, 0, 0], "{body}");
    }
    assert_eq!(accesses("member.full = 1;"), [0, 0, 0, 1]);
    // The pointer itself is a plain word.
    assert_eq!(accesses("h->to->full = 1;"), [0, 1, 1, 0]);
    assert_eq!(accesses("h->word[i] = 1;"), [0, 1, 1, 0]);
}

// TRLC-LINKS: REQ-TC-1622
/// A bit-field is read and written with its word, once each: the value of the assignment comes
/// from the registers.
#[test]
fn a_volatile_bit_field_is_accessed_once() {
    for (body, loads, stores) in [
        ("reg.a;", 1, 0),
        ("reg.b = 3;", 1, 1),
        ("i = reg.b = 3;", 1, 1),
        ("reg.b |= 3;", 2, 1),
        ("reg.a++;", 2, 1),
    ] {
        assert_eq!(accesses(body), [loads, stores, 0, 0], "{body}");
    }
}

// TRLC-LINKS: REQ-TC-1622
/// A structure is copied word by word: each side is volatile if the object is, or if a member is.
#[test]
fn the_copy_of_a_volatile_structure_is_volatile() {
    for (body, loads, stores) in [
        ("struct plain a = box;", 2, 0),
        ("struct plain a; a = *s;", 2, 0),
        ("struct plain a = {0}; box = a;", 0, 2),
        ("box = other;", 2, 2),
        ("box = i ? *s : other;", 2, 2),
        ("use(box);", 2, 0),
        ("use(*s);", 2, 0),
        ("boxes[i] = *s;", 2, 2),
        ("struct plain a = copy;", 2, 0),
        ("struct plain a = nest.s;", 2, 0),
    ] {
        let [l, s, ..] = accesses(body);
        assert_eq!([l, s], [loads, stores], "{body}");
    }
    assert_eq!(accesses("struct marked a = member;"), [2, 2, 0, 0]);
    assert_eq!(accesses("struct outer a[2]; a[1] = outer;"), [5, 5, 0, 0]);
}
