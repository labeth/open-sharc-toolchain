// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-EMBED
//! The C entry points of the WebAssembly module (feature `exports`, docs/wasm.md).
//!
//! Every call takes and gives one message: `u32 count`, then per field `u32 length` and its
//! bytes, little-endian. JavaScript writes the request into a block of [`sharc_alloc`] and
//! [`sharc_call`] takes it over; the answer is a block of `u32 size` and `size` message
//! bytes, given back with [`sharc_free`]. tools/sharc-wasm/sharc.mjs is the other side.
//!
//! A panic traps: the instance is then unusable, and [`sharc_panic`] still gives its text.

use crate::{compile, faust, link, wcet, Diagnostic, FaustOutput, File, Source, Via};
use std::cell::RefCell;

thread_local! {
    /// The text of the panic that ended this instance, as an answer block.
    static PANIC: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

// TRLC-LINKS: REQ-TC-1574
/// The fields of a message; a cut message gives the fields that are whole.
fn fields(mut m: &[u8]) -> Vec<Vec<u8>> {
    // TRLC-LINKS: REQ-TC-1574
    fn word(m: &mut &[u8]) -> Option<usize> {
        let (w, rest) = m.split_first_chunk::<4>()?;
        *m = rest;
        usize::try_from(u32::from_le_bytes(*w)).ok()
    }
    let n = word(&mut m).unwrap_or(0);
    let mut out = Vec::new();
    for _ in 0..n {
        let Some((field, rest)) = word(&mut m).and_then(|k| m.split_at_checked(k)) else {
            break;
        };
        out.push(field.to_vec());
        m = rest;
    }
    out
}

// TRLC-LINKS: REQ-TC-1574
fn message(fields: &[Vec<u8>]) -> Vec<u8> {
    let size = |n: usize| u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes();
    let mut m = size(fields.len()).to_vec();
    for f in fields {
        m.extend(size(f.len()));
        m.extend(f);
    }
    m
}

// TRLC-LINKS: REQ-TC-1574
/// A block of an answer: its size, then its bytes.
fn block(m: &[u8]) -> Vec<u8> {
    let mut b = u32::try_from(m.len()).unwrap_or(0).to_le_bytes().to_vec();
    b.extend(m);
    b
}

// TRLC-LINKS: REQ-TC-1574
/// The diagnostics as lines `severity TAB line TAB col TAB file TAB message`.
fn lines(d: &[Diagnostic]) -> Vec<u8> {
    let clean = |s: &str| s.replace(['\t', '\n'], " ");
    let line = |d: &Diagnostic| {
        let (file, text) = (clean(&d.file), clean(&d.message));
        format!(
            "{}\t{}\t{}\t{file}\t{text}\n",
            d.severity.name(),
            d.line,
            d.col
        )
    };
    d.iter().map(line).collect::<String>().into_bytes()
}

// TRLC-LINKS: REQ-TC-1574
/// The answer: `1` and the result's fields, or `0`; the diagnostics are the second field.
fn answer<T>(r: crate::Outcome<T>, f: impl FnOnce(T) -> Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    match r {
        Ok((v, d)) => {
            let mut out = vec![b"1".to_vec(), lines(&d)];
            out.extend(f(v));
            out
        }
        Err(d) => vec![b"0".to_vec(), lines(&d)],
    }
}

// TRLC-LINKS: REQ-TC-1574
/// Pairs of fields (path, text) as files.
fn files(rest: &[Vec<u8>]) -> Vec<File> {
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    rest.chunks_exact(2)
        .map(|p| File {
            path: text(&p[0]),
            text: text(&p[1]),
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-1574
/// The answer to a request: its first field names the call.
/// `faust` dsp name via(`sir`|`c`) raw: header, source, extension;
/// `compile` path text options(lines) (path text)*: the object;
/// `link` options(lines) count (name object)*count (path text)*: ELF, map;
/// `wcet` elf entry annotations: the bound or nothing, the report.
fn answered(req: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let text = |k: usize| {
        req.get(k)
            .map_or(String::new(), |b| String::from_utf8_lossy(b).into())
    };
    let raw = |k: usize| req.get(k).map_or(&[][..], Vec::as_slice);
    let rest = |k: usize| req.get(k..).unwrap_or(&[]);
    match text(0).as_str() {
        "faust" => {
            let printed = File {
                path: text(1),
                text: text(4),
            };
            let via = if text(3) == "sir" { Via::Sir } else { Via::C };
            let name = text(2);
            answer(faust(&FaustOutput { printed, name, via }), |m| {
                vec![m.header.into(), m.source.into(), m.ext.into()]
            })
        }
        "compile" => {
            let opts = text(3);
            let opts: Vec<&str> = opts.lines().collect();
            let file = File {
                path: text(1),
                text: text(2),
            };
            let files = files(rest(4));
            answer(compile(&Source { file, files }, &opts), |o| vec![o])
        }
        "link" => {
            let opts = text(1);
            let opts: Vec<&str> = opts.lines().collect();
            let count = text(2).parse().unwrap_or(0).min(req.len() / 2);
            let end = 3 + 2 * count;
            let names: Vec<String> = (3..end).step_by(2).map(text).collect();
            let objects: Vec<(&str, &[u8])> = names
                .iter()
                .enumerate()
                .map(|(k, n)| (n.as_str(), raw(4 + 2 * k)))
                .collect();
            answer(link(&objects, &files(rest(end)), &opts), |l| {
                vec![l.elf, l.map.into()]
            })
        }
        "wcet" => answer(wcet(raw(1), &text(2), &text(3)), |b| {
            let cycles = b.cycles.map_or(String::new(), |c| c.to_string());
            vec![cycles.into(), b.text.into()]
        }),
        what => answer(crate::refuse::<()>(format!("no call {what}")), |()| vec![]),
    }
}

// TRLC-LINKS: REQ-TC-1574
/// A block of `size` bytes for a request.
#[no_mangle]
pub extern "C" fn sharc_alloc(size: usize) -> *mut u8 {
    Box::into_raw(vec![0u8; size].into_boxed_slice()).cast()
}

// TRLC-LINKS: REQ-TC-1574
/// Gives a block back.
///
/// # Safety
/// `p` and `size` are those of a block of [`sharc_alloc`], or of an answer of [`sharc_call`]
/// with `size` its first word plus 4, not given back before.
#[no_mangle]
pub unsafe extern "C" fn sharc_free(p: *mut u8, size: usize) {
    let block = std::ptr::slice_from_raw_parts_mut(p, size);
    // SAFETY: the caller's contract: a boxed slice of `size` bytes made here.
    drop(unsafe { Box::from_raw(block) });
}

// TRLC-LINKS: REQ-TC-1574
/// Answers the request in the block `p` of `size` bytes, which it takes over.
///
/// # Safety
/// `p` and `size` are those of a block of [`sharc_alloc`].
#[no_mangle]
pub unsafe extern "C" fn sharc_call(p: *mut u8, size: usize) -> *mut u8 {
    std::panic::set_hook(Box::new(|i| {
        PANIC.with(|t| *t.borrow_mut() = block(i.to_string().as_bytes()));
    }));
    let req = std::ptr::slice_from_raw_parts_mut(p, size);
    // SAFETY: the caller's contract: a boxed slice of `size` bytes made by sharc_alloc.
    let req = unsafe { Box::from_raw(req) };
    let out = block(&message(&answered(&fields(&req))));
    Box::into_raw(out.into_boxed_slice()).cast()
}

// TRLC-LINKS: REQ-TC-1576
/// After a trap: the panic's text as an answer block (size, bytes), not to be given back.
#[no_mangle]
pub extern "C" fn sharc_panic() -> *const u8 {
    PANIC.with(|t| {
        let mut t = t.borrow_mut();
        if t.is_empty() {
            *t = block(b"");
        }
        t.as_ptr()
    })
}

#[cfg(test)]
mod tests {
    use super::{lines, Diagnostic};
    use crate::Severity;

    // TRLC-LINKS: REQ-TC-1574
    #[test]
    fn a_message_with_tabs_and_lines_stays_one_line_of_five_columns() {
        let d = Diagnostic {
            severity: Severity::Warning,
            file: "a\tb.c".into(),
            line: 3,
            col: 5,
            message: "one\ttwo\nthree".into(),
        };
        let text = String::from_utf8(lines(&[d])).unwrap();
        assert_eq!(text, "warning\t3\t5\ta b.c\tone two three\n");
    }
}
