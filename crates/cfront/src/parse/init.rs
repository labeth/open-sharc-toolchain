// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Initializers (6.7.9): designators, brace elision, string initialisation
//! of character arrays, and evaluation of static initializers to words.

use std::collections::BTreeMap;

use super::consteval::ConstVal;
use super::token::Tk;
use super::Parser;
use crate::ast::*;
use crate::diag::Loc;
use crate::types::*;

/// Initializer syntax before it is matched against the object type.
#[derive(Clone, Debug)]
pub(super) enum InitSyn {
    Expr(Expr),
    List(Vec<InitEntry>, Loc),
}

#[derive(Clone, Debug)]
pub(super) struct InitEntry {
    desig: Vec<Desig>,
    value: InitSyn,
}

#[derive(Clone, Debug)]
enum Desig {
    Field(String, Loc),
    Index(u64, Loc),
}

/// A sub-object being initialised: its type, word offset and bit-field.
#[derive(Clone, Copy)]
struct Slot<'t> {
    ty: &'t Type,
    off: u64,
    bf: Option<BitField>,
}

/// The stores of one initializer, in the order of its list.
#[derive(Default)]
struct Stores {
    /// Each store with its size in words.
    items: Vec<(InitItem, u64)>,
    /// The end of the words stored so far.
    end: u64,
    /// The member each union (by word offset and type) was last given.
    member: BTreeMap<(u64, RecordId), usize>,
}

impl Stores {
    // TRLC-LINKS: REQ-TC-051
    fn push(&mut self, item: InitItem, size: u64) {
        self.end = self.end.max(item.offset + size);
        self.items.push((item, size));
    }

    // TRLC-LINKS: REQ-TC-051
    /// Forgets what the `size` words from `off` on were given: the initializer that follows is
    /// for all of them, and what it leaves out is zero (6.7.9p19, p21). `zero` stores a zero in
    /// a word that the copy of a larger object covers, and so stays.
    fn restart(&mut self, (off, size): (u64, u64), zero: impl Fn(u64) -> InitItem) {
        if off >= self.end {
            return;
        }
        let range = off..off + size;
        let inside = |i: &InitItem, n: u64| i.offset >= range.start && i.offset + n <= range.end;
        self.items.retain(|(i, n)| !inside(i, *n));
        self.member.retain(|(o, _), _| !range.contains(o));
        let copied = |k: u64| {
            let mut left = self.items.iter();
            left.any(|(i, n)| (i.offset..i.offset + n).contains(&k))
        };
        let zeros: Vec<InitItem> = range.clone().filter(|k| copied(*k)).map(zero).collect();
        for z in zeros {
            self.push(z, 1);
        }
    }
}

/// The entries of one brace list being consumed (`pos` the next one) and the stores produced.
struct Feed<'a> {
    entries: &'a [InitEntry],
    pos: usize,
    out: &'a mut Stores,
}

impl Feed<'_> {
    // TRLC-LINKS: REQ-TC-051
    /// The next entry.
    fn entry(&self) -> &InitEntry {
        &self.entries[self.pos]
    }
}

/// The state of one aggregate's loop over its entries.
struct AggCtl {
    /// The entries are this aggregate's own brace list.
    owner: bool,
    /// The designator index at which the current entry is resolved inside this aggregate.
    start: Option<usize>,
    /// Entered by brace elision with an entry whose designators (this many) the caller applied:
    /// that entry initialises the first element.
    elided: Option<usize>,
}

/// What the positional loop of an aggregate does next.
enum Step {
    Stop,
    Again,
    Fill(usize),
}

/// A record being initialised member by member.
struct RecInit {
    rid: RecordId,
    rec: RecordDef,
    off: u64,
    /// The next member.
    fi: usize,
    /// A member was initialised (a union takes one).
    done_union: bool,
}

impl RecInit {
    // TRLC-LINKS: REQ-TC-051
    /// No member is left for a positional entry.
    fn full(&self) -> bool {
        if self.fi >= self.rec.fields.len() {
            return true;
        }
        let union_done = self.rec.kind == RecordKind::Union && self.done_union;
        union_done || (self.rec.flexible && self.fi == self.rec.fields.len() - 1)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Member `fi` has been initialised: on to the next one.
    fn leave_member(&mut self, out: &mut Stores) {
        if self.rec.kind == RecordKind::Union {
            out.member.insert((self.off, self.rid), self.fi);
        }
        self.fi += 1;
        self.done_union = true;
    }
}

/// An array being initialised element by element.
struct ArrInit<'t> {
    el: &'t Type,
    esz: u64,
    len: Option<u64>,
    off: u64,
}

impl Parser<'_> {
    // TRLC-LINKS: REQ-TC-051
    /// initializer (6.7.9p1).
    pub(super) fn initializer_syntax(&mut self) -> InitSyn {
        if !self.is("{") {
            return InitSyn::Expr(self.assignment_expr());
        }
        let loc = self.loc();
        let syn = if self.enter("initializer") {
            self.brace_list(loc)
        } else {
            InitSyn::List(Vec::new(), loc)
        };
        self.depth -= 1;
        syn
    }

    // TRLC-LINKS: REQ-TC-051
    /// The entries of a brace-enclosed initializer list at `loc`, from its `{`.
    fn brace_list(&mut self, loc: Loc) -> InitSyn {
        self.bump();
        let mut entries = Vec::new();
        while !self.is("}") && !self.at_eof() {
            let start = self.pos;
            entries.push(self.init_entry());
            if !self.eat(",") || self.pos == start {
                break;
            }
        }
        if !self.expect("}") {
            self.skip_to_semi();
        }
        InitSyn::List(entries, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// One entry of a brace list: designation and initializer.
    fn init_entry(&mut self) -> InitEntry {
        let mut desig = self.designators();
        // GNU `field: value` designator.
        if desig.is_empty() && self.ident().is_some() && self.is_at(1, ":") {
            let (n, nl) = self.expect_ident().unwrap();
            self.bump();
            desig.push(Desig::Field(n, nl));
        } else if !desig.is_empty() {
            self.expect("=");
        }
        let value = self.initializer_syntax();
        InitEntry { desig, value }
    }

    // TRLC-LINKS: REQ-TC-051
    /// designator-list (6.7.9p1), possibly empty.
    fn designators(&mut self) -> Vec<Desig> {
        let mut desig = Vec::new();
        while let Some(d) = self.designator() {
            desig.extend(d);
        }
        desig
    }

    // TRLC-LINKS: REQ-TC-051
    /// One designator; `None` when none follows, `Some(None)` after `.` without a name.
    fn designator(&mut self) -> Option<Option<Desig>> {
        let l = self.loc();
        if self.eat("[") {
            return Some(Some(self.index_designator(l)));
        }
        if self.eat(".") {
            return Some(self.expect_ident().map(|(n, nl)| Desig::Field(n, nl)));
        }
        None
    }

    // TRLC-LINKS: REQ-TC-051
    /// `[ constant-expression ]` after the `[`.
    fn index_designator(&mut self, l: Loc) -> Desig {
        let v = self.const_int_expr();
        if v < 0 {
            self.error(l, "array index in initializer is negative");
        }
        if self.is("...") {
            self.error(l, "range designators are not supported");
            self.bump();
            self.const_int_expr();
        }
        self.expect("]");
        Desig::Index(v.max(0) as u64, l)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Parses the initializer of a declared object and applies it.
    pub(super) fn initialize(&mut self, id: SymbolId) -> Option<LocalDecl> {
        let syn = self.initializer_syntax();
        let s = self.sym(id).clone();
        if s.kind != SymbolKind::Object {
            return None;
        }
        let loc = s.loc;
        let (ty, items) = self.resolve_init(&s.ty, syn.clone(), loc);
        self.sym_mut(id).ty = ty.clone();
        if s.storage == Storage::Static {
            let st = self.static_init(&ty, &items);
            let sm = self.sym_mut(id);
            sm.init = Some(st);
            sm.defined = true;
            self.add_global(id);
            None
        } else {
            // A brace list or a string shorter than the array: the rest is zero (6.7.9p21).
            let short = ty.is_array() && self.size_of(&ty).is_some_and(|n| n > items.len() as u64);
            let zero_fill = short || matches!(syn, InitSyn::List(..));
            Some(LocalDecl {
                sym: id,
                init: Some(Init { zero_fill, items }),
            })
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Matches initializer syntax against `ty`. Returns the (completed)
    /// type and the flat list of stores.
    pub(super) fn resolve_init(
        &mut self,
        ty: &Type,
        syn: InitSyn,
        loc: Loc,
    ) -> (Type, Vec<InitItem>) {
        let mut out = Stores::default();
        let ty = ty.clone();
        if !self.can_initialize(&ty, loc) {
            return (ty, Vec::new());
        }
        let unknown = matches!(ty.kind, TypeKind::Array(_, None));
        let ty = match self.resolve_syn(&ty, syn, &mut out) {
            Some(n) if unknown => with_len(&ty, n),
            _ => ty,
        };
        (ty, out.items.into_iter().map(|(i, _)| i).collect())
    }

    // TRLC-LINKS: REQ-TC-051
    /// An object of type `ty` may be initialised (else an error).
    fn can_initialize(&mut self, ty: &Type, loc: Loc) -> bool {
        if ty.is_function() {
            self.error(loc, "function initialized like a variable");
            return false;
        }
        let unknown = matches!(ty.kind, TypeKind::Array(_, None));
        if !unknown && !self.is_complete(ty) {
            self.error(loc, "variable has incomplete type");
            return false;
        }
        true
    }

    // TRLC-LINKS: REQ-TC-051
    /// The stores of `syn` for an object of type `ty`; the array length used by a string or a
    /// brace list for an aggregate.
    fn resolve_syn(&mut self, ty: &Type, syn: InitSyn, out: &mut Stores) -> Option<u64> {
        let slot = Slot {
            ty,
            off: 0,
            bf: None,
        };
        match syn {
            InitSyn::Expr(e) if self.is_string_for_array(ty, &e) => {
                Some(self.string_init((ty, 0), e, out))
            }
            InitSyn::Expr(e) => {
                if ty.is_array() {
                    self.error(
                        e.loc,
                        "array initializer must be an initializer list or string literal",
                    );
                } else {
                    self.scalar_or_record(slot, e, out);
                }
                None
            }
            InitSyn::List(entries, l) => self.resolve_list(slot, (entries, l), out),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::resolve_syn`] of a brace list.
    fn resolve_list(
        &mut self,
        slot: Slot,
        (entries, l): (Vec<InitEntry>, Loc),
        out: &mut Stores,
    ) -> Option<u64> {
        let ty = slot.ty;
        if let Some(e) = self.braced_string(ty, &entries) {
            return Some(self.string_init((ty, 0), e, out));
        }
        if ty.is_scalar() || matches!(ty.kind, TypeKind::VaList) {
            self.braced_scalar(slot, (entries, l), out);
            return None;
        }
        let mut feed = Feed {
            entries: &entries,
            pos: 0,
            out,
        };
        Some(self.init_aggregate((ty, 0), &mut feed, (true, None)))
    }

    // TRLC-LINKS: REQ-TC-051
    fn braced_scalar(&mut self, slot: Slot, (entries, l): (Vec<InitEntry>, Loc), out: &mut Stores) {
        let mut it = entries.into_iter();
        let Some(first) = it.next() else {
            self.zero_scalar(slot, l, out);
            return;
        };
        if !first.desig.is_empty() {
            self.error(l, "designator in initializer for scalar type");
        }
        match first.value {
            InitSyn::Expr(e) => self.scalar_or_record(slot, e, out),
            InitSyn::List(inner, l2) => {
                self.warn(l2, "braces around scalar initializer");
                self.braced_scalar(slot, (inner, l2), out);
            }
        }
        if it.next().is_some() {
            self.warn(l, "excess elements in scalar initializer");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `{}` for a scalar: zero.
    fn zero_scalar(&mut self, slot: Slot, l: Loc, out: &mut Stores) {
        let z = Expr {
            kind: ExprKind::IntConst(0),
            ty: Type::int_(),
            lvalue: false,
            loc: l,
        };
        let v = self.convert_to(z, slot.ty);
        self.store(slot, v, out);
    }

    // TRLC-LINKS: REQ-TC-051
    /// `{ "string" }` for a character array (6.7.9p14 allows the braces).
    fn braced_string(&self, ty: &Type, entries: &[InitEntry]) -> Option<Expr> {
        match entries {
            [InitEntry {
                desig,
                value: InitSyn::Expr(e),
            }] if desig.is_empty() && self.is_string_for_array(ty, e) => Some(e.clone()),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn is_string_for_array(&self, ty: &Type, e: &Expr) -> bool {
        let Some(el) = ty.elem() else { return false };
        let ExprKind::StringLit(sid) = e.skip_noop().kind else {
            return false;
        };
        let sel = &self.tu.strings[sid as usize].elem;
        let elk = el.unqual();
        // Character arrays take plain/u8 literals; wide arrays take literals
        // whose element type is compatible (6.7.9p14-15). `int` and
        // `unsigned int` elements are accepted for each other, both being
        // 32-bit (a common relaxation).
        if elk.is_char_like() || sel.is_char_like() {
            return elk.is_char_like() && sel.is_char_like();
        }
        elk.int_kind().is_some_and(|k| k.bits() == 32)
            && sel.int_kind().is_some_and(|k| k.bits() == 32)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Stores a string literal into a character array; returns the length
    /// used for an unknown-size array.
    fn string_init(&mut self, (ty, off): (&Type, u64), e: Expr, out: &mut Stores) -> u64 {
        let ExprKind::StringLit(sid) = e.skip_noop().kind else {
            return 0;
        };
        let vals = self.tu.strings[sid as usize].values.clone();
        let el = ty.elem().unwrap().unqual();
        let (n, len) = match ty.kind {
            TypeKind::Array(_, Some(n)) => {
                if vals.len() as u64 - 1 > n {
                    self.warn(e.loc, "initializer-string for array is too long");
                }
                (n.min(vals.len() as u64), n)
            }
            _ => (vals.len() as u64, vals.len() as u64),
        };
        let k = el.int_kind().unwrap_or(IntKind::Char);
        for (i, &v) in vals.iter().take(n as usize).enumerate() {
            let val = crate::parse::consteval::norm_int(v as i128, k);
            let value = Expr {
                kind: ExprKind::IntConst(val),
                ty: el.clone(),
                lvalue: false,
                loc: e.loc,
            };
            let item = InitItem {
                offset: off + i as u64,
                ty: el.clone(),
                bitfield: None,
                value,
            };
            out.push(item, 1);
        }
        len
    }

    // TRLC-LINKS: REQ-TC-051
    fn scalar_or_record(&mut self, slot: Slot, e: Expr, out: &mut Stores) {
        let e = self.rvalue(e);
        let v = self.assign_convert(e, slot.ty, "initialization");
        self.store(slot, v, out);
    }

    // TRLC-LINKS: REQ-TC-051
    /// The store of `value` to `slot`.
    fn store(&self, slot: Slot, value: Expr, out: &mut Stores) {
        let item = InitItem {
            offset: slot.off,
            ty: item_type(slot.ty),
            bitfield: slot.bf,
            value,
        };
        out.push(item, self.size_of(slot.ty).unwrap_or(1));
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Stores::restart`] for the sub-object of type `ty` at `off`.
    fn restart(&self, (ty, off): (&Type, u64), out: &mut Stores) {
        out.restart((off, self.size_of(ty).unwrap_or(0)), zero_word);
    }

    // TRLC-LINKS: REQ-TC-051
    /// Initialises one sub-object from the next entry (whose first `d`
    /// designators have been consumed).
    fn init_sub(&mut self, slot: Slot, feed: &mut Feed, d: usize) {
        let entries = feed.entries;
        let ent = &entries[feed.pos];
        // A member of incomplete record type (already an error at its declaration): skip
        // the entry, which nothing could consume (the fuzzer's timeout-7b90586a looped here).
        if slot.ty.is_record() && !self.is_complete(slot.ty) {
            self.error(entry_loc(ent), "initializing an object of incomplete type");
            feed.pos += 1;
            return;
        }
        if d < ent.desig.len() {
            self.designated_sub(slot, feed, d);
            return;
        }
        match ent.value.clone() {
            InitSyn::List(inner, l) => {
                feed.pos += 1;
                self.braced_sub(slot, (inner, l), feed.out);
            }
            InitSyn::Expr(e) => self.expr_sub(slot, e, feed),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::init_sub`] when designator `d` of the entry remains.
    fn designated_sub(&mut self, slot: Slot, feed: &mut Feed, d: usize) {
        if slot.ty.is_array() || slot.ty.is_record() {
            self.init_aggregate((slot.ty, slot.off), feed, (false, Some(d)));
            return;
        }
        let l = match &feed.entry().desig[d] {
            Desig::Field(_, l) | Desig::Index(_, l) => *l,
        };
        self.error(l, "designator in initializer for scalar type");
        feed.pos += 1;
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::init_sub`] from a brace list.
    fn braced_sub(&mut self, slot: Slot, (inner, l): (Vec<InitEntry>, Loc), out: &mut Stores) {
        if let Some(e) = self.braced_string(slot.ty, &inner) {
            self.restart((slot.ty, slot.off), out);
            self.string_init((slot.ty, slot.off), e, out);
        } else if slot.ty.is_array() || slot.ty.is_record() {
            self.restart((slot.ty, slot.off), out);
            let mut feed = Feed {
                entries: &inner,
                pos: 0,
                out,
            };
            self.init_aggregate((slot.ty, slot.off), &mut feed, (true, None));
        } else {
            self.braced_scalar(slot, (inner, l), out);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::init_sub`] from an expression: a string for an array, a record of the same type,
    /// a scalar, or else the start of an elided brace list.
    fn expr_sub(&mut self, slot: Slot, e: Expr, feed: &mut Feed) {
        if slot.ty.is_array() {
            self.array_from_expr(slot, e, feed);
            return;
        }
        let is_record = slot.ty.is_record();
        let same_record = matches!(
            (&slot.ty.kind, &e.ty.kind),
            (TypeKind::Record(a), TypeKind::Record(b)) if a == b
        );
        if is_record && !same_record {
            self.init_elided(slot, feed);
            return;
        }
        let bf = if is_record { None } else { slot.bf };
        feed.pos += 1;
        self.scalar_or_record(Slot { bf, ..slot }, e, feed.out);
    }

    // TRLC-LINKS: REQ-TC-051
    /// An array from an expression: a string literal, or the start of an elided brace list.
    fn array_from_expr(&mut self, slot: Slot, e: Expr, feed: &mut Feed) {
        if self.is_string_for_array(slot.ty, &e) {
            feed.pos += 1;
            self.restart((slot.ty, slot.off), feed.out);
            self.string_init((slot.ty, slot.off), e, feed.out);
            return;
        }
        self.init_elided(slot, feed);
    }

    // TRLC-LINKS: REQ-TC-051
    /// Brace elision into a sub-aggregate. An aggregate without elements (an empty struct,
    /// a zero-length array) takes no entry: the entry is then reported and skipped, so the
    /// enclosing list makes progress (the fuzzer's timeout-7b90586a looped here).
    fn init_elided(&mut self, slot: Slot, feed: &mut Feed) {
        let before = feed.pos;
        self.init_aggregate((slot.ty, slot.off), feed, (false, None));
        if feed.pos == before {
            self.error(
                entry_loc(&feed.entries[before]),
                "initializer for an aggregate without elements",
            );
            feed.pos += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Initialises an aggregate from the entries of `feed`. `owner` is true when
    /// the entries are this aggregate's own brace list; `start` the designator at which the
    /// next entry continues inside it. Returns the number of array elements used (for
    /// unknown-size arrays).
    fn init_aggregate(
        &mut self,
        (ty, off): (&Type, u64),
        feed: &mut Feed,
        (owner, start): (bool, Option<usize>),
    ) -> u64 {
        let mut ctl = AggCtl {
            owner,
            start,
            elided: elided_depth(feed, owner, start),
        };
        match &ty.kind {
            TypeKind::Array(el, len) => {
                let el = (**el).clone();
                let arr = ArrInit {
                    el: &el,
                    esz: self.size_of(&el).unwrap_or(0),
                    len: *len,
                    off,
                };
                self.init_array(&arr, feed, &mut ctl)
            }
            TypeKind::Record(rid) => {
                let mut r = RecInit {
                    rid: *rid,
                    rec: self.tu.records[*rid as usize].clone(),
                    off,
                    fi: 0,
                    done_union: false,
                };
                self.init_record(&mut r, feed, &mut ctl);
                0
            }
            _ => {
                // Scalar reached through brace elision.
                let slot = Slot { ty, off, bf: None };
                self.init_sub(slot, feed, ctl.elided.unwrap_or(0));
                0
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The element loop of [`Self::init_aggregate`]: the number of elements used.
    fn init_array(&mut self, arr: &ArrInit, feed: &mut Feed, ctl: &mut AggCtl) -> u64 {
        let mut idx: u64 = 0;
        let mut maxn: u64 = 0;
        loop {
            if let Some(d) = ctl.start.take() {
                idx = self.array_designated(arr, feed, d).unwrap_or(idx);
                maxn = maxn.max(idx);
                continue;
            }
            let full = arr.len.is_some_and(|n| idx >= n);
            match self.positional(feed, ctl, (full, "excess elements in array initializer")) {
                Step::Stop => break,
                Step::Again => continue,
                Step::Fill(d) => {
                    let slot = Slot {
                        ty: arr.el,
                        off: arr.off + idx * arr.esz,
                        bf: None,
                    };
                    self.init_sub(slot, feed, d);
                    idx += 1;
                    maxn = maxn.max(idx);
                }
            }
        }
        maxn
    }

    // TRLC-LINKS: REQ-TC-051
    /// The entry continuing at designator `d` inside an array: the index after the element it
    /// initialises, or `None` after an error (the entry skipped).
    fn array_designated(&mut self, arr: &ArrInit, feed: &mut Feed, d: usize) -> Option<u64> {
        let entries = feed.entries;
        let i = match &entries[feed.pos].desig[d] {
            Desig::Index(i, l) if arr.len.is_some_and(|n| *i >= n) => {
                self.error(*l, "array index in initializer exceeds array bounds");
                None
            }
            Desig::Index(i, _) => Some(*i),
            Desig::Field(_, l) => {
                self.error(*l, "field name not in record or union initializer");
                None
            }
        };
        let Some(i) = i else {
            feed.pos += 1;
            return None;
        };
        let slot = Slot {
            ty: arr.el,
            off: arr.off + i * arr.esz,
            bf: None,
        };
        self.init_sub(slot, feed, d + 1);
        Some(i + 1)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The member loop of [`Self::init_aggregate`].
    fn init_record(&mut self, r: &mut RecInit, feed: &mut Feed, ctl: &mut AggCtl) {
        loop {
            if let Some(d) = ctl.start.take() {
                self.record_designated(r, feed, d);
                continue;
            }
            let full = r.full();
            let msg = "excess elements in struct or union initializer";
            match self.positional(feed, ctl, (full, msg)) {
                Step::Stop => break,
                Step::Again => continue,
                Step::Fill(d) => {
                    let f = r.rec.fields[r.fi].clone();
                    let slot = Slot {
                        ty: &f.ty,
                        off: r.off + f.offset,
                        bf: f.bitfield,
                    };
                    self.enter_member(r, feed.out);
                    self.init_sub(slot, feed, d);
                    r.leave_member(feed.out);
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The entry continuing at designator `d` inside a record.
    fn record_designated(&mut self, r: &mut RecInit, feed: &mut Feed, d: usize) {
        let entries = feed.entries;
        match &entries[feed.pos].desig[d] {
            Desig::Field(name, l) => match self.find_field(r.rid, name) {
                Some(path) => self.init_member_path(r, (&path, d), feed),
                None => {
                    self.error(
                        *l,
                        format!("unknown field '{name}' specified in initializer"),
                    );
                    feed.pos += 1;
                }
            },
            Desig::Index(_, l) => {
                self.error(*l, "array index in non-array initializer");
                feed.pos += 1;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Initialises the member found at `path` by designator `d`.
    fn init_member_path(&mut self, r: &mut RecInit, (path, d): (&[usize], usize), feed: &mut Feed) {
        r.fi = path[0];
        let f = r.rec.fields[r.fi].clone();
        self.enter_member(r, feed.out);
        if path.len() > 1 {
            // Inside an anonymous member: let it resolve the name.
            self.init_aggregate((&f.ty, r.off + f.offset), feed, (false, Some(d)));
        } else {
            let slot = Slot {
                ty: &f.ty,
                off: r.off + f.offset,
                bf: f.bitfield,
            };
            self.init_sub(slot, feed, d + 1);
        }
        r.leave_member(feed.out);
    }

    // TRLC-LINKS: REQ-TC-051
    /// Member `r.fi` is initialised next: a union that held another member starts again.
    fn enter_member(&self, r: &RecInit, out: &mut Stores) {
        let held = out.member.get(&(r.off, r.rid));
        if r.rec.kind == RecordKind::Union && held.is_some_and(|m| *m != r.fi) {
            self.restart((&Type::new(TypeKind::Record(r.rid)), r.off), out);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The next step of a positional aggregate loop: stop at the end, at a designated entry
    /// that is not ours, or when `full` (excess elements reported by the owner with `msg`).
    fn positional(&mut self, feed: &mut Feed, ctl: &mut AggCtl, (full, msg): (bool, &str)) -> Step {
        if feed.pos >= feed.entries.len() {
            return Step::Stop;
        }
        if !feed.entry().desig.is_empty() && ctl.elided.is_none() {
            // A designated entry: the owner resolves it from its first designator.
            ctl.start = ctl.owner.then_some(0);
            return if ctl.owner { Step::Again } else { Step::Stop };
        }
        if full {
            self.excess(feed, ctl.owner, msg);
            return Step::Stop;
        }
        Step::Fill(ctl.elided.take().unwrap_or(0))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Excess entries in a brace list: the owner reports and skips them.
    fn excess(&mut self, feed: &mut Feed, owner: bool, msg: &str) {
        if owner {
            self.warn(entry_loc(feed.entry()), msg);
            feed.pos = feed.entries.len();
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Evaluates resolved initializer items into a [`StaticInit`].
    pub(super) fn static_init(&mut self, ty: &Type, items: &[InitItem]) -> StaticInit {
        let size = self.size_of(ty).unwrap_or(0);
        let mut words: BTreeMap<u64, StaticValue> = BTreeMap::new();
        for it in items {
            self.static_item(it, &mut words);
        }
        let items = words
            .into_iter()
            .filter(|(_, v)| !matches!(v, StaticValue::Word(0) | StaticValue::Wide(0)))
            .map(|(offset, value)| StaticItem { offset, value })
            .collect();
        StaticInit { size, items }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The words of one initializer item.
    fn static_item(&mut self, it: &InitItem, words: &mut BTreeMap<u64, StaticValue>) {
        let Some(v) = self.eval(&it.value) else {
            self.error(it.value.loc, "initializer element is not constant");
            return;
        };
        if let Some(bf) = it.bitfield {
            self.static_bitfield(it, (bf, v), words);
            return;
        }
        match self.value_words(&it.ty, v) {
            Some(ws) => {
                for (k, w) in ws.into_iter().enumerate() {
                    words.insert(it.offset + k as u64, w);
                }
            }
            None => self.error(
                it.value.loc,
                "initializer element is not a constant of the right kind",
            ),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A bit-field item merged into its word.
    fn static_bitfield(
        &mut self,
        it: &InitItem,
        (bf, v): (BitField, ConstVal),
        words: &mut BTreeMap<u64, StaticValue>,
    ) {
        let ConstVal::Int(i) = v else {
            self.error(it.value.loc, "invalid initializer for bit-field");
            return;
        };
        let mask: u32 = if bf.width == 32 {
            u32::MAX
        } else {
            ((1u64 << bf.width) - 1) as u32
        };
        let cur = match words.get(&it.offset) {
            Some(StaticValue::Word(w)) => *w,
            _ => 0,
        };
        let w = (cur & !(mask << bf.bit)) | (((i as u32) & mask) << bf.bit);
        words.insert(it.offset, StaticValue::Word(w));
    }

    // TRLC-LINKS: REQ-TC-051
    fn value_words(&self, ty: &Type, v: ConstVal) -> Option<Vec<StaticValue>> {
        match (&ty.kind, v) {
            (TypeKind::Int(k), ConstVal::Int(i)) => Some(int_words(*k, i)),
            (TypeKind::Int(k), ConstVal::Addr(t, o)) if k.words() == 1 => {
                Some(vec![StaticValue::Addr {
                    target: t,
                    offset: o,
                }])
            }
            (TypeKind::Float(_), ConstVal::Float(f)) if ty.quals.space.native40() => {
                Some(vec![StaticValue::Wide(f64_to_f40_bits(f))])
            }
            (TypeKind::Float(k), ConstVal::Float(f)) => Some(self.float_words(*k, f)),
            (TypeKind::Fixed(k), ConstVal::Fixed(b)) => Some(fixed_words(*k, b)),
            (TypeKind::Pointer(_), v) => pointer_words(v),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The words of floating value `f` of kind `k`.
    fn float_words(&self, k: FloatKind, f: f64) -> Vec<StaticValue> {
        use StaticValue::Word;
        match self.target.float_bits(k) {
            32 => vec![Word((f as f32).to_bits())],
            40 => {
                let w = sir::arith::f40_words(f64_to_f40_bits(f));
                vec![Word(w[0]), Word(w[1])]
            }
            _ => {
                let b = f.to_bits();
                vec![Word(b as u32), Word((b >> 32) as u32)]
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-051
/// The words of integer value `i` of kind `k`.
fn int_words(k: IntKind, i: i64) -> Vec<StaticValue> {
    use StaticValue::Word;
    if k.words() == 2 {
        vec![Word(i as u32), Word((i >> 32) as u32)]
    } else {
        vec![Word(i as u32)]
    }
}

// TRLC-LINKS: REQ-TC-051
/// The words of fixed-point raw bits `b` of kind `k`.
fn fixed_words(k: FixedKind, b: i128) -> Vec<StaticValue> {
    use StaticValue::Word;
    if k.accum {
        // 80 bits, least significant word first, top word sign-extended.
        vec![
            Word(b as u32),
            Word((b >> 32) as u32),
            Word((b >> 64) as u32),
        ]
    } else {
        vec![Word(b as u32)]
    }
}

// TRLC-LINKS: REQ-TC-051
/// The word of a pointer value (an integer or an address).
fn pointer_words(v: ConstVal) -> Option<Vec<StaticValue>> {
    match v {
        ConstVal::Int(i) => Some(vec![StaticValue::Word(i as u32)]),
        ConstVal::Addr(t, o) => Some(vec![StaticValue::Addr {
            target: t,
            offset: o,
        }]),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// The designator count of the next entry when an aggregate is entered by brace elision with
/// an entry whose designators the caller applied (that entry initialises its first element).
fn elided_depth(feed: &Feed, owner: bool, start: Option<usize>) -> Option<usize> {
    if owner || start.is_some() {
        return None;
    }
    let n = feed.entries.get(feed.pos)?.desig.len();
    (n > 0).then_some(n)
}

// TRLC-LINKS: REQ-TC-051
/// A zero stored to the word at `offset`.
fn zero_word(offset: u64) -> InitItem {
    let ty = Type::int_();
    let value = Expr {
        kind: ExprKind::IntConst(0),
        ty: ty.clone(),
        lvalue: false,
        loc: Loc::default(),
    };
    InitItem {
        offset,
        ty,
        bitfield: None,
        value,
    }
}

// TRLC-LINKS: REQ-TC-051
fn with_len(ty: &Type, n: u64) -> Type {
    match &ty.kind {
        TypeKind::Array(e, _) => Type {
            kind: TypeKind::Array(e.clone(), Some(n)),
            quals: ty.quals,
        },
        _ => ty.clone(),
    }
}

// TRLC-LINKS: REQ-TC-051
fn entry_loc(e: &InitEntry) -> Loc {
    match &e.value {
        InitSyn::Expr(x) => x.loc,
        InitSyn::List(_, l) => *l,
    }
}

// TRLC-LINKS: REQ-TC-051
#[allow(dead_code)]
fn is_brace(t: &Tk) -> bool {
    matches!(t, Tk::Punct(p) if p == "{")
}

// TRLC-LINKS: REQ-TC-1526
/// The type of an initializer item: the slot's without qualifiers, except that a native
/// 40-bit object (`__dm40`, `__pm40`) stays one, as its value is one word.
fn item_type(ty: &Type) -> Type {
    let mut t = ty.unqual();
    if ty.quals.space.native40() {
        t.quals.space = ty.quals.space;
    }
    t
}
