// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! The floating formats a translation unit's interface depends on (`sir::FloatAbi`): the
//! formats of `double` and `long double` where they reach another unit, through a symbol with
//! external linkage that is defined or used, or through a variadic argument or `va_arg`. A
//! unit without them links with code of any `-fdouble` (ADI's `-double-size-any`, here
//! found by the compiler).

use super::Cx;
use crate::ast::{Linkage, SymbolKind};
use crate::types::{FloatKind, RecordId, Type as CType, TypeKind};

impl Cx<'_> {
    // TRLC-LINKS: REQ-TC-1465
    /// Notes the formats the type `t` involves: through pointers, arrays, members and
    /// function types.
    pub(super) fn note_float_abi(&mut self, t: &CType) {
        let mut seen = Vec::new();
        self.note_type(t, &mut seen);
    }

    // TRLC-LINKS: REQ-TC-1465
    fn note_type(&mut self, t: &CType, seen: &mut Vec<RecordId>) {
        match &t.kind {
            TypeKind::Float(FloatKind::Double) => {
                self.m.float_abi.double = self.tu.target.double.bits();
            }
            TypeKind::Float(FloatKind::LongDouble) => {
                self.m.float_abi.long_double = self.tu.target.long_double.bits();
            }
            TypeKind::Pointer(p) | TypeKind::Array(p, _) => self.note_type(p, seen),
            TypeKind::Function(f) => {
                for t in std::iter::once(&f.ret).chain(&f.params) {
                    self.note_type(t, seen);
                }
            }
            TypeKind::Record(id) => self.note_record(*id, seen),
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-1465
    /// Notes the formats of the members of record `id` (once).
    fn note_record(&mut self, id: RecordId, seen: &mut Vec<RecordId>) {
        if seen.contains(&id) {
            return;
        }
        seen.push(id);
        let tu = self.tu;
        for f in &tu.record(id).fields {
            self.note_type(&f.ty, seen);
        }
    }

    // TRLC-LINKS: REQ-TC-1465
    /// Notes the formats of every symbol with external linkage that the unit defines or uses.
    pub(super) fn note_symbols_float_abi(&mut self) {
        let tu = self.tu;
        for s in &tu.symbols {
            let linked = s.linkage == Linkage::External
                && matches!(s.kind, SymbolKind::Object | SymbolKind::Function);
            if linked && (s.defined || s.used) {
                self.note_float_abi(&s.ty);
            }
        }
    }
}
