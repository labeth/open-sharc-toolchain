// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Statements (6.8).

use super::token::Tk;
use super::{Parser, SwitchCtx};
use crate::ast::*;
use crate::diag::Loc;
use crate::types::Type;

// TRLC-LINKS: REQ-TC-051
fn st(kind: StmtKind, loc: Loc) -> Stmt {
    Stmt {
        kind,
        loc,
        pragmas: vec![],
    }
}

impl Parser<'_> {
    // TRLC-LINKS: REQ-TC-051
    /// Block items up to (not including) the closing brace.
    pub(super) fn block_items(&mut self) -> Vec<Stmt> {
        let mut items = Vec::new();
        while !self.is("}") && !self.at_eof() && !self.too_many_errors() {
            let start = self.pos;
            self.take_pragmas();
            if self.is("}") {
                self.trailing_pragmas(&mut items);
                break;
            }
            if self.block_item(&mut items) {
                self.finish_item(start);
            }
        }
        items
    }

    // TRLC-LINKS: REQ-TC-051
    /// Trailing pragmas stay in their block, on a null statement.
    fn trailing_pragmas(&mut self, items: &mut Vec<Stmt>) {
        let pragmas = std::mem::take(&mut self.pending_pragmas);
        if !pragmas.is_empty() {
            let loc = self.loc();
            items.push(Stmt {
                kind: StmtKind::Null,
                loc,
                pragmas,
            });
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// One block item (a declaration or a statement) into `items`; false after a static
    /// assertion or a declaration without specifiers (no overflow report, no progress check).
    fn block_item(&mut self, items: &mut Vec<Stmt>) -> bool {
        if self.is("_Static_assert") {
            self.static_assert();
            return false;
        }
        if !self.starts_declaration() {
            items.push(self.statement());
            return true;
        }
        let loc = self.loc();
        let Some(spec) = self.decl_spec(true) else {
            return false;
        };
        let pragmas = std::mem::take(&mut self.pending_pragmas);
        self.pending_pragmas = pragmas.clone();
        let decls = self.declaration_rest(spec, false);
        // Pragmas not consumed by a symbol stay pending for the next statement.
        if !decls.is_empty() {
            items.push(Stmt {
                kind: StmtKind::Decl(decls),
                loc,
                pragmas: vec![],
            });
        }
        true
    }

    // TRLC-LINKS: REQ-TC-051
    /// After a block item: reports constant overflow and skips a token when nothing was consumed.
    fn finish_item(&mut self, start: usize) {
        self.flush_overflow();
        if self.pos == start {
            self.bump();
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn label_id(&mut self, name: &str) -> LabelId {
        let f = self.func.as_mut().unwrap();
        if let Some(i) = f.labels.iter().position(|l| l == name) {
            return i as LabelId;
        }
        f.labels.push(name.to_string());
        f.label_defined.push(false);
        (f.labels.len() - 1) as LabelId
    }

    // TRLC-LINKS: REQ-TC-051
    /// statement (6.8), with pending pragmas attached.
    pub(super) fn statement(&mut self) -> Stmt {
        self.take_pragmas();
        let pragmas = std::mem::take(&mut self.pending_pragmas);
        self.depth += 1;
        let mut s = if self.depth > super::MAX_DEPTH {
            let l = self.loc();
            self.error(l, "statement nested too deeply");
            self.skip_to_semi();
            st(StmtKind::Null, l)
        } else {
            self.statement_inner()
        };
        self.depth -= 1;
        s.pragmas = pragmas;
        s
    }

    // TRLC-LINKS: REQ-TC-051
    fn statement_inner(&mut self) -> Stmt {
        let loc = self.loc();
        if self.ident().is_some() && self.is_at(1, ":") {
            return self.labeled_statement(loc);
        }
        let Tk::Ident(kw) = self.peek().clone() else {
            if self.is("{") {
                return self.compound();
            }
            if self.eat(";") {
                return st(StmtKind::Null, loc);
            }
            return self.expr_statement();
        };
        self.keyword_statement(&kw, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A statement that starts with identifier `kw` (a keyword or an expression).
    fn keyword_statement(&mut self, kw: &str, loc: Loc) -> Stmt {
        match kw {
            "case" => self.case_statement(loc),
            "default" => self.default_statement(loc),
            "if" | "switch" => self.selection_statement(kw, loc),
            "while" | "do" | "for" => self.iteration_statement(kw, loc),
            "goto" | "continue" | "break" | "return" => self.jump_statement(kw, loc),
            "asm" | "__asm__" | "__asm" => {
                let a = self.asm_statement();
                st(StmtKind::Asm(a), loc)
            }
            _ => self.expr_statement(),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `if` or `switch` (6.8.4).
    fn selection_statement(&mut self, kw: &str, loc: Loc) -> Stmt {
        if kw == "if" {
            self.if_statement(loc)
        } else {
            self.switch_statement(loc)
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `while`, `do` or `for` (6.8.5).
    fn iteration_statement(&mut self, kw: &str, loc: Loc) -> Stmt {
        match kw {
            "while" => self.while_statement(loc),
            "do" => self.do_statement(loc),
            _ => self.for_statement(loc),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `goto`, `continue`, `break` or `return` (6.8.6).
    fn jump_statement(&mut self, kw: &str, loc: Loc) -> Stmt {
        match kw {
            "goto" => self.goto_statement(loc),
            "continue" => self.continue_statement(loc),
            "break" => self.break_statement(loc),
            _ => self.return_statement(loc),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `name: statement` (6.8.1).
    fn labeled_statement(&mut self, loc: Loc) -> Stmt {
        let Tk::Ident(name) = self.bump().tk else {
            unreachable!()
        };
        self.bump();
        let id = self.label_id(&name);
        if self.func.as_ref().unwrap().label_defined[id as usize] {
            self.error(loc, format!("duplicate label '{name}'"));
        }
        self.func.as_mut().unwrap().label_defined[id as usize] = true;
        let mut a = Vec::new();
        self.attributes(&mut a);
        let body = self.labeled_body();
        st(
            StmtKind::Label {
                label: id,
                body: Box::new(body),
            },
            loc,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    /// `case constant-expression: statement` (6.8.1).
    fn case_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        let e = self.conditional_expr();
        let v = self.eval_int(&e);
        if self.is("...") {
            self.error(loc, "case ranges are not supported");
            self.bump();
            self.conditional_expr();
        }
        self.expect(":");
        let Some(sw) = self.func.as_ref().and_then(|f| f.switches.last()) else {
            self.error(loc, "'case' label not within a switch statement");
            return self.labeled_body();
        };
        let ty = sw.ty.clone();
        let v = self.case_value(v, &e, &ty);
        let id = self.add_case(v, loc);
        let body = self.labeled_body();
        st(
            StmtKind::Case {
                id,
                value: v,
                body: Box::new(body),
            },
            loc,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    /// The value of case label `e` (evaluated to `v`) converted to the controlling type `ty`.
    fn case_value(&mut self, v: Option<(i64, bool)>, e: &Expr, ty: &Type) -> i64 {
        let Some((v, _)) = v else {
            self.error(e.loc, "case label does not reduce to an integer constant");
            return 0;
        };
        match self.convert(super::ConstVal::Int(v), &e.ty, ty) {
            Some(super::ConstVal::Int(c)) => c,
            _ => v,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Records case value `v` in the innermost switch: its case id (a duplicate is an error).
    fn add_case(&mut self, v: i64, loc: Loc) -> u32 {
        let f = self.func.as_mut().unwrap();
        let id = f.next_case;
        f.next_case += 1;
        let sw = f.switches.last_mut().unwrap();
        let dup = sw.cases.iter().any(|c| c.0 == v);
        if !dup {
            sw.cases.push((v, id));
        } else {
            self.error(loc, format!("duplicate case value {v}"));
        }
        id
    }

    // TRLC-LINKS: REQ-TC-051
    /// `default: statement` (6.8.1).
    fn default_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        self.expect(":");
        let f = self.func.as_mut().unwrap();
        let id = f.next_case;
        f.next_case += 1;
        let msg = match f.switches.last_mut() {
            None => Some("'default' label not within a switch statement"),
            Some(sw) => {
                let dup = sw.default.is_some();
                sw.default = Some(id);
                dup.then_some("multiple default labels in one switch")
            }
        };
        if let Some(m) = msg {
            self.error(loc, m);
        }
        let body = self.labeled_body();
        st(
            StmtKind::Default {
                id,
                body: Box::new(body),
            },
            loc,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    /// `( expression )` as a condition.
    fn paren_condition(&mut self) -> Expr {
        self.expect("(");
        let c = self.expression();
        let c = self.condition(c);
        self.expect(")");
        c
    }

    // TRLC-LINKS: REQ-TC-051
    fn if_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        let c = self.paren_condition();
        let then = self.sub_statement();
        let els = if self.eat("else") {
            Some(Box::new(self.sub_statement()))
        } else {
            None
        };
        st(
            StmtKind::If {
                cond: c,
                then: Box::new(then),
                els,
            },
            loc,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    fn switch_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        self.expect("(");
        let c = self.expression();
        self.expect(")");
        let c = self.rvalue(c);
        let c = if c.ty.is_integer() {
            self.promote(c)
        } else {
            self.error(c.loc, "switch quantity not an integer");
            self.error_expr(c.loc)
        };
        let ty = c.ty.clone();
        self.func.as_mut().unwrap().switches.push(SwitchCtx {
            ty,
            cases: vec![],
            default: None,
        });
        self.func.as_mut().unwrap().breakables += 1;
        let body = self.sub_statement();
        let f = self.func.as_mut().unwrap();
        f.breakables -= 1;
        let sw = f.switches.pop().unwrap();
        st(
            StmtKind::Switch {
                cond: c,
                body: Box::new(body),
                cases: sw.cases,
                default: sw.default,
            },
            loc,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    fn while_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        let c = self.paren_condition();
        let body = self.loop_body();
        st(
            StmtKind::While {
                cond: c,
                body: Box::new(body),
            },
            loc,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    fn do_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        let body = self.loop_body();
        self.expect("while");
        let c = self.paren_condition();
        self.expect(";");
        st(
            StmtKind::DoWhile {
                body: Box::new(body),
                cond: c,
            },
            loc,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    fn for_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        self.expect("(");
        self.push_scope();
        let init = self.for_init();
        let cond = if self.is(";") {
            None
        } else {
            let c = self.expression();
            Some(self.condition(c))
        };
        self.expect(";");
        let step = if self.is(")") {
            None
        } else {
            let e = self.expression();
            Some(self.discard(e))
        };
        self.expect(")");
        let body = self.loop_body();
        self.pop_scope();
        st(
            StmtKind::For {
                init,
                cond,
                step,
                body: Box::new(body),
            },
            loc,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    /// The first clause of `for`, with its `;`.
    fn for_init(&mut self) -> Option<Box<Stmt>> {
        if self.eat(";") {
            return None;
        }
        if self.is("_Static_assert") {
            self.static_assert();
            return None;
        }
        let l = self.loc();
        if self.starts_declaration() {
            return Some(Box::new(self.for_declaration(l)));
        }
        let e = self.expression();
        let e = self.discard(e);
        self.expect(";");
        Some(Box::new(st(StmtKind::Expr(e), l)))
    }

    // TRLC-LINKS: REQ-TC-051
    /// A declaration as the first clause of `for` (6.8.5p3: automatic or register only).
    fn for_declaration(&mut self, l: Loc) -> Stmt {
        let spec = self.decl_spec(true).unwrap_or_else(|| self.default_spec(l));
        if matches!(
            spec.storage,
            Some(super::decl::Sc::Static | super::decl::Sc::Extern | super::decl::Sc::Typedef)
        ) {
            self.error(
                l,
                "declaration of non-automatic variable in 'for' loop initial declaration",
            );
        }
        let d = self.declaration_rest(spec, false);
        st(StmtKind::Decl(d), l)
    }

    // TRLC-LINKS: REQ-TC-051
    fn goto_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        if self.is("*") {
            self.error(loc, "computed goto is not supported");
            self.skip_to_semi();
            return st(StmtKind::Null, loc);
        }
        let Some((name, nl)) = self.expect_ident() else {
            self.skip_to_semi();
            return st(StmtKind::Null, loc);
        };
        let id = self.label_id(&name);
        self.func.as_mut().unwrap().label_uses.push((id, nl));
        self.expect(";");
        st(StmtKind::Goto(id), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    fn continue_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        if self.func.as_ref().unwrap().loops == 0 {
            self.error(loc, "continue statement not within a loop");
        }
        self.expect(";");
        st(StmtKind::Continue, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    fn break_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        if self.func.as_ref().unwrap().breakables == 0 {
            self.error(loc, "break statement not within loop or switch");
        }
        self.expect(";");
        st(StmtKind::Break, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    fn return_statement(&mut self, loc: Loc) -> Stmt {
        self.bump();
        let ret = self.func.as_ref().unwrap().ret.clone();
        let v = if self.is(";") {
            if !ret.is_void() {
                self.warn(
                    loc,
                    "'return' with no value, in function returning non-void",
                );
            }
            None
        } else {
            Some(self.return_value(&ret, loc))
        };
        self.expect(";");
        st(StmtKind::Return(v), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The operand of `return` converted to the return type `ret`.
    fn return_value(&mut self, ret: &Type, loc: Loc) -> Expr {
        let e = self.expression();
        if !ret.is_void() {
            let e = self.rvalue(e);
            return self.assign_convert(e, ret, "return");
        }
        if !e.ty.is_void() {
            self.warn(loc, "'return' with a value, in function returning void");
        }
        self.discard(e)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Converts an expression evaluated for side effects (value discarded).
    fn discard(&mut self, e: Expr) -> Expr {
        if e.ty.is_void() {
            e
        } else {
            self.rvalue(e)
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn expr_statement(&mut self) -> Stmt {
        let loc = self.loc();
        let e = self.expression();
        let e = self.discard(e);
        if !self.expect(";") {
            self.skip_to_semi();
        }
        st(StmtKind::Expr(e), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    fn labeled_body(&mut self) -> Stmt {
        if self.is("}") {
            // C2x allows labels at the end of a block; accept with a warning.
            let l = self.loc();
            self.warn(l, "label at end of compound statement");
            return st(StmtKind::Null, l);
        }
        if self.is("_Static_assert") {
            let l = self.loc();
            self.static_assert();
            return st(StmtKind::Null, l);
        }
        if self.starts_declaration() {
            let l = self.loc();
            self.warn(
                l,
                "a label can only be part of a statement and a declaration is not a statement",
            );
            let spec = self.decl_spec(true).unwrap_or_else(|| self.default_spec(l));
            let d = self.declaration_rest(spec, false);
            return st(StmtKind::Decl(d), l);
        }
        self.statement()
    }

    // TRLC-LINKS: REQ-TC-051
    /// A sub-statement of a selection/iteration statement has its own block
    /// scope (6.8.4p3, 6.8.5p5).
    fn sub_statement(&mut self) -> Stmt {
        self.push_scope();
        let s = self.statement();
        self.pop_scope();
        s
    }

    // TRLC-LINKS: REQ-TC-051
    fn loop_body(&mut self) -> Stmt {
        let f = self.func.as_mut().unwrap();
        f.loops += 1;
        f.breakables += 1;
        let s = self.sub_statement();
        let f = self.func.as_mut().unwrap();
        f.loops -= 1;
        f.breakables -= 1;
        s
    }

    // TRLC-LINKS: REQ-TC-051
    fn compound(&mut self) -> Stmt {
        let loc = self.loc();
        self.bump();
        self.push_scope();
        let items = self.block_items();
        self.pop_scope();
        self.expect("}");
        st(StmtKind::Compound(items), loc)
    }

    /// `asm [volatile] ( "template" [: outputs [: inputs [: clobbers]]] ) ;`
    pub(super) fn asm_statement(&mut self) -> AsmStmt {
        self.bump();
        let mut a = AsmStmt {
            template: String::new(),
            volatile: false,
            outputs: vec![],
            inputs: vec![],
            clobbers: vec![],
        };
        while self.asm_qualifier() {
            self.bump();
            a.volatile = true;
        }
        self.expect("(");
        a.template = self.asm_template();
        for part in 0..3 {
            if !self.eat(":") {
                break;
            }
            self.asm_operands(part, &mut a);
        }
        self.expect(")");
        self.expect(";");
        a
    }

    /// Whether an asm qualifier (volatile, goto or inline) comes next.
    fn asm_qualifier(&self) -> bool {
        ["volatile", "__volatile__", "__volatile", "goto", "inline"]
            .iter()
            .any(|q| self.is(q))
    }

    /// The template string of an asm statement (empty after an error).
    fn asm_template(&mut self) -> String {
        if let Tk::Str(v, _) = self.peek().clone() {
            self.bump();
            return to_string(&v);
        }
        let l = self.loc();
        self.error(l, "expected string literal in asm");
        String::new()
    }

    /// The comma-separated operands of section `part` (0 outputs, 1 inputs, 2 clobbers).
    fn asm_operands(&mut self, part: u32, a: &mut AsmStmt) {
        loop {
            if self.is(":") || self.is(")") {
                break;
            }
            if !self.asm_operand(part, a) || !self.eat(",") {
                break;
            }
        }
    }

    /// One operand `[name] "constraint" (expr)` or clobber `"reg"`; false after an error.
    fn asm_operand(&mut self, part: u32, a: &mut AsmStmt) -> bool {
        if self.eat("[") {
            self.expect_ident();
            self.expect("]");
        }
        let Tk::Str(c, _) = self.peek().clone() else {
            let l = self.loc();
            self.error(l, "expected string literal in asm operand");
            return false;
        };
        self.bump();
        let c = to_string(&c);
        if part == 2 {
            a.clobbers.push(c);
        } else {
            self.asm_value(part == 0, c, a);
        }
        true
    }

    /// The `(expr)` of an output (an lvalue) or input operand with constraint `c`.
    fn asm_value(&mut self, output: bool, c: String, a: &mut AsmStmt) {
        self.expect("(");
        let e = self.expression();
        self.expect(")");
        if !output {
            let e = self.rvalue(e);
            a.inputs.push((c, e));
            return;
        }
        if !e.lvalue {
            self.error(e.loc, "asm output operand is not an lvalue");
        }
        a.outputs.push((c, e));
    }
}

fn to_string(v: &[u32]) -> String {
    v.iter().filter_map(|&c| char::from_u32(c)).collect()
}
