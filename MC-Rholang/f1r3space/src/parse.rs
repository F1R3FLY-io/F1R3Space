//! Surface syntax: a small recursive-descent parser for terms and formulae,
//! plus a printer. The grammar is the ASCII rendering of Sections 2.1 and 8.1
//! of the semantics note.
//!
//! ```text
//! proc  := par
//! par   := atom ('|' atom)*
//! atom  := '0' | '(' proc ')' | '*' name
//!        | 'for' '(' bind ('&' bind)* ')' '{' proc '}'
//!        | 'new' id (',' id)* 'in' '{' proc '}'
//!        | name '!' '(' proc ')'
//! bind  := id ('<-' | '<=') name
//! name  := '@' '(' proc ')' | '@' atom | id
//!
//! form  := iff | imp | disj | conj | comp | unary | atomf   (loosest first)
//! comp  := unary ('|' unary)*
//! unary := '~' unary | 'rev' id '.' unary | 'hide' name '.' unary
//!        | 'fresh' id 'notin' nform '.' unary
//!        | 'exists' id ':' nform '.' unary | 'forall' ...
//!        | 'ev' unary | 'always' unary
//!        | 'maxfix' id '(' ids ')' '.' unary | 'minfix' ...
//!        | '<' modal '>' unary | '[' modal ']' unary | atomf
//! modal := 'tau' | nform '!' nform | nform '?' id
//! atomf := 'tt' | 'ff' | '0' | '#' ('='|'<'|'>') int
//!        | 'free' '(' name ')' | '*' nform | name ':' nform
//!        | 'guar' '[' nform ']' '(' form ',' form ')'
//!        | id '(' names ')' | '(' form ')'
//! nform := 'topN' | 'botN' | '~' nform | '@' '(' form ')' | '{' name '}'
//!        | nform ('/\' | '\/') nform | '(' nform ')'
//! ```

use crate::logic::{CountOp, Form, NForm, NameExpr};
use crate::term::{Arena, Comp, Name, TermId};

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Id(String),
    Int(u32),
    Sym(String),
    Eof,
}

fn lex(src: &str) -> Result<Vec<Tok>, String> {
    let b: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    let multi = ["<-", "<=", "/\\", "\\/", "=>", "<=>", "|>"];
    while i < b.len() {
        let c = b[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '/' && i + 1 < b.len() && b[i + 1] == '/' {
            while i < b.len() && b[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c.is_ascii_digit() {
            let s = i;
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
            let t: String = b[s..i].iter().collect();
            out.push(Tok::Int(t.parse::<u32>().map_err(|e| e.to_string())?));
            continue;
        }
        if c.is_alphabetic() || c == '_' {
            let s = i;
            while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_' || b[i] == '\'') {
                i += 1;
            }
            out.push(Tok::Id(b[s..i].iter().collect()));
            continue;
        }
        // longest-match symbols
        let mut matched = false;
        for m in multi.iter() {
            let mc: Vec<char> = m.chars().collect();
            if i + mc.len() <= b.len() && b[i..i + mc.len()] == mc[..] {
                // "<=" must not shadow "<=>"
                if *m == "<=" && i + 3 <= b.len() && b[i + 2] == '>' {
                    continue;
                }
                out.push(Tok::Sym((*m).to_string()));
                i += mc.len();
                matched = true;
                break;
            }
        }
        if matched {
            continue;
        }
        out.push(Tok::Sym(c.to_string()));
        i += 1;
    }
    out.push(Tok::Eof);
    Ok(out)
}

#[derive(Clone)]
enum Frame {
    Nu(Vec<String>),
    Var(Vec<String>),
}

pub struct Parser<'a> {
    toks: Vec<Tok>,
    pos: usize,
    scopes: Vec<Frame>,
    pub arena: &'a mut Arena,
}

impl<'a> Parser<'a> {
    pub fn new(arena: &'a mut Arena, src: &str) -> Result<Parser<'a>, String> {
        Ok(Parser { toks: lex(src)?, pos: 0, scopes: Vec::new(), arena })
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.pos]
    }
    fn bump(&mut self) -> Tok {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }
    fn eat_sym(&mut self, s: &str) -> bool {
        if *self.peek() == Tok::Sym(s.to_string()) {
            self.bump();
            true
        } else {
            false
        }
    }
    fn expect_sym(&mut self, s: &str) -> Result<(), String> {
        if self.eat_sym(s) {
            Ok(())
        } else {
            Err(format!("expected `{}`, found {:?}", s, self.peek()))
        }
    }
    fn eat_kw(&mut self, k: &str) -> bool {
        if *self.peek() == Tok::Id(k.to_string()) {
            self.bump();
            true
        } else {
            false
        }
    }
    fn peek_kw(&self, k: &str) -> bool {
        *self.peek() == Tok::Id(k.to_string())
    }
    fn ident(&mut self) -> Result<String, String> {
        match self.bump() {
            Tok::Id(s) => Ok(s),
            t => Err(format!("expected identifier, found {:?}", t)),
        }
    }

    // -------------------------------------------------------------- scoping

    fn lookup(&self, id: &str) -> Option<Name> {
        let mut nu_depth = 0u32;
        let mut var_depth = 0u32;
        for fr in self.scopes.iter().rev() {
            match fr {
                Frame::Nu(ns) => {
                    if let Some(i) = ns.iter().position(|s| s == id) {
                        return Some(Name::Nu(nu_depth + i as u32));
                    }
                    nu_depth += ns.len() as u32;
                }
                Frame::Var(vs) => {
                    if let Some(i) = vs.iter().position(|s| s == id) {
                        return Some(Name::Var(var_depth + i as u32));
                    }
                    var_depth += vs.len() as u32;
                }
            }
        }
        None
    }

    // ---------------------------------------------------------------- terms

    pub fn parse_proc(&mut self) -> Result<TermId, String> {
        let mut parts = vec![self.parse_atom_proc()?];
        while self.eat_sym("|") {
            parts.push(self.parse_atom_proc()?);
        }
        Ok(self.arena.par(&parts))
    }

    fn parse_atom_proc(&mut self) -> Result<TermId, String> {
        if let Tok::Int(0) = self.peek() {
            self.bump();
            return Ok(self.arena.zero());
        }
        if self.eat_sym("(") {
            let p = self.parse_proc()?;
            self.expect_sym(")")?;
            return Ok(p);
        }
        if self.eat_sym("*") {
            let n = self.parse_name()?;
            return Ok(self.arena.drop_name(n));
        }
        if self.peek_kw("for") {
            self.bump();
            self.expect_sym("(")?;
            let mut vars = Vec::new();
            let mut subjs = Vec::new();
            let mut persistent = None;
            loop {
                let v = self.ident()?;
                let p = if self.eat_sym("<-") {
                    false
                } else if self.eat_sym("<=") {
                    true
                } else {
                    return Err("expected `<-` or `<=` in a bind".into());
                };
                match persistent {
                    None => persistent = Some(p),
                    Some(q) if q != p => {
                        return Err("persistence is a property of the whole receipt".into())
                    }
                    _ => {}
                }
                let s = self.parse_name()?;
                vars.push(v);
                subjs.push(s);
                if !self.eat_sym("&") {
                    break;
                }
            }
            self.expect_sym(")")?;
            self.expect_sym("{")?;
            self.scopes.push(Frame::Var(vars));
            let body = self.parse_proc()?;
            self.scopes.pop();
            self.expect_sym("}")?;
            return Ok(self.arena.recv(persistent.unwrap(), subjs, body));
        }
        if self.peek_kw("new") {
            self.bump();
            let mut names = vec![self.ident()?];
            while self.eat_sym(",") {
                names.push(self.ident()?);
            }
            if !self.eat_kw("in") {
                return Err("expected `in` after `new`".into());
            }
            self.expect_sym("{")?;
            let count = names.len() as u32;
            self.scopes.push(Frame::Nu(names));
            let body = self.parse_proc()?;
            self.scopes.pop();
            self.expect_sym("}")?;
            return Ok(self.arena.new_scope(count, body));
        }
        // must be a send
        let subj = self.parse_name()?;
        self.expect_sym("!")?;
        self.expect_sym("(")?;
        let payload = self.parse_proc()?;
        self.expect_sym(")")?;
        Ok(self.arena.send(subj, payload))
    }

    fn parse_name(&mut self) -> Result<Name, String> {
        if self.eat_sym("@") {
            let p = if self.eat_sym("(") {
                let p = self.parse_proc()?;
                self.expect_sym(")")?;
                p
            } else {
                self.parse_atom_proc()?
            };
            return Ok(self.arena.quote(p));
        }
        let id = self.ident()?;
        self.lookup(&id)
            .ok_or_else(|| format!("unbound name `{}`", id))
    }

    // ------------------------------------------------------------- formulae

    pub fn parse_form(&mut self) -> Result<Form, String> {
        self.f_iff()
    }

    fn f_iff(&mut self) -> Result<Form, String> {
        let mut l = self.f_imp()?;
        while self.eat_sym("<=>") {
            let r = self.f_imp()?;
            l = Form::Iff(Box::new(l), Box::new(r));
        }
        Ok(l)
    }
    fn f_imp(&mut self) -> Result<Form, String> {
        let l = self.f_disj()?;
        if self.eat_sym("=>") {
            let r = self.f_imp()?;
            return Ok(Form::Implies(Box::new(l), Box::new(r)));
        }
        Ok(l)
    }
    fn f_disj(&mut self) -> Result<Form, String> {
        let mut l = self.f_conj()?;
        while self.eat_sym("\\/") {
            let r = self.f_conj()?;
            l = Form::Or(Box::new(l), Box::new(r));
        }
        Ok(l)
    }
    fn f_conj(&mut self) -> Result<Form, String> {
        let mut l = self.f_comp()?;
        while self.eat_sym("/\\") {
            let r = self.f_comp()?;
            l = Form::And(Box::new(l), Box::new(r));
        }
        Ok(l)
    }
    fn f_comp(&mut self) -> Result<Form, String> {
        let mut l = self.f_unary()?;
        while self.eat_sym("|") {
            let r = self.f_unary()?;
            l = Form::Comp(Box::new(l), Box::new(r));
        }
        Ok(l)
    }

    fn f_unary(&mut self) -> Result<Form, String> {
        if self.eat_sym("~") {
            return Ok(Form::Not(Box::new(self.f_unary()?)));
        }
        if self.peek_kw("rev") {
            self.bump();
            let id = self.ident()?;
            self.expect_sym(".")?;
            let body = self.f_unary()?;
            // `rev a. F` binds a fresh unforgeable name to `a`, then reveals.
            return Ok(Form::Fresh {
                var: id.clone(),
                ns: NForm::Bot,
                body: Box::new(Form::Reveal {
                    name: NameExpr::Var(id),
                    body: Box::new(body),
                }),
            });
        }
        if self.peek_kw("hide") {
            self.bump();
            let n = self.parse_fname()?;
            self.expect_sym(".")?;
            let body = self.f_unary()?;
            return Ok(Form::Hide { name: n, body: Box::new(body) });
        }
        if self.peek_kw("fresh") {
            self.bump();
            let id = self.ident()?;
            let ns = if self.eat_kw("notin") { self.parse_nform()? } else { NForm::Bot };
            self.expect_sym(".")?;
            let body = self.f_unary()?;
            return Ok(Form::Fresh { var: id, ns, body: Box::new(body) });
        }
        if self.peek_kw("exists") || self.peek_kw("forall") {
            let univ = self.peek_kw("forall");
            self.bump();
            let id = self.ident()?;
            let ns = if self.eat_sym(":") { self.parse_nform()? } else { NForm::Top };
            self.expect_sym(".")?;
            let body = Box::new(self.f_unary()?);
            return Ok(if univ {
                Form::Forall { var: id, ns, body }
            } else {
                Form::Exists { var: id, ns, body }
            });
        }
        if self.peek_kw("ev") {
            self.bump();
            return Ok(Form::Eventually(Box::new(self.f_unary()?)));
        }
        if self.peek_kw("always") {
            self.bump();
            return Ok(Form::Always(Box::new(self.f_unary()?)));
        }
        if self.peek_kw("maxfix") || self.peek_kw("minfix") {
            let max = self.peek_kw("maxfix");
            self.bump();
            let var = self.ident()?;
            let mut params = Vec::new();
            if self.eat_sym("(") {
                if !self.eat_sym(")") {
                    loop {
                        params.push(self.ident()?);
                        if !self.eat_sym(",") {
                            break;
                        }
                    }
                    self.expect_sym(")")?;
                }
            }
            self.expect_sym(".")?;
            let body = Box::new(self.f_unary()?);
            return Ok(if max {
                Form::MaxFix { var, params, body }
            } else {
                Form::MinFix { var, params, body }
            });
        }
        if self.eat_sym("<") {
            let m = self.parse_modal()?;
            self.expect_sym(">")?;
            let body = Box::new(self.f_unary()?);
            return Ok(match m {
                Modal::Tau => Form::MayTau(body),
                Modal::Out(a, b) => Form::MayOut(a, b, body),
                Modal::In(a, v) => Form::MayIn(a, v, body),
            });
        }
        if self.eat_sym("[") {
            let m = self.parse_modal()?;
            self.expect_sym("]")?;
            let body = Box::new(self.f_unary()?);
            return Ok(match m {
                Modal::Tau => Form::AllTau(body),
                Modal::Out(a, b) => Form::AllOut(a, b, body),
                Modal::In(a, v) => Form::AllIn(a, v, body),
            });
        }
        self.f_atom()
    }

    fn parse_modal(&mut self) -> Result<Modal, String> {
        if self.eat_kw("tau") {
            return Ok(Modal::Tau);
        }
        let a = self.parse_nform()?;
        if self.eat_sym("!") {
            let b = self.parse_nform()?;
            return Ok(Modal::Out(a, b));
        }
        if self.eat_sym("?") {
            let v = self.ident()?;
            return Ok(Modal::In(a, v));
        }
        Err("expected `!` or `?` in a modality".into())
    }

    fn f_atom(&mut self) -> Result<Form, String> {
        if self.peek_kw("tt") {
            self.bump();
            return Ok(Form::True);
        }
        if self.peek_kw("ff") {
            self.bump();
            return Ok(Form::False);
        }
        if let Tok::Int(0) = self.peek() {
            self.bump();
            return Ok(Form::Zero);
        }
        if self.eat_sym("#") {
            let op = if self.eat_sym("=") {
                CountOp::Eq
            } else if self.eat_sym("<") {
                CountOp::Lt
            } else if self.eat_sym(">") {
                CountOp::Gt
            } else {
                return Err("expected `=`, `<` or `>` after `#`".into());
            };
            let k = match self.bump() {
                Tok::Int(k) => k,
                t => return Err(format!("expected a number, found {:?}", t)),
            };
            return Ok(Form::NumComps(op, k));
        }
        if self.peek_kw("free") {
            self.bump();
            self.expect_sym("(")?;
            let n = self.parse_fname()?;
            self.expect_sym(")")?;
            return Ok(Form::FreeName(n));
        }
        if self.peek_kw("guar") {
            self.bump();
            self.expect_sym("[")?;
            let ns = self.parse_nform()?;
            self.expect_sym("]")?;
            self.expect_sym("(")?;
            let l = self.parse_form()?;
            self.expect_sym(",")?;
            let r = self.parse_form()?;
            self.expect_sym(")")?;
            return Ok(Form::Guarantee { ns, lhs: Box::new(l), rhs: Box::new(r) });
        }
        if self.eat_sym("*") {
            let ns = self.parse_nform()?;
            return Ok(Form::Descent(ns));
        }
        if self.eat_sym("(") {
            let f = self.parse_form()?;
            self.expect_sym(")")?;
            return Ok(f);
        }
        // `id ( args )` is a propositional variable; otherwise a name literal
        // followed by `:` is name satisfaction.
        if let Tok::Id(id) = self.peek().clone() {
            if self.toks.get(self.pos + 1) == Some(&Tok::Sym("(".into())) {
                self.bump();
                self.bump();
                let mut args = Vec::new();
                if !self.eat_sym(")") {
                    loop {
                        args.push(self.parse_fname()?);
                        if !self.eat_sym(",") {
                            break;
                        }
                    }
                    self.expect_sym(")")?;
                }
                return Ok(Form::PropVar(id, args));
            }
        }
        let n = self.parse_fname()?;
        self.expect_sym(":")?;
        let ns = self.parse_nform()?;
        Ok(Form::NameSat(n, ns))
    }

    /// A name inside a formula: `@(proc)` is a literal, a bare identifier is a
    /// formula-level variable resolved from the environment at check time.
    fn parse_fname(&mut self) -> Result<NameExpr, String> {
        if self.eat_sym("@") {
            self.expect_sym("(")?;
            let p = self.parse_proc()?;
            self.expect_sym(")")?;
            let n = self.arena.quote(p);
            return Ok(NameExpr::Lit(n));
        }
        let id = self.ident()?;
        if let Some(n) = self.lookup(&id) {
            return Ok(NameExpr::Lit(n));
        }
        Ok(NameExpr::Var(id))
    }

    pub fn parse_nform(&mut self) -> Result<NForm, String> {
        let mut l = self.n_conj()?;
        while self.eat_sym("\\/") {
            let r = self.n_conj()?;
            l = NForm::Or(Box::new(l), Box::new(r));
        }
        Ok(l)
    }
    fn n_conj(&mut self) -> Result<NForm, String> {
        let mut l = self.n_atom()?;
        while self.eat_sym("/\\") {
            let r = self.n_atom()?;
            l = NForm::And(Box::new(l), Box::new(r));
        }
        Ok(l)
    }
    fn n_atom(&mut self) -> Result<NForm, String> {
        if self.eat_sym("~") {
            return Ok(NForm::Not(Box::new(self.n_atom()?)));
        }
        if self.peek_kw("topN") {
            self.bump();
            return Ok(NForm::Top);
        }
        if self.peek_kw("botN") {
            self.bump();
            return Ok(NForm::Bot);
        }
        if self.eat_sym("@") {
            self.expect_sym("(")?;
            let f = self.parse_form()?;
            self.expect_sym(")")?;
            return Ok(NForm::Quotation(Box::new(f)));
        }
        if self.eat_sym("{") {
            let n = self.parse_fname()?;
            self.expect_sym("}")?;
            return Ok(NForm::Sing(n));
        }
        if self.eat_sym("(") {
            let n = self.parse_nform()?;
            self.expect_sym(")")?;
            return Ok(n);
        }
        Err(format!("expected a namespace, found {:?}", self.peek()))
    }

    pub fn at_eof(&self) -> bool {
        *self.peek() == Tok::Eof
    }
}

enum Modal {
    Tau,
    Out(NForm, NForm),
    In(NForm, String),
}

// ------------------------------------------------------------------ printing

pub fn show(a: &Arena, t: TermId) -> String {
    let cs = a.comps(t);
    if cs.is_empty() {
        return "0".into();
    }
    cs.iter().map(|c| show_comp(a, c)).collect::<Vec<_>>().join(" | ")
}

fn show_comp(a: &Arena, c: &Comp) -> String {
    match c {
        Comp::Send { subj, payload } => {
            format!("{}!({})", show_name(a, subj), show(a, *payload))
        }
        Comp::Recv { persistent, subjs, body } => {
            let arrow = if *persistent { "<=" } else { "<-" };
            let binds: Vec<String> = subjs
                .iter()
                .enumerate()
                .map(|(i, s)| format!("v{} {} {}", i, arrow, show_name(a, s)))
                .collect();
            format!("for({}){{{}}}", binds.join(" & "), show(a, *body))
        }
        Comp::Drop(n) => format!("*{}", show_name(a, n)),
        Comp::New { count, body } => {
            let ns: Vec<String> = (0..*count).map(|i| format!("nu{}", i)).collect();
            format!("new {} in {{{}}}", ns.join(", "), show(a, *body))
        }
    }
}

fn show_name(a: &Arena, n: &Name) -> String {
    match n {
        Name::Quote(t) => format!("@({})", show(a, *t)),
        Name::Var(i) => format!("v{}", i),
        Name::Nu(i) => format!("nu{}", i),
        Name::Atom(i) => format!("a#{}", i),
    }
}
