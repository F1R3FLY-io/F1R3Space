//! `fw-parse` — surface syntax.
//!
//! **Q9 note.** The decision is tree-sitter: F1R3Ware consumes
//! `rholang-parser` from `rholang-rs` behind an adapter, so that the
//! checker and the node share one surface language and Obligation
//! `ob:agree` has nothing to drift against. That adapter is a link step
//! against a pinned rev, and it is deliberately not what this module is.
//!
//! What this module is: the *spec-facing* concrete syntax — a small,
//! dependency-free script language for terms, formulae and checks, so that
//! the conformance suite and the worked examples can be written down and
//! run without pulling the node's toolchain in. `fw-parse` is the crate
//! that will hold both, with `Front` as the seam between them.

use std::collections::HashMap;

use fw_arena::{Arena, Arrow, Bind, Cmp, Comp, Form, FormId, Name, Ns, NsId, TermId};

// ─────────────────────────────── tokens ────────────────────────────────────

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Int(u64),
    Sym(String),
    Eof,
}

fn lex(src: &str) -> Result<Vec<Tok>, String> {
    let b: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    // Longest match first.
    const SYMS: &[&str] = &[
        "<<-", "<=>", "<->", "<-", "<=", "=>", "/\\", "\\/", "|=", "<0>", "[0]", "!", "(",
        ")", "{", "}", "|", "*", "@", "&", ",", ":", "=", "~", "#", "<", ">",
    ];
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
            let n: String = b[s..i].iter().collect();
            out.push(Tok::Int(n.parse().map_err(|_| "bad integer".to_string())?));
            continue;
        }
        if c.is_alphabetic() || c == '_' {
            let s = i;
            while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') {
                i += 1;
            }
            out.push(Tok::Ident(b[s..i].iter().collect()));
            continue;
        }
        let rest: String = b[i..].iter().collect();
        let mut matched = false;
        for s in SYMS {
            if rest.starts_with(s) {
                out.push(Tok::Sym((*s).to_string()));
                i += s.chars().count();
                matched = true;
                break;
            }
        }
        if !matched {
            return Err(format!("unexpected character {:?}", c));
        }
    }
    out.push(Tok::Eof);
    Ok(out)
}

// ─────────────────────────────── the front end ─────────────────────────────

/// A parsed script: definitions plus checks.
pub struct Script {
    pub procs: Vec<(String, TermId)>,
    pub forms: Vec<(String, FormId)>,
    pub checks: Vec<(String, TermId, FormId)>,
}

pub struct Front {
    toks: Vec<Tok>,
    pos: usize,
    /// Receipt binder blocks, outermost first.
    blocks: Vec<Vec<String>>,
    /// Identifiers currently bound by an enclosing `new`.
    scoped: Vec<(String, u32)>,
    /// Free atoms, allocated on first use and stable across a script.
    atoms: HashMap<String, u32>,
    procs: HashMap<String, TermId>,
    named_forms: HashMap<String, FormId>,
}

impl Front {
    pub fn new(src: &str) -> Result<Front, String> {
        Ok(Front {
            toks: lex(src)?,
            pos: 0,
            blocks: Vec::new(),
            scoped: Vec::new(),
            atoms: HashMap::new(),
            procs: HashMap::new(),
            named_forms: HashMap::new(),
        })
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.pos]
    }
    fn bump(&mut self) -> Tok {
        let t = self.toks[self.pos].clone();
        self.pos += 1;
        t
    }
    fn eat_sym(&mut self, s: &str) -> bool {
        if *self.peek() == Tok::Sym(s.to_string()) {
            self.pos += 1;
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
        if *self.peek() == Tok::Ident(k.to_string()) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn expect_ident(&mut self) -> Result<String, String> {
        match self.bump() {
            Tok::Ident(s) => Ok(s),
            t => Err(format!("expected identifier, found {:?}", t)),
        }
    }

    // ── script ─────────────────────────────────────────────────────────────

    pub fn script(&mut self, a: &mut Arena) -> Result<Script, String> {
        let mut out = Script { procs: Vec::new(), forms: Vec::new(), checks: Vec::new() };
        loop {
            if *self.peek() == Tok::Eof {
                break;
            }
            if self.eat_kw("proc") {
                let n = self.expect_ident()?;
                self.expect_sym("=")?;
                let t = self.term(a)?;
                self.procs.insert(n.clone(), t);
                out.procs.push((n, t));
            } else if self.eat_kw("form") {
                let n = self.expect_ident()?;
                self.expect_sym("=")?;
                let f = self.formula(a)?;
                self.named_forms.insert(n.clone(), f);
                out.forms.push((n, f));
            } else if self.eat_kw("check") {
                let n = self.expect_ident()?;
                let t = *self
                    .procs
                    .get(&n)
                    .ok_or_else(|| format!("unknown process `{}`", n))?;
                self.expect_sym("|=")?;
                let f = self.formula(a)?;
                out.checks.push((n, t, f));
            } else {
                return Err(format!("expected proc/form/check, found {:?}", self.peek()));
            }
        }
        Ok(out)
    }

    // ── terms ──────────────────────────────────────────────────────────────

    pub fn term(&mut self, a: &mut Arena) -> Result<TermId, String> {
        let mut parts = vec![self.term_atom(a)?];
        while self.eat_sym("|") {
            parts.push(self.term_atom(a)?);
        }
        Ok(a.par(&parts))
    }

    fn term_atom(&mut self, a: &mut Arena) -> Result<TermId, String> {
        if self.eat_sym("(") {
            let t = self.term(a)?;
            self.expect_sym(")")?;
            return Ok(t);
        }
        if self.eat_sym("{") {
            let t = self.term(a)?;
            self.expect_sym("}")?;
            return Ok(t);
        }
        if let Tok::Int(0) = self.peek() {
            self.bump();
            return Ok(a.zero());
        }
        if self.eat_sym("*") {
            let n = self.name(a)?;
            return Ok(a.drop_name(n));
        }
        if self.eat_kw("new") {
            let mut names = vec![self.expect_ident()?];
            while self.eat_sym(",") {
                names.push(self.expect_ident()?);
            }
            if !self.eat_kw("in") {
                return Err("expected `in` after `new`".into());
            }
            let saved = self.scoped.len();
            let mut atoms = Vec::new();
            for n in &names {
                let at = a.fresh_atom();
                atoms.push(at);
                self.scoped.push((n.clone(), at));
            }
            self.expect_sym("{")?;
            let body = self.term(a)?;
            self.expect_sym("}")?;
            self.scoped.truncate(saved);
            // N3 and N6 are applied here, and only here.
            return Ok(a.new_scope(&atoms, body));
        }
        if self.eat_kw("for") {
            return self.receipt(a);
        }
        // `x!(P)`
        let n = self.name(a)?;
        if self.eat_sym("!") {
            self.expect_sym("(")?;
            let p = self.term(a)?;
            self.expect_sym(")")?;
            return Ok(a.send(n, p));
        }
        Err(format!("expected a process, found {:?}", self.peek()))
    }

    /// `for( y1 <- x1 & … & ym <- xm where c ){ P }`
    ///
    /// The binder scopes over **both** the guard and the continuation, and
    /// over neither subject — Definition 3.2, the note's only new binding
    /// structure and where the whole design turns.
    fn receipt(&mut self, a: &mut Arena) -> Result<TermId, String> {
        self.expect_sym("(")?;
        let mut vars = Vec::new();
        let mut binds: Vec<Bind> = Vec::new();
        let mut arrow: Option<Arrow> = None;
        loop {
            let y = self.expect_ident()?;
            // Decision G3: `<<-` peeks. A peek does not consume its datum,
            // so Definition 5.1's injective assignment still holds — the
            // assignment is injective, the *removal* is what peek drops.
            // Peek is orthogonal to the receipt's arrow: `<<-` binds
            // linearly and does not consume, and it composes with a
            // persistent receipt on another pattern of the same group.
            let mut peek = false;
            let ar = if self.eat_sym("<<-") {
                peek = true;
                Arrow::Linear
            } else if self.eat_sym("<-") {
                Arrow::Linear
            } else if self.eat_sym("<=") {
                Arrow::Persistent
            } else {
                return Err("expected `<-`, `<<-` or `<=` in a receipt".into());
            };
            // Subjects are outside the binder, so they are resolved before
            // the block is pushed.
            let x = self.name(a)?;
            // Definition 3.1 carries one arrow metavariable per receipt,
            // and Definition 5.3 branches on it, so a group is uniformly
            // linear or uniformly persistent.
            // A peek does not commit the group's arrow: peek is a property
            // of the datum, persistence of the receipt, and they are
            // independent.
            if !peek {
                match arrow {
                    None => arrow = Some(ar),
                    Some(prev) if prev != ar => {
                        return Err("a receipt group must use one arrow throughout".into())
                    }
                    _ => {}
                }
            }
            vars.push(y);
            binds.push(Bind { subj: x, peek });
            if !self.eat_sym("&") {
                break;
            }
        }
        let arrow = arrow.unwrap_or(Arrow::Linear);
        self.blocks.push(vars);
        let guard = if self.eat_kw("where") {
            self.formula(a)?
        } else {
            // Omitting the clause abbreviates `where ⊤` (Definition 3.1).
            a.form(Form::True)
        };
        self.expect_sym(")")?;
        self.expect_sym("{")?;
        let body = self.term(a)?;
        self.expect_sym("}")?;
        self.blocks.pop();
        Ok(a.recv(arrow, binds, guard, body))
    }

    fn name(&mut self, a: &mut Arena) -> Result<Name, String> {
        if self.eat_sym("@") {
            self.expect_sym("(")?;
            let t = self.term(a)?;
            self.expect_sym(")")?;
            return Ok(a.quote(t));
        }
        let id = self.expect_ident()?;
        Ok(self.resolve(&id, a))
    }

    /// Resolution order: receipt binder, then `new` binder, then a free
    /// atom allocated on first use.
    fn resolve(&mut self, id: &str, _a: &mut Arena) -> Name {
        let mut offset = 0u32;
        for block in self.blocks.iter().rev() {
            if let Some(p) = block.iter().position(|v| v == id) {
                return Name::Var(offset + p as u32);
            }
            offset += block.len() as u32;
        }
        if let Some((_, at)) = self.scoped.iter().rev().find(|(n, _)| n == id) {
            return Name::Atom(*at);
        }
        let next = self.atoms.len() as u32;
        let at = *self.atoms.entry(id.to_string()).or_insert(1_000_000 + next);
        Name::Atom(at)
    }

    // ── formulae ───────────────────────────────────────────────────────────

    pub fn formula(&mut self, a: &mut Arena) -> Result<FormId, String> {
        let l = self.f_or(a)?;
        if self.eat_sym("=>") {
            let r = self.formula(a)?;
            return Ok(a.form(Form::Imp(l, r)));
        }
        Ok(l)
    }

    fn f_or(&mut self, a: &mut Arena) -> Result<FormId, String> {
        let mut l = self.f_and(a)?;
        while self.eat_sym("\\/") {
            let r = self.f_and(a)?;
            l = a.form(Form::Or(l, r));
        }
        Ok(l)
    }

    fn f_and(&mut self, a: &mut Arena) -> Result<FormId, String> {
        let mut l = self.f_par(a)?;
        while self.eat_sym("/\\") {
            let r = self.f_par(a)?;
            l = a.form(Form::And(l, r));
        }
        Ok(l)
    }

    fn f_par(&mut self, a: &mut Arena) -> Result<FormId, String> {
        let mut l = self.f_unary(a)?;
        while self.eat_sym("|") {
            let r = self.f_unary(a)?;
            l = a.form(Form::Par(l, r));
        }
        Ok(l)
    }

    fn f_unary(&mut self, a: &mut Arena) -> Result<FormId, String> {
        if self.eat_sym("~") {
            let f = self.f_unary(a)?;
            return Ok(a.form(Form::Not(f)));
        }
        if self.eat_sym("<0>") {
            let f = self.f_unary(a)?;
            return Ok(a.form(Form::MayTau(f)));
        }
        if self.eat_sym("[0]") {
            // `[0]φ ≡ ¬⟨0⟩¬φ`. Decision 8.5 keeps the diamond primitive,
            // so the box is built from it and `ob:dual` tests the code.
            let f = self.f_unary(a)?;
            return Ok(fw_logic::must_tau(a, f));
        }
        if self.eat_kw("ev") {
            let f = self.f_unary(a)?;
            return Ok(a.form(Form::Ev(f)));
        }
        if self.eat_kw("always") {
            let f = self.f_unary(a)?;
            return Ok(fw_logic::always(a, f));
        }
        self.f_prim(a)
    }

    fn f_prim(&mut self, a: &mut Arena) -> Result<FormId, String> {
        if self.eat_sym("(") {
            let f = self.formula(a)?;
            self.expect_sym(")")?;
            return Ok(f);
        }
        if self.eat_sym("{") {
            // A closed term standing in formula position denotes its
            // congruence class — Convention 2.2, the process nominal.
            let t = self.term(a)?;
            self.expect_sym("}")?;
            return Ok(a.form(Form::Nominal(t)));
        }
        if self.eat_sym("#") {
            let c = if self.eat_sym("=") {
                Cmp::Eq
            } else if self.eat_sym("<") {
                if self.eat_sym("=") {
                    Cmp::Le
                } else {
                    Cmp::Lt
                }
            } else if self.eat_sym(">") {
                if self.eat_sym("=") {
                    Cmp::Ge
                } else {
                    Cmp::Gt
                }
            } else {
                return Err("expected a comparison after `#`".into());
            };
            let k = match self.bump() {
                Tok::Int(k) => k,
                t => return Err(format!("expected an integer after `#`, found {:?}", t)),
            };
            return Ok(a.form(Form::Count(c, k)));
        }
        if self.eat_sym("*") {
            let e = self.namespace(a)?;
            return Ok(a.form(Form::StarNs(e)));
        }
        if let Tok::Int(0) = self.peek() {
            self.bump();
            return Ok(a.form(Form::Zero));
        }
        if self.eat_kw("true") {
            return Ok(a.form(Form::True));
        }
        if self.eat_kw("false") {
            return Ok(a.form(Form::False));
        }
        if self.eat_kw("free") {
            self.expect_sym("(")?;
            let id = self.expect_ident()?;
            self.expect_sym(")")?;
            let n = self.resolve(&id, a);
            return Ok(a.form(Form::FreeAtom(n)));
        }
        // A named formula defined earlier in the script.
        if let Tok::Ident(id) = self.peek().clone() {
            if let Some(&f) = self.named_forms.get(&id) {
                self.bump();
                return Ok(f);
            }
        }
        // `x : η`
        let n = self.name(a)?;
        self.expect_sym(":")?;
        let e = self.namespace(a)?;
        Ok(a.form(Form::NameAt(n, e)))
    }

    // ── namespaces ─────────────────────────────────────────────────────────

    pub fn namespace(&mut self, a: &mut Arena) -> Result<NsId, String> {
        let mut l = self.ns_and(a)?;
        while self.eat_sym("\\/") {
            let r = self.ns_and(a)?;
            l = a.ns(Ns::OrN(l, r));
        }
        Ok(l)
    }

    fn ns_and(&mut self, a: &mut Arena) -> Result<NsId, String> {
        let mut l = self.ns_unary(a)?;
        while self.eat_sym("/\\") {
            let r = self.ns_unary(a)?;
            l = a.ns(Ns::AndN(l, r));
        }
        Ok(l)
    }

    fn ns_unary(&mut self, a: &mut Arena) -> Result<NsId, String> {
        if self.eat_sym("~") {
            let e = self.ns_unary(a)?;
            return Ok(a.ns(Ns::NotN(e)));
        }
        if self.eat_sym("(") {
            let e = self.namespace(a)?;
            self.expect_sym(")")?;
            return Ok(e);
        }
        if self.eat_kw("topN") {
            return Ok(a.ns(Ns::TopN));
        }
        if self.eat_kw("botN") {
            return Ok(a.ns(Ns::BotN));
        }
        if self.eat_kw("quoted") {
            return Ok(fw_logic::quoted_names(a));
        }
        if self.eat_kw("unforgeable") {
            return Ok(fw_logic::unforgeable_names(a));
        }
        if self.eat_sym("@") {
            // In namespace position `@` takes a *formula* — the quotation
            // namespace. One symbol at every sort (Convention 2.1); the two
            // readings agree because a closed `P` in formula position
            // denotes its congruence class.
            self.expect_sym("(")?;
            let f = self.formula(a)?;
            self.expect_sym(")")?;
            return Ok(a.ns(Ns::QuoteNs(f)));
        }
        let id = self.expect_ident()?;
        let n = self.resolve(&id, a);
        Ok(a.ns(Ns::NameNom(n)))
    }
}

// ─────────────────────────────── printing ──────────────────────────────────

pub fn print_term(a: &Arena, t: TermId) -> String {
    let comps = a.comps(t);
    if comps.is_empty() {
        return "0".into();
    }
    comps.iter().map(|c| print_comp(a, c)).collect::<Vec<_>>().join(" | ")
}

fn print_comp(a: &Arena, c: &Comp) -> String {
    match c {
        Comp::Send { subj, payload } => {
            format!("{}!({})", print_name(a, subj), print_term(a, *payload))
        }
        Comp::Recv { arrow, binds, guard, body } => {
            let arr = if arrow.is_linear() { "<-" } else { "<=" };
            let shown = binds
                .iter()
                .enumerate()
                .map(|(i, b)| {
                    let a2 = if b.peek { "<<-" } else { arr };
                    format!("y{} {} {}", i, a2, print_name(a, &b.subj))
                })
                .collect::<Vec<_>>()
                .join(" & ");
            format!("for({} where {}){{{}}}", shown, print_form(a, *guard), print_term(a, *body))
        }
        Comp::Drop(n) => format!("*{}", print_name(a, n)),
        Comp::New { count, body } => {
            let names =
                (0..*count).map(|i| format!("b{}", i)).collect::<Vec<_>>().join(", ");
            format!("new {} in {{{}}}", names, print_term(a, *body))
        }
    }
}

fn print_name(a: &Arena, n: &Name) -> String {
    match n {
        Name::Quote(t) => format!("@({})", print_term(a, *t)),
        Name::Atom(x) => format!("a{}", x),
        Name::Bound { depth, idx } => format!("b{}_{}", depth, idx),
        Name::Var(i) => format!("y{}", i),
    }
}

pub fn print_form(a: &Arena, f: FormId) -> String {
    match a.form_of(f).clone() {
        Form::True => "true".into(),
        Form::False => "false".into(),
        Form::Not(x) => format!("~{}", print_form(a, x)),
        Form::And(x, y) => format!("({} /\\ {})", print_form(a, x), print_form(a, y)),
        Form::Or(x, y) => format!("({} \\/ {})", print_form(a, x), print_form(a, y)),
        Form::Imp(x, y) => format!("({} => {})", print_form(a, x), print_form(a, y)),
        Form::Zero => "0".into(),
        Form::Par(x, y) => format!("({} | {})", print_form(a, x), print_form(a, y)),
        Form::Count(c, k) => format!("#{:?}{}", c, k),
        Form::NameAt(n, e) => format!("{} : {}", print_name(a, &n), print_ns(a, e)),
        Form::StarNs(e) => format!("*{}", print_ns(a, e)),
        Form::Nominal(t) => format!("{{{}}}", print_term(a, t)),
        Form::MayTau(x) => format!("<0>{}", print_form(a, x)),
        Form::Ev(x) => format!("ev {}", print_form(a, x)),
        Form::FreeAtom(n) => format!("free({})", print_name(a, &n)),
    }
}

pub fn print_ns(a: &Arena, e: NsId) -> String {
    match a.ns_of(e).clone() {
        Ns::TopN => "topN".into(),
        Ns::BotN => "botN".into(),
        Ns::NotN(x) => format!("~{}", print_ns(a, x)),
        Ns::AndN(x, y) => format!("({} /\\ {})", print_ns(a, x), print_ns(a, y)),
        Ns::OrN(x, y) => format!("({} \\/ {})", print_ns(a, x), print_ns(a, y)),
        Ns::QuoteNs(f) => format!("@({})", print_form(a, f)),
        Ns::NameNom(n) => print_name(a, &n),
    }
}

/// Parse a single term from a string, for tests and the REPL.
pub fn parse_term(a: &mut Arena, src: &str) -> Result<TermId, String> {
    let mut f = Front::new(src)?;
    f.term(a)
}

/// Parse a single formula from a string.
pub fn parse_form(a: &mut Arena, src: &str) -> Result<FormId, String> {
    let mut f = Front::new(src)?;
    f.formula(a)
}
