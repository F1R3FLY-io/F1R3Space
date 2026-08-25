//! A small script runner and REPL.
//!
//! Commands, one per line, trailing `;` optional:
//!
//! ```text
//! proc  NAME = <process>
//! form  NAME = <formula>
//! check NAME |= <formula or form-name>
//! show  NAME
//! set   depth|size|steps|perms|qdepth N
//! ```

use f1r3space::check::{Budget, Checker};
use f1r3space::logic::Form;
use f1r3space::parse::{show, Parser};
use f1r3space::term::{Arena, TermId};
use std::collections::HashMap;
use std::io::{BufRead, Write};

struct Session {
    arena: Arena,
    procs: HashMap<String, TermId>,
    forms: HashMap<String, Form>,
    budget: Budget,
}

impl Session {
    fn new() -> Session {
        Session {
            arena: Arena::new(),
            procs: HashMap::new(),
            forms: HashMap::new(),
            budget: Budget::default(),
        }
    }

    fn run(&mut self, line: &str) -> Result<Option<String>, String> {
        let line = line.trim().trim_end_matches(';').trim();
        if line.is_empty() || line.starts_with("//") {
            return Ok(None);
        }
        let (head, rest) = match line.find(char::is_whitespace) {
            Some(i) => (&line[..i], line[i..].trim()),
            None => (line, ""),
        };
        match head {
            "proc" => {
                let (name, body) = split_eq(rest)?;
                let mut p = Parser::new(&mut self.arena, body)?;
                let t = p.parse_proc()?;
                if !p.at_eof() {
                    return Err("trailing input after process".into());
                }
                self.procs.insert(name, t);
                Ok(None)
            }
            "form" => {
                let (name, body) = split_eq(rest)?;
                let mut p = Parser::new(&mut self.arena, body)?;
                let f = p.parse_form()?;
                if !p.at_eof() {
                    return Err("trailing input after formula".into());
                }
                self.forms.insert(name, f);
                Ok(None)
            }
            "show" => {
                let t = *self
                    .procs
                    .get(rest)
                    .ok_or_else(|| format!("unknown process `{}`", rest))?;
                Ok(Some(show(&self.arena, t)))
            }
            "set" => {
                let mut it = rest.split_whitespace();
                let k = it.next().ok_or("set what?")?;
                let v: u64 = it
                    .next()
                    .ok_or("set to what?")?
                    .parse()
                    .map_err(|_| "expected a number")?;
                match k {
                    "depth" => self.budget.depth = v as u32,
                    "size" => self.budget.size = v as u32,
                    "steps" => self.budget.steps = v,
                    "perms" => self.budget.perms = v,
                    "qdepth" => self.budget.qdepth = v as u32,
                    other => return Err(format!("unknown setting `{}`", other)),
                }
                Ok(None)
            }
            "check" => {
                let (pname, fsrc) = rest.split_once("|=").ok_or("expected `check P |= F`")?;
                let pname = pname.trim();
                let fsrc = fsrc.trim();
                let t = *self
                    .procs
                    .get(pname)
                    .ok_or_else(|| format!("unknown process `{}`", pname))?;
                let f = match self.forms.get(fsrc) {
                    Some(f) => f.clone(),
                    None => {
                        let mut p = Parser::new(&mut self.arena, fsrc)?;
                        p.parse_form()?
                    }
                };
                let budget = self.budget;
                let mut c = Checker::new(&mut self.arena, budget);
                let v = c.check(t, &f);
                Ok(Some(format!("{}", v)))
            }
            other => Err(format!("unknown command `{}`", other)),
        }
    }
}

fn split_eq(s: &str) -> Result<(String, &str), String> {
    let (n, b) = s.split_once('=').ok_or("expected `NAME = ...`")?;
    Ok((n.trim().to_string(), b.trim()))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut s = Session::new();

    let lines: Box<dyn Iterator<Item = String>> = if args.is_empty() {
        let stdin = std::io::stdin();
        Box::new(
            stdin
                .lock()
                .lines()
                .collect::<Vec<_>>()
                .into_iter()
                .filter_map(Result::ok),
        )
    } else {
        let mut all = Vec::new();
        for a in &args {
            match std::fs::read_to_string(a) {
                Ok(txt) => all.extend(txt.lines().map(|l| l.to_string())),
                Err(e) => {
                    eprintln!("{}: {}", a, e);
                    std::process::exit(1);
                }
            }
        }
        Box::new(all.into_iter())
    };

    for line in lines {
        match s.run(&line) {
            Ok(Some(out)) => println!("{}", out),
            Ok(None) => {}
            Err(e) => println!("error: {}", e),
        }
        let _ = std::io::stdout().flush();
    }
}
