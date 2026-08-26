//! `f1r3ware` — the checker's command line.
//!
//! ```text
//! f1r3ware examples/firewall.fw     # run a script
//! f1r3ware --theory                 # emit the egglog theory
//! f1r3ware                          # read a script from stdin
//! ```

use std::io::Read;

use fw_arena::{Arena, Budget};
use fw_check::{Checker, CutReason};
use fw_parse::{print_term, Front};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--theory") {
        print!("{}", f1r3eq::egglog_theory());
        return;
    }
    let src = if let Some(path) = args.first() {
        match std::fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("f1r3ware: {}: {}", path, e);
                std::process::exit(2);
            }
        }
    } else {
        let mut s = String::new();
        std::io::stdin().read_to_string(&mut s).expect("stdin");
        s
    };

    let mut a = Arena::new();
    let budget = Budget::default();
    a.perms = budget.perms;

    let mut front = match Front::new(&src) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("f1r3ware: lex error: {}", e);
            std::process::exit(1);
        }
    };
    let script = match front.script(&mut a) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("f1r3ware: parse error: {}", e);
            std::process::exit(1);
        }
    };

    for (name, t) in &script.procs {
        let exact = if a.is_exact(*t) { "" } else { "   [pseudo-canonical]" };
        println!("proc {} = {}{}", name, print_term(&a, *t), exact);
        let c = fw_lts::contention(&mut a, *t);
        if !c.cands.is_empty() {
            let total: usize = c.matchings.iter().map(|m| m.len()).sum();
            println!(
                "     {} candidate(s), {} conflict component(s), {} maximal matching(s)",
                c.cands.len(),
                c.components.len(),
                total
            );
        }
        if !fw_logic::is_stratified(&a, *t) {
            println!("     unstratified: at least one guard has no stratum (Def. 10.5)");
        }
    }

    let mut chk = Checker::new(budget);
    for (name, t, f) in &script.checks {
        let ans = chk.check(&mut a, *t, *f);
        let verdict = match (ans.verdict.must, ans.verdict.may) {
            (true, true) => "true",
            (false, false) => "false",
            _ => "unknown",
        };
        print!("check {} |= {}   ==>  {}", name, fw_parse::print_form(&a, *f), verdict);
        match (ans.cut.env, ans.cut.sys) {
            (None, None) => println!(),
            (e, s) => {
                let mut why = Vec::new();
                if let Some(r) = e {
                    why.push(format!("environment: {}", reason(r)));
                }
                if let Some(r) = s {
                    why.push(format!("system: {}", reason(r)));
                }
                println!("   [{}]", why.join(", "));
            }
        }
    }
    if a.inexact_count > 0 {
        println!(
            "\n{} term(s) went pseudo-canonical: N6's permutation search was cut short by \
             `perms`. Congruence below them is a sound approximation, not an equality.",
            a.inexact_count
        );
    }
}

fn reason(r: CutReason) -> &'static str {
    match r {
        CutReason::Steps => "`steps` exhausted",
        CutReason::Depth => "`depth` exhausted",
        CutReason::Size => "`size` exhausted",
        CutReason::Ungrounded => "guard ungrounded (Prop. 10.3), stable at unknown",
    }
}
