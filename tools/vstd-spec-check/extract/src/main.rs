//! `vstd_spec_extract CAPTURED MODE TYPE [HELPERS..]`
//!
//! `CAPTURED` is the `-Zunpretty=expanded` output of one vstd `std_specs` module compiled with
//! `capture_macros` as `verus!`: each `verus! { .. }` block is a `const _: &str = "<tokens>";`,
//! after `macro_rules!` expansion. Prints a module for verus-spec-check, in which each
//! `assume_specification` with a contract gets its own submodule `__s<i>`, holding one `verus!`
//! block with the specification, marked `#[vcheck(mode = MODE, T = TYPE, ..)]`, and copies of
//! the spec functions with a body that it calls, directly or indirectly. These are looked up in
//! the module itself and in the other captured vstd modules (`HELPERS`). Everything else
//! (impls, traits, proofs, broadcast groups, uninterpreted functions) stays in vstd. One
//! submodule per specification lets a compile error be attributed to it.
//!
//! On stderr, one line per specification, `EMIT\t<i>\t<name>` or `SKIP\t<reason>\t<name>`,
//! and `ERROR\t<message>\t` for a block that does not parse.

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use std::collections::{BTreeSet, HashMap};
use verus_syn::parse::{Parse, ParseStream};
use verus_syn::{FnMode, GenericParam, Item, Lit, Publish};

struct Items(Vec<Item>);

impl Parse for Items {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<Items> {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse()?);
        }
        Ok(Items(items))
    }
}

/// A `use` at nesting depth `depth` inside the module of `vstd::std_specs::m`: paths that leave
/// that module (`super::` more than `depth` times) are made absolute (`vstd::std_specs::..`,
/// `vstd::..`), since the generated module is not inside vstd
fn absolute_use(tokens: &str, depth: usize) -> String {
    let t = tokens.replace("crate ::", "vstd ::");
    let (vis, rest) = match t.strip_prefix("pub ") {
        Some(r) => ("pub ", r),
        None => ("", t.as_str()),
    };
    let rest = rest.strip_prefix("use ").unwrap_or(rest);
    let mut k = 0;
    let mut r = rest;
    while let Some(next) = r.strip_prefix("super :: ") {
        k += 1;
        r = next;
    }
    if k <= depth {
        return t;
    }
    if k > depth + 2 {
        return String::new();
    }
    let prefix = match k - depth {
        1 => "vstd :: std_specs :: ",
        _ => "vstd :: ",
    };
    format!("{vis}use {prefix}{r}")
}

/// Only `use`s that resolve when vstd is compiled without Verus: the spec items of vstd
/// (outside its prelude) are erased then, and the copies of the helpers are local
fn exec_use(u: String) -> Option<String> {
    let body = u.trim_start_matches("pub ").trim_start_matches("use ");
    let root_ok = [
        "core ::",
        "std ::",
        "alloc ::",
        "vstd :: prelude",
        "super ::",
        "self ::",
    ]
    .iter()
    .any(|r| body.starts_with(r));
    if u.is_empty() || !root_ok {
        None
    } else {
        Some(u)
    }
}

/// The idents called as free functions, `f(..)` or `f::<..>(..)`, and not after `.` or `::`
fn idents(ts: TokenStream, out: &mut BTreeSet<String>) {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let is =
        |t: Option<&TokenTree>, c: char| matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c);
    for i in 0..toks.len() {
        match &toks[i] {
            TokenTree::Group(g) => idents(g.stream(), out),
            TokenTree::Ident(id) => {
                if i > 0 && (is(toks.get(i - 1), '.') || is(toks.get(i - 1), ':')) {
                    continue;
                }
                let called = match toks.get(i + 1) {
                    Some(TokenTree::Group(g)) => {
                        g.delimiter() == proc_macro2::Delimiter::Parenthesis
                    }
                    t => is(t, ':') && is(toks.get(i + 2), ':'),
                };
                if called {
                    out.insert(id.to_string());
                }
            }
            _ => {}
        }
    }
}

/// The name of a specification, as in its brackets: `<u8>::checked_add`, `Vec::<T, A>::push`
fn spec_name(spec: &verus_syn::AssumeSpecification) -> String {
    let segs: Vec<String> = spec
        .path
        .segments
        .iter()
        .map(|s| s.to_token_stream().to_string())
        .collect();
    let name = match &spec.qself {
        None => segs.join("::"),
        Some(q) => {
            let ty = q.ty.to_token_stream().to_string();
            if q.position == 0 {
                format!("<{ty}>::{}", segs.join("::"))
            } else {
                let (tr, rest) = segs.split_at(q.position.min(segs.len()));
                format!("<{ty} as {}>::{}", tr.join("::"), rest.join("::"))
            }
        }
    };
    let mut n = name.split_whitespace().collect::<Vec<_>>().join(" ");
    for (a, b) in [
        (" :: ", "::"),
        (":: ", "::"),
        (" ::", "::"),
        (" <", "<"),
        ("< ", "<"),
        (" >", ">"),
        (" ,", ","),
        ("& ", "&"),
    ] {
        n = n.replace(a, b);
    }
    n
}

fn vcheck_attr(spec: &verus_syn::AssumeSpecification, mode: &str, typ: &str) -> String {
    let mut args = vec![format!("mode = \"{mode}\"")];
    for p in spec.generics.params.iter() {
        match p {
            GenericParam::Type(t) => {
                let bounds = t.bounds.to_token_stream().to_string();
                let inst = if bounds.contains("Allocator") {
                    "std::alloc::Global".to_string()
                } else {
                    typ.to_string()
                };
                args.push(format!("{} = {}", t.ident, inst));
            }
            GenericParam::Const(c) => args.push(format!("{} = 3", c.ident)),
            GenericParam::Lifetime(_) => {}
        }
    }
    format!("#[vcheck({})]", args.join(", "))
}

#[derive(Default)]
struct Scope {
    /// the name of the module (empty for the file module)
    name: String,
    /// spec functions with a body: name -> (text, the idents of the text, its `m :: f` refs)
    helpers: HashMap<String, (String, BTreeSet<String>, BTreeSet<(String, String)>)>,
    /// `use` items, as written inside this scope
    uses: Vec<String>,
}

struct Spec {
    name: String,
    text: String,
    idents: BTreeSet<String>,
    qualified: BTreeSet<(String, String)>,
    /// the scopes from the file module (0) to the one declaring the specification
    chain: Vec<usize>,
}

struct State {
    scopes: Vec<Scope>,
    specs: Vec<Spec>,
    /// the file scopes of the other vstd modules, which only provide helpers
    helper_roots: Vec<usize>,
}

/// `m :: f` references (two idents joined by `::`) in a token stream
fn qualified_refs(ts: TokenStream, out: &mut BTreeSet<(String, String)>) {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    for i in 0..toks.len() {
        if let TokenTree::Group(g) = &toks[i] {
            qualified_refs(g.stream(), out);
        }
        if i + 3 < toks.len() {
            if let (
                TokenTree::Ident(m),
                TokenTree::Punct(p1),
                TokenTree::Punct(p2),
                TokenTree::Ident(f),
            ) = (&toks[i], &toks[i + 1], &toks[i + 2], &toks[i + 3])
            {
                if p1.as_char() == ':' && p2.as_char() == ':' {
                    out.insert((m.to_string(), f.to_string()));
                }
            }
        }
    }
}

fn walk(
    state: &mut State,
    items: Vec<Item>,
    chain: &Vec<usize>,
    mode: &str,
    typ: &str,
    helpers_only: bool,
) {
    let here = *chain.last().unwrap();
    for item in items {
        match item {
            Item::AssumeSpecification(_) if helpers_only => {}
            Item::AssumeSpecification(mut spec) => {
                spec.attrs.retain(|a| !a.path().is_ident("doc"));
                let name = spec_name(&spec);
                if spec.requires.is_none() && spec.ensures.is_none() && spec.returns.is_none() {
                    eprintln!("SKIP\tno contract\t{name}");
                    continue;
                }
                let attr = vcheck_attr(&spec, mode, typ);
                let ts = spec.to_token_stream();
                let mut ids = BTreeSet::new();
                idents(ts.clone(), &mut ids);
                let mut q = BTreeSet::new();
                qualified_refs(ts.clone(), &mut q);
                eprintln!("EMIT\t{}\t{name}", state.specs.len());
                state.specs.push(Spec {
                    name,
                    text: format!("{attr}\n{ts}"),
                    idents: ids,
                    qualified: q,
                    chain: chain.clone(),
                });
            }
            Item::Fn(mut f) => {
                f.attrs.retain(|a| !a.path().is_ident("doc"));
                let spec = matches!(f.sig.mode, FnMode::Spec(_) | FnMode::SpecChecked(_));
                let uninterp = matches!(f.sig.publish, Publish::Uninterp(_));
                if spec && !uninterp && f.sig.broadcast.is_none() {
                    let ts = f.to_token_stream();
                    let mut ids = BTreeSet::new();
                    idents(ts.clone(), &mut ids);
                    let mut q = BTreeSet::new();
                    qualified_refs(ts.clone(), &mut q);
                    state.scopes[here]
                        .helpers
                        .insert(f.sig.ident.to_string(), (ts.to_string(), ids, q));
                }
            }
            Item::Mod(m) => {
                if let Some((_, content)) = m.content {
                    state.scopes.push(Scope {
                        name: m.ident.to_string(),
                        ..Scope::default()
                    });
                    let mut inner = chain.clone();
                    inner.push(state.scopes.len() - 1);
                    walk(state, content, &inner, mode, typ, helpers_only);
                }
            }
            Item::Use(u) => {
                let depth = chain.len() - 1;
                if let Some(u) = exec_use(absolute_use(&u.to_token_stream().to_string(), depth)) {
                    state.scopes[here].uses.push(u);
                }
            }
            _ => {}
        }
    }
}

/// The helpers that a specification reaches, looked up from the innermost scope of `chain`
/// outwards, or, for `m :: f`, in the file's module `m`; with the `m :: f` references seen
fn helper_closure(state: &State, spec: &Spec) -> (Vec<String>, BTreeSet<(String, String)>) {
    let mut todo: Vec<String> = spec.idents.iter().cloned().collect();
    todo.extend(spec.qualified.iter().map(|(_, f)| f.clone()));
    let mut q = spec.qualified.clone();
    let mut done: BTreeSet<String> = BTreeSet::new();
    let mut out: Vec<String> = Vec::new();
    while let Some(id) = todo.pop() {
        if !done.insert(id.clone()) {
            continue;
        }
        let mut hit = None;
        for &s in spec.chain.iter().rev() {
            if let Some(h) = state.scopes[s].helpers.get(&id) {
                hit = Some(h);
                break;
            }
        }
        if hit.is_none() {
            for scope in state.scopes.iter() {
                if !scope.name.is_empty() && q.contains(&(scope.name.clone(), id.clone())) {
                    if let Some(h) = scope.helpers.get(&id) {
                        hit = Some(h);
                        break;
                    }
                }
            }
        }
        if hit.is_none() {
            // a helper imported from another vstd module (`use super::super::m::f`)
            for &s in state.helper_roots.iter() {
                if let Some(h) = state.scopes[s].helpers.get(&id) {
                    hit = Some(h);
                    break;
                }
            }
        }
        if let Some((text, hids, hq)) = hit {
            out.push(text.clone());
            todo.extend(hids.iter().cloned());
            todo.extend(hq.iter().map(|(_, f)| f.clone()));
            q.extend(hq.iter().cloned());
        }
    }
    (out, q)
}

/// `m :: f` with `m` a module of the file and `f` one of its helpers becomes `f`, whose copy
/// is local
fn unqualify(text: &str, state: &State, q: &BTreeSet<(String, String)>) -> String {
    let mut t = text.to_string();
    for (m, f) in q.iter() {
        if state
            .scopes
            .iter()
            .any(|s| s.name == *m && s.helpers.contains_key(f))
        {
            t = t.replace(&format!("{m} :: {f}"), f);
        }
    }
    t
}

/// The items of the module captured in `expanded` (crate root -> std_specs -> m), into the
/// scope `root`
fn load(state: &mut State, expanded: &str, root: usize, mode: &str, typ: &str, helpers_only: bool) {
    let file: verus_syn::File = match verus_syn::parse_str(expanded) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("ERROR\tcannot parse the expanded file: {e}\t");
            return;
        }
    };
    fn find(items: Vec<Item>) -> Option<Vec<Item>> {
        for item in items {
            if let Item::Mod(m) = item {
                let content = m.content.map(|c| c.1).unwrap_or_default();
                if m.ident == "__captured" {
                    return Some(content);
                }
                if let Some(found) = find(content) {
                    return Some(found);
                }
            }
        }
        None
    }
    let module_items = find(file.items).unwrap_or_default();
    let chain = vec![root];
    for item in module_items {
        match item {
            Item::Use(u) if !helpers_only => {
                if let Some(u) = exec_use(absolute_use(&u.to_token_stream().to_string(), 0)) {
                    state.scopes[root].uses.push(u);
                }
            }
            Item::Const(c) if c.ident == "_" => {
                let Some(expr) = &c.expr else { continue };
                let verus_syn::Expr::Lit(lit) = &**expr else {
                    continue;
                };
                let Lit::Str(s) = &lit.lit else { continue };
                match verus_syn::parse_str::<Items>(&s.value()) {
                    Ok(Items(items)) => walk(state, items, &chain, mode, typ, helpers_only),
                    Err(e) => {
                        if !helpers_only {
                            eprintln!("ERROR\tcannot parse a verus! block: {e}\t")
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let expanded = std::fs::read_to_string(&args[1]).expect("read expanded file");
    let mode = args.get(2).map(|s| s.as_str()).unwrap_or("proptest");
    let typ = args.get(3).map(|s| s.as_str()).unwrap_or("u8");
    let mut state = State {
        scopes: vec![Scope::default()],
        specs: Vec::new(),
        helper_roots: Vec::new(),
    };
    load(&mut state, &expanded, 0, mode, typ, false);
    for helper_file in args.iter().skip(4) {
        let text = std::fs::read_to_string(helper_file).expect("read helper file");
        state.scopes.push(Scope::default());
        let root = state.scopes.len() - 1;
        state.helper_roots.push(root);
        load(&mut state, &text, root, mode, typ, true);
    }
    println!("#![allow(unused_imports, unused_parens, non_snake_case, non_camel_case_types)]");
    println!("use verus_spec_check::*;");
    println!("use vstd::prelude::*;");
    for u in state.scopes[0].uses.iter() {
        println!("{u}");
    }
    for (i, spec) in state.specs.iter().enumerate() {
        println!("\n/// {}", spec.name.replace('\n', " "));
        println!("mod __s{i} {{");
        println!("use super::*;");
        for &s in spec.chain.iter().skip(1) {
            for u in state.scopes[s].uses.iter() {
                if !u.starts_with("use super :: *") {
                    println!("{u}");
                }
            }
        }
        println!("verus! {{");
        let (helpers, q) = helper_closure(&state, spec);
        let mut seen = BTreeSet::new();
        for h in helpers {
            if seen.insert(h.clone()) {
                println!("{}\n", unqualify(&h, &state, &q));
            }
        }
        println!("{}", unqualify(&spec.text, &state, &q));
        println!("}} // verus!");
        println!("}}");
    }
}
