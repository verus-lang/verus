//! Locating functions in Verus source and inserting specification clauses.

use proc_macro2::{LineColumn, TokenStream};
use quote::ToTokens;
use verus_syn::{
    Fields, FnArgKind, FnMode, GenericParam, ImplItem, Item, Pat, ReturnType, Signature, TraitItem,
    Type,
};

/// The comment that marks an `impl` block written by this tool.
const HELPER_MARKER: &str =
    "// Spec functions added by spec_infer: a public specification cannot name private fields.";

/// A spec function to add to a struct or enum: an accessor of `field`, or the constructor if
/// `field` is `None`. For an enum, `variant` is the variant read or constructed. For a field
/// that is a mutable reference, `reference` says which value the accessor gives: the one the
/// field points to (`Some(false)`), or the one it points to when its borrow ends (`Some(true)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Helper {
    pub variant: Option<String>,
    pub field: Option<String>,
    pub reference: Option<bool>,
    /// The scope in which the function's body is visible, as written in `open(..)`; empty
    /// for everywhere. `None` for a `closed` function.
    pub open: Option<String>,
    pub name: String,
}

/// `closed`, `open` or `open(scope)`.
fn publish(helper: &Helper) -> String {
    match helper.open.as_deref() {
        None => "closed".to_string(),
        Some("") => "open".to_string(),
        Some(scope) => format!("open({})", scope),
    }
}

/// The type that the mutable reference type `typ` (`&'a mut T`) points to.
fn reference_target(typ: &str) -> Option<&str> {
    let rest = typ.trim().strip_prefix('&')?.trim_start();
    let rest = match rest.strip_prefix('\'') {
        Some(lifetime) => lifetime.split_once(char::is_whitespace)?.1.trim_start(),
        None => rest,
    };
    Some(rest.strip_prefix("mut")?.trim_start())
}

/// The fields of a struct or of one variant of an enum.
#[derive(Clone, Debug)]
struct VariantLoc {
    /// The variant's name; `None` for a struct.
    name: Option<String>,
    /// Each field's name (its index for a tuple) and type as written.
    fields: Vec<(String, String)>,
    tuple: bool,
}

/// Where one struct or enum is in a source file, with what its helpers are written from.
#[derive(Clone, Debug)]
pub struct StructLoc {
    pub ident: String,
    /// 1-based first and last line of the whole item, attributes included.
    pub first_line: usize,
    pub last_line: usize,
    /// Byte offset just after the item.
    end: usize,
    /// Byte offset of the start of the line the item starts on.
    line_start: usize,
    /// `<T: Clone, const N: usize>` as written, `<T, N>`, and the `where` clause; each empty
    /// if the struct has none.
    impl_generics: String,
    type_generics: String,
    where_clause: String,
    /// One entry for a struct; one per variant for an enum.
    variants: Vec<VariantLoc>,
    /// The block of helpers written earlier: the byte offset of the start of the line of its
    /// closing brace, and the names of its functions.
    helper_block: Option<(usize, Vec<String>)>,
}

/// What kind of item a specification is written on, which decides its syntax.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FnKind {
    Fn,
    /// A method with a body in a `trait` block. Its postconditions are those of that body
    /// only, so they are written as `default_ensures`.
    TraitDefault,
    /// A constant written as `const X: T = value;`. With a specification it is written
    /// `const X: T ensures .. { value }`: the specification replaces the text from the end
    /// of the type to the start of the value, and a `}` replaces the `;` at `semi`. A value
    /// that is `braced` is a block already and keeps its own braces.
    ConstWithValue {
        type_end: usize,
        semi: usize,
        braced: bool,
    },
    /// A constant written with a block: `const X: T { value }`.
    ConstWithBlock,
}

/// Where one function or constant is in a source file.
#[derive(Clone, Debug)]
pub struct FnLoc {
    pub ident: String,
    pub kind: FnKind,
    /// Which function this is among those named `ident` in the file, in source order.
    /// Together with `ident` this identifies the function across edits to signatures.
    pub ordinal: usize,
    /// 1-based line of the start of the signature (its visibility or `fn` keyword).
    pub sig_line: usize,
    /// 1-based first and last line of the whole item, attributes included.
    pub first_line: usize,
    pub last_line: usize,
    /// Byte range of the return type, if it is written and not already named.
    unnamed_ret_type: Option<(usize, usize)>,
    /// Byte offset of the `{` that opens the body, or of the start of a constant's value.
    body_open: usize,
    /// Byte offset of the start of the signature's line.
    sig_line_start: usize,
    /// Byte offset of the end of the last condition of the `requires` clause, if there is one.
    requires_end: Option<usize>,
    /// For a method of a trait implementation: how to write the spec function that gives the
    /// method's precondition.
    requires_fn: Option<RequiresFnLoc>,
}

/// How to write the spec function `m_requires` of a trait implementation, which gives the
/// precondition of the implementation's method `m`.
#[derive(Clone, Debug)]
struct RequiresFnLoc {
    /// `m_requires(&self, x: u8) -> bool`, with the method's generics.
    signature: String,
    /// Byte offset of the start of the method's first line, attributes included.
    item_line_start: usize,
    /// Byte range of the lines of the function as the implementation has it now, if it does.
    existing: Option<(usize, usize)>,
}

/// The spec function that gives the precondition of the method with the signature `sig`, as
/// `m_requires(&self, x: u8) -> bool`, and the arguments that the method passes it for its
/// own parameters. The function takes by `&` what the method takes by `&mut`, and `self` by
/// reference. `None` for a method whose parameters cannot be passed on like this.
fn requires_fn_signature(source: &Source, sig: &Signature) -> Option<(String, String)> {
    let text_of = |node: &dyn ToTokens| {
        let tokens: Vec<_> = node.to_token_stream().into_iter().collect();
        let (start, end) = (tokens.first()?.span().start(), tokens.last()?.span().end());
        Some(source.text[source.offset(start)..source.offset(end)].to_string())
    };
    if sig.constness.is_some() || sig.asyncness.is_some() || sig.unsafety.is_some() {
        return None;
    }
    let mut params: Vec<String> = Vec::new();
    let mut args: Vec<String> = Vec::new();
    for input in sig.inputs.iter() {
        if input.tracked.is_some() {
            return None;
        }
        match &input.kind {
            FnArgKind::Receiver(receiver) => {
                if receiver.colon_token.is_some() {
                    return None;
                }
                params.push("&self".to_string());
                args.push(
                    match (&receiver.reference, &receiver.mutability) {
                        (Some(_), Some(_)) => "&*self",
                        (Some(_), None) => "self",
                        (None, _) => "&self",
                    }
                    .to_string(),
                );
            }
            FnArgKind::Typed(typed) => {
                let Pat::Ident(pat) = &*typed.pat else {
                    return None;
                };
                let name = pat.ident.to_string();
                match &*typed.ty {
                    Type::Reference(reference) if reference.mutability.is_some() => {
                        let lifetime = match &reference.lifetime {
                            Some(lifetime) => format!("{} ", lifetime),
                            None => String::new(),
                        };
                        let target = text_of(&reference.elem)?;
                        params.push(format!("{}: &{}{}", name, lifetime, target));
                        args.push(format!("&*{}", name));
                    }
                    typ => {
                        params.push(format!("{}: {}", name, text_of(typ)?));
                        args.push(name);
                    }
                }
            }
        }
    }
    let generics = match (&sig.generics.lt_token, &sig.generics.gt_token) {
        (Some(lt), Some(gt)) => {
            source.text[source.offset(lt.span.start())..source.offset(gt.span.end())].to_string()
        }
        _ => String::new(),
    };
    let where_clause = match &sig.generics.where_clause {
        Some(w) => format!(" {}", text_of(w)?),
        None => String::new(),
    };
    Some((
        format!(
            "{}_requires{}({}) -> bool{}",
            sig.ident,
            generics,
            params.join(", "),
            where_clause
        ),
        args.join(", "),
    ))
}

struct Source<'a> {
    text: &'a str,
    line_starts: Vec<usize>,
}

impl<'a> Source<'a> {
    fn new(text: &'a str) -> Self {
        let mut line_starts = vec![0];
        for (i, c) in text.char_indices() {
            if c == '\n' {
                line_starts.push(i + 1);
            }
        }
        Source { text, line_starts }
    }

    /// Byte offset of a line (1-based) and column (0-based, in characters).
    fn offset(&self, at: LineColumn) -> usize {
        let start = self.line_starts[at.line - 1];
        let rest = &self.text[start..];
        start + rest.char_indices().nth(at.column).map(|(i, _)| i).unwrap_or(rest.len())
    }
}

/// The start of the first token and the end of the last token of `node`.
fn extent(node: &impl ToTokens) -> Option<(LineColumn, LineColumn)> {
    let tokens: Vec<_> = node.to_token_stream().into_iter().collect();
    Some((tokens.first()?.span().start(), tokens.last()?.span().end()))
}

struct Collector<'a> {
    source: Source<'a>,
    found: Vec<FnLoc>,
    structs: Vec<StructLoc>,
    /// Helper blocks by the name of their type.
    helper_blocks: Vec<(String, usize, Vec<String>)>,
    /// Whether the items being collected are inside a `verus!` block.
    in_verus: bool,
    /// What to change to give the methods of the traits a precondition that each
    /// implementation states: (byte offset, length to remove, text to insert).
    trait_changes: Vec<(usize, usize, String)>,
}

impl<'a> Collector<'a> {
    fn function(
        &mut self,
        item: &impl ToTokens,
        sig_start: &impl ToTokens,
        sig: &Signature,
        body: &verus_syn::Block,
        kind: FnKind,
        requires_fn: Option<RequiresFnLoc>,
    ) {
        let unnamed_ret_type = match &sig.output {
            ReturnType::Type(_, _, None, typ) => {
                extent(typ).map(|(start, end)| (self.source.offset(start), self.source.offset(end)))
            }
            _ => None,
        };
        let body_open = self.source.offset(body.brace_token.span.open().start());
        // Further preconditions go after the last one that the signature has.
        let requires_end = sig.spec.requires.as_ref().and_then(|r| {
            let (_, end) = extent(r.exprs.exprs.last()?)?;
            Some(self.source.offset(end))
        });
        let ident = sig.ident.to_string();
        let written = (unnamed_ret_type, requires_end, requires_fn);
        self.found(item, sig_start, ident, kind, written, body_open);
    }

    /// Record the function or constant `item`, whose signature starts with `sig_start`.
    fn found(
        &mut self,
        item: &impl ToTokens,
        sig_start: &impl ToTokens,
        ident: String,
        kind: FnKind,
        written: (Option<(usize, usize)>, Option<usize>, Option<RequiresFnLoc>),
        body_open: usize,
    ) {
        let (unnamed_ret_type, requires_end, requires_fn) = written;
        let (Some((first, last)), Some((sig_first, _))) = (extent(item), extent(sig_start)) else {
            return;
        };
        let ordinal = self.found.iter().filter(|f| f.ident == ident).count();
        self.found.push(FnLoc {
            ident,
            kind,
            ordinal,
            sig_line: sig_first.line,
            first_line: first.line,
            last_line: last.line,
            unnamed_ret_type,
            body_open,
            sig_line_start: self.source.line_starts[sig_first.line - 1],
            requires_end,
            requires_fn,
        });
    }

    /// The byte range of the lines that `node` is on.
    fn lines_of(&self, node: &impl ToTokens) -> Option<(usize, usize)> {
        let (first, last) = extent(node)?;
        let end = self.source.line_starts.get(last.line).copied().unwrap_or(self.source.text.len());
        Some((self.source.line_starts[first.line - 1], end))
    }

    /// Record, for each exec method of the trait `t` that has no precondition, what to insert
    /// to give it one that each implementation states: a spec function `m_requires` before
    /// the method, and a `requires` clause that calls it.
    fn trait_requires(&mut self, t: &verus_syn::ItemTrait) {
        let external = t.attrs.iter().any(|a| a.to_token_stream().to_string().contains("external"));
        if external || !self.in_verus {
            return;
        }
        let names: Vec<String> = t
            .items
            .iter()
            .filter_map(|item| match item {
                TraitItem::Fn(f) => Some(f.sig.ident.to_string()),
                _ => None,
            })
            .collect();
        for item in t.items.iter() {
            let TraitItem::Fn(f) = item else {
                continue;
            };
            let name = f.sig.ident.to_string();
            let is_exec = matches!(&f.sig.mode, FnMode::Exec(_) | FnMode::Default);
            if !is_exec
                || f.sig.spec.requires.is_some()
                || names.contains(&format!("{}_requires", name))
            {
                continue;
            }
            let Some((signature, args)) = requires_fn_signature(&self.source, &f.sig) else {
                continue;
            };
            let Some((item_start, _)) = self.lines_of(f) else {
                continue;
            };
            let indent: String = self.source.text[item_start..]
                .chars()
                .take_while(|c| *c == ' ' || *c == '\t')
                .collect();
            self.trait_changes.push((
                item_start,
                0,
                format!(
                    "{i}/// What an implementation requires of a call to `{name}`. \
                     Automatically generated by `spec_infer`.\n\
                     {i}open spec fn {signature} {{\n{i}    true\n{i}}}\n\n",
                    i = indent,
                    name = name,
                    signature = signature
                ),
            ));
            // The clause goes before the method's other clauses, or else before its body or
            // the `;` that ends it.
            let spec = &f.sig.spec;
            let clauses = [
                spec.recommends.as_ref().and_then(|c| extent(c)),
                spec.ensures.as_ref().and_then(|c| extent(c)),
                spec.default_ensures.as_ref().and_then(|c| extent(c)),
                spec.returns.as_ref().and_then(|c| extent(c)),
                spec.decreases.as_ref().and_then(|c| extent(c)),
                spec.unwind.as_ref().and_then(|c| extent(c)),
            ];
            let clause =
                clauses.iter().flatten().map(|(start, _)| self.source.offset(*start)).min();
            let end = match (&f.default, &f.semi_token) {
                (Some(block), _) => self.source.offset(block.brace_token.span.open().start()),
                (None, Some(semi)) => self.source.offset(semi.span.start()),
                (None, None) => continue,
            };
            let at = clause.unwrap_or(end);
            let before = self.source.text[..at].trim_end().len();
            let after = if clause.is_some() { format!("{}    ", indent) } else { indent.clone() };
            self.trait_changes.push((
                before,
                at - before,
                format!(
                    "\n{i}    requires\n{i}        Self::{name}_requires({args}),\n{after}",
                    i = indent,
                    name = name,
                    args = args,
                    after = after
                ),
            ));
        }
    }

    /// Record a constant that has a value.
    fn constant(
        &mut self,
        item: &impl ToTokens,
        sig_start: &impl ToTokens,
        ident: &verus_syn::Ident,
        typ: &impl ToTokens,
        block: Option<&verus_syn::Block>,
        value: Option<&verus_syn::Expr>,
        semi: Option<&verus_syn::Token![;]>,
    ) {
        let (kind, body_open) = match (block, value, semi, extent(typ)) {
            (Some(block), _, _, _) => {
                (FnKind::ConstWithBlock, self.source.offset(block.brace_token.span.open().start()))
            }
            (None, Some(value), Some(semi), Some((_, type_end))) => {
                let Some((value_start, _)) = extent(value) else {
                    return;
                };
                let braced = matches!(value, verus_syn::Expr::Block(b)
                    if b.attrs.is_empty() && b.label.is_none());
                let kind = FnKind::ConstWithValue {
                    type_end: self.source.offset(type_end),
                    semi: self.source.offset(semi.span.start()),
                    braced,
                };
                (kind, self.source.offset(value_start))
            }
            _ => return,
        };
        self.found(item, sig_start, ident.to_string(), kind, (None, None, None), body_open);
    }

    /// The source text of `node`.
    fn text_of(&self, node: &impl ToTokens) -> String {
        match extent(node) {
            Some((start, end)) => {
                self.source.text[self.source.offset(start)..self.source.offset(end)].to_string()
            }
            None => String::new(),
        }
    }

    fn variant(&self, name: Option<String>, fields: &Fields) -> VariantLoc {
        let (fields, tuple) = match fields {
            Fields::Named(named) => (
                named
                    .named
                    .iter()
                    .map(|f| (f.ident.as_ref().unwrap().to_string(), self.text_of(&f.ty)))
                    .collect(),
                false,
            ),
            Fields::Unnamed(unnamed) => (
                unnamed
                    .unnamed
                    .iter()
                    .enumerate()
                    .map(|(i, f)| (i.to_string(), self.text_of(&f.ty)))
                    .collect(),
                true,
            ),
            Fields::Unit => (Vec::new(), false),
        };
        VariantLoc { name, fields, tuple }
    }

    /// Record the struct or enum `item`, named `ident`.
    fn datatype(
        &mut self,
        item: &impl ToTokens,
        ident: &verus_syn::Ident,
        generics: &verus_syn::Generics,
        variants: Vec<VariantLoc>,
    ) {
        let Some((first, last)) = extent(item) else {
            return;
        };
        let impl_generics = match (&generics.lt_token, &generics.gt_token) {
            (Some(lt), Some(gt)) => {
                let start = self.source.offset(lt.span.start());
                let end = self.source.offset(gt.span.end());
                self.source.text[start..end].to_string()
            }
            _ => String::new(),
        };
        let names: Vec<String> = generics
            .params
            .iter()
            .map(|p| match p {
                GenericParam::Lifetime(l) => l.lifetime.to_string(),
                GenericParam::Type(t) => t.ident.to_string(),
                GenericParam::Const(c) => c.ident.to_string(),
            })
            .collect();
        let type_generics =
            if names.is_empty() { String::new() } else { format!("<{}>", names.join(", ")) };
        let where_clause =
            generics.where_clause.as_ref().map(|w| self.text_of(w)).unwrap_or_default();
        self.structs.push(StructLoc {
            ident: ident.to_string(),
            first_line: first.line,
            last_line: last.line,
            end: self.source.offset(last),
            line_start: self.source.line_starts[first.line - 1],
            impl_generics,
            type_generics,
            where_clause,
            variants,
            helper_block: None,
        });
    }

    /// Record `i` if it is a block of helpers written by this tool.
    fn helper_block(&mut self, i: &verus_syn::ItemImpl) {
        let Some((first, _)) = extent(i) else {
            return;
        };
        let before = &self.source.text[..self.source.line_starts[first.line - 1]];
        if before.trim_end().lines().last().map(|l| l.trim()) != Some(HELPER_MARKER) {
            return;
        }
        let verus_syn::Type::Path(path) = &*i.self_ty else {
            return;
        };
        let Some(segment) = path.path.segments.last() else {
            return;
        };
        let names = i
            .items
            .iter()
            .filter_map(|item| match item {
                ImplItem::Fn(f) => Some(f.sig.ident.to_string()),
                _ => None,
            })
            .collect();
        let close = i.brace_token.span.close().start();
        self.helper_blocks.push((
            segment.ident.to_string(),
            self.source.line_starts[close.line - 1],
            names,
        ));
    }

    fn items(&mut self, items: &[Item]) {
        for item in items {
            match item {
                Item::Struct(s) => {
                    let variants = vec![self.variant(None, &s.fields)];
                    self.datatype(s, &s.ident, &s.generics, variants);
                }
                Item::Enum(e) => {
                    let variants = e
                        .variants
                        .iter()
                        .map(|v| self.variant(Some(v.ident.to_string()), &v.fields))
                        .collect();
                    self.datatype(e, &e.ident, &e.generics, variants);
                }
                Item::Fn(f) if f.semi_token.is_none() => {
                    // The signature starts at the visibility if there is one.
                    let mut sig_start = f.vis.to_token_stream();
                    sig_start.extend(f.sig.to_token_stream());
                    self.function(f, &sig_start, &f.sig, &f.block, FnKind::Fn, None);
                }
                Item::Const(c) => {
                    let mut sig_start = c.vis.to_token_stream();
                    sig_start.extend(c.mode.to_token_stream());
                    sig_start.extend(c.const_token.to_token_stream());
                    self.constant(
                        c,
                        &sig_start,
                        &c.ident,
                        &c.ty,
                        c.block.as_deref(),
                        c.expr.as_deref(),
                        c.semi_token.as_ref(),
                    );
                }
                Item::Mod(m) => {
                    if let Some((_, items)) = &m.content {
                        self.items(items);
                    }
                }
                Item::Impl(i) => {
                    self.helper_block(i);
                    for impl_item in i.items.iter() {
                        match impl_item {
                            ImplItem::Fn(f) if f.semi_token.is_none() => {
                                let mut sig_start = f.vis.to_token_stream();
                                sig_start.extend(f.sig.to_token_stream());
                                let requires_fn = match &i.trait_ {
                                    Some(_) => self.requires_fn(i, f),
                                    None => None,
                                };
                                self.function(
                                    f,
                                    &sig_start,
                                    &f.sig,
                                    &f.block,
                                    FnKind::Fn,
                                    requires_fn,
                                );
                            }
                            ImplItem::Const(c) => {
                                let mut sig_start = c.vis.to_token_stream();
                                sig_start.extend(c.mode.to_token_stream());
                                sig_start.extend(c.const_token.to_token_stream());
                                self.constant(
                                    c,
                                    &sig_start,
                                    &c.ident,
                                    &c.ty,
                                    c.block.as_deref(),
                                    c.expr.as_deref(),
                                    c.semi_token.as_ref(),
                                );
                            }
                            _ => {}
                        }
                    }
                }
                Item::Trait(t) => {
                    self.trait_requires(t);
                    for trait_item in t.items.iter() {
                        if let verus_syn::TraitItem::Fn(f) = trait_item {
                            if let Some(body) = &f.default {
                                self.function(f, &f.sig, &f.sig, body, FnKind::TraitDefault, None);
                            }
                        }
                    }
                }
                Item::Macro(m)
                    if m.mac.path.segments.last().is_some_and(|s| s.ident == "verus") =>
                {
                    let outside = std::mem::replace(&mut self.in_verus, true);
                    self.macro_body(m.mac.tokens.clone());
                    self.in_verus = outside;
                }
                _ => {}
            }
        }
    }

    /// How to write the spec function that gives the precondition of the method `f` of the
    /// trait implementation `i`.
    fn requires_fn(
        &self,
        i: &verus_syn::ItemImpl,
        f: &verus_syn::ImplItemFn,
    ) -> Option<RequiresFnLoc> {
        let (signature, _) = requires_fn_signature(&self.source, &f.sig)?;
        let name = format!("{}_requires", f.sig.ident);
        let existing = i.items.iter().find_map(|item| match item {
            ImplItem::Fn(other) if other.sig.ident == name => self.lines_of(other),
            _ => None,
        });
        Some(RequiresFnLoc { signature, item_line_start: self.lines_of(f)?.0, existing })
    }

    fn macro_body(&mut self, tokens: TokenStream) {
        if let Ok(file) = verus_syn::parse2::<verus_syn::File>(tokens) {
            self.items(&file.items);
        }
    }
}

/// Every function with a body in `text`, and every constant with a value and no
/// specification, including those inside `verus!` blocks, inline modules, `impl` blocks and
/// (for functions) `trait` blocks, in source order.
pub fn functions(text: &str) -> Result<Vec<FnLoc>, String> {
    let file = verus_syn::parse_file(text).map_err(|e| format!("could not parse source: {}", e))?;
    Ok(collect(text, &file).found)
}

fn collect<'a>(text: &'a str, file: &verus_syn::File) -> Collector<'a> {
    let mut collector = Collector {
        source: Source::new(text),
        found: Vec::new(),
        structs: Vec::new(),
        helper_blocks: Vec::new(),
        in_verus: false,
        trait_changes: Vec::new(),
    };
    collector.items(&file.items);
    collector
}

/// Every struct and enum in `text`, including those inside `verus!` blocks and inline
/// modules, in source order.
pub fn structs(text: &str) -> Result<Vec<StructLoc>, String> {
    let file = verus_syn::parse_file(text).map_err(|e| format!("could not parse source: {}", e))?;
    let collector = collect(text, &file);
    let mut structs = collector.structs;
    for s in structs.iter_mut() {
        s.helper_block = collector
            .helper_blocks
            .iter()
            .find(|(ident, _, _)| *ident == s.ident)
            .map(|(_, close, names)| (*close, names.clone()));
    }
    Ok(structs)
}

/// `text` with a precondition for each exec method `m` of each trait in a `verus!` block that
/// has none: a spec function `m_requires` of the trait, which is `true` unless an
/// implementation says otherwise, and a `requires` clause of `m` that calls it. Verus takes
/// the preconditions of an implementation's methods from the trait, so this is how an
/// implementation can have its own.
pub fn add_trait_requires(text: &str) -> Result<String, String> {
    let file = verus_syn::parse_file(text).map_err(|e| format!("could not parse source: {}", e))?;
    let mut changes = collect(text, &file).trait_changes;
    changes.sort_by_key(|(offset, _, _)| std::cmp::Reverse(*offset));
    let mut out = text.to_string();
    for (offset, remove, replacement) in changes {
        out.replace_range(offset..offset + remove, &replacement);
    }
    Ok(out)
}

/// The text of one helper, indented by `indent`.
fn helper_text(loc: &StructLoc, helper: &Helper, indent: &str) -> Option<String> {
    let variant = loc.variants.iter().find(|v| v.name == helper.variant)?;
    Some(match &helper.field {
        Some(field) => {
            let (_, typ) = variant.fields.iter().find(|(name, _)| name == field)?;
            let (what, value) = match &variant.name {
                Some(v) => (format!("`{}` of `{}`", field, v), format!("self->{}_{}", v, field)),
                None => (format!("`{}`", field), format!("self.{}", field)),
            };
            let (doc, attribute, typ, value) = match helper.reference {
                None => (format!("The field {}.", what), "", typ.as_str(), value),
                Some(false) => (
                    format!("The value that the field {} points to.", what),
                    "",
                    reference_target(typ)?,
                    format!("*{}", value),
                ),
                Some(true) => (
                    format!("The final value that the field {} points to.", what),
                    "#[verifier::prophetic]\n",
                    reference_target(typ)?,
                    format!("*final({})", value),
                ),
            };
            let attribute = if attribute.is_empty() {
                String::new()
            } else {
                format!("{}{}", indent, attribute)
            };
            format!(
                "{i}/// {doc} Automatically generated by `spec_infer`.\n\
                 {attribute}\
                 {i}pub {publish} spec fn {name}(&self) -> {typ} {{\n\
                 {i}    {value}\n\
                 {i}}}\n",
                i = indent,
                doc = doc,
                attribute = attribute,
                name = helper.name,
                publish = publish(helper),
                typ = typ,
                value = value
            )
        }
        None => {
            // A tuple's fields have no names to use for the parameters.
            let param =
                |name: &String| if variant.tuple { format!("f{}", name) } else { name.clone() };
            let params: Vec<String> = variant
                .fields
                .iter()
                .map(|(name, typ)| format!("{}: {}", param(name), typ))
                .collect();
            let names: Vec<String> = variant.fields.iter().map(|(name, _)| param(name)).collect();
            let constructor = match &variant.name {
                Some(v) => format!("Self::{}", v),
                None => "Self".to_string(),
            };
            let value = match (variant.fields.is_empty(), variant.tuple) {
                (true, _) => constructor,
                (false, true) => format!("{}({})", constructor, names.join(", ")),
                (false, false) => format!("{} {{ {} }}", constructor, names.join(", ")),
            };
            format!(
                "{i}/// A value with the given fields. Automatically generated by `spec_infer`.\n\
                 {i}pub {publish} spec fn {name}({params}) -> Self {{\n\
                 {i}    {value}\n\
                 {i}}}\n",
                i = indent,
                name = helper.name,
                publish = publish(helper),
                params = params.join(", "),
                value = value
            )
        }
    })
}

/// Where and what to insert so that the struct at `loc` has each of `helpers` that it does not
/// have yet: (byte offset, text). `None` if nothing is missing. An error if a helper names a
/// field the struct does not have.
pub fn helpers_insertion(
    text: &str,
    loc: &StructLoc,
    helpers: &[Helper],
) -> Result<Option<(usize, String)>, String> {
    let existing: &[String] = match &loc.helper_block {
        Some((_, names)) => names,
        None => &[],
    };
    let mut missing: Vec<&Helper> = Vec::new();
    for helper in helpers {
        if !existing.contains(&helper.name) && !missing.contains(&helper) {
            missing.push(helper);
        }
    }
    if missing.is_empty() {
        return Ok(None);
    }
    let indent: String =
        text[loc.line_start..].chars().take_while(|c| *c == ' ' || *c == '\t').collect();
    let inner = format!("{}    ", indent);
    let mut functions: Vec<String> = Vec::new();
    for helper in missing {
        let Some(function) = helper_text(loc, helper, &inner) else {
            return Err(format!(
                "the type {} has no variant {:?} with field {:?}",
                loc.ident, helper.variant, helper.field
            ));
        };
        functions.push(function);
    }
    Ok(Some(match &loc.helper_block {
        Some((close_line, _)) => (*close_line, format!("\n{}", functions.join("\n"))),
        None => {
            let where_clause = if loc.where_clause.is_empty() {
                String::new()
            } else {
                format!(" {}", loc.where_clause)
            };
            (
                loc.end,
                format!(
                    "\n\n{i}{marker}\n{i}impl{ig} {name}{tg}{w} {{\n{functions}{i}}}",
                    i = indent,
                    marker = HELPER_MARKER,
                    ig = loc.impl_generics,
                    name = loc.ident,
                    tg = loc.type_generics,
                    w = where_clause,
                    functions = functions.join("\n")
                ),
            )
        }
    }))
}

/// The clauses to insert into one function's signature.
#[derive(Clone, Debug, Default)]
pub struct Clauses {
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub returns: Option<String>,
    /// The name to give the return value, when a clause refers to it.
    pub ret_name: Option<String>,
    /// For a method of a trait implementation: whether `requires` is written as the body of
    /// the spec function that the trait has for the method's precondition. With no `requires`
    /// the implementation has no such function of its own, and the trait's `true` holds.
    pub requires_in_fn: bool,
}

impl Clauses {
    pub fn is_empty(&self) -> bool {
        self.requires.is_empty() && self.ensures.is_empty() && self.returns.is_none()
    }
}

impl FnLoc {
    /// Whether the function is a method of a trait implementation for which the spec
    /// function that gives its precondition can be written.
    pub fn has_requires_fn(&self) -> bool {
        self.requires_fn.is_some()
    }
}

const GENERATED: &str = "Automatically generated by `spec_infer`.";

impl RequiresFnLoc {
    /// The change that makes `body` the body of the spec function, described by `doc`, in
    /// `text`; or for no `body`, the change that removes the function. A function that the
    /// tool did not write stays as it is unless `replace_any`.
    fn change(
        &self,
        text: &str,
        indent: &str,
        doc: &str,
        body: Option<&str>,
        replace_any: bool,
    ) -> Option<(usize, usize, String)> {
        let function = body.map(|body| {
            format!(
                "{i}/// {doc} {GENERATED}\n{i}open spec fn {signature} {{\n{i}    {body}\n{i}}}\n",
                i = indent,
                signature = self.signature,
            )
        });
        match (self.existing, function) {
            (Some((start, end)), _) if !replace_any && !text[start..end].contains(GENERATED) => {
                None
            }
            (Some((start, end)), Some(function)) => Some((start, end - start, function)),
            (Some((start, end)), None) => {
                // The blank line after it goes too.
                let end = if text[end..].starts_with('\n') { end + 1 } else { end };
                Some((start, end - start, String::new()))
            }
            (None, Some(function)) => Some((self.item_line_start, 0, function + "\n")),
            (None, None) => None,
        }
    }
}

/// `text` with, for each given method of a trait implementation, the spec function that gives
/// its precondition saying `false`: the precondition is not known, so nothing can be shown to
/// call the method. A function there that the tool did not write stays as it is.
pub fn unknown_requires(text: &str, methods: &[FnLoc]) -> String {
    let mut changes: Vec<(usize, usize, String)> = Vec::new();
    for loc in methods {
        let Some(requires_fn) = &loc.requires_fn else {
            continue;
        };
        let indent: String =
            text[loc.sig_line_start..].chars().take_while(|c| *c == ' ' || *c == '\t').collect();
        let doc = format!(
            "What this implementation requires of a call to `{}` could not be inferred.",
            loc.ident
        );
        changes.extend(requires_fn.change(text, &indent, &doc, Some("false"), false));
    }
    changes.sort_by_key(|(offset, _, _)| std::cmp::Reverse(*offset));
    let mut out = text.to_string();
    for (offset, remove, replacement) in changes {
        out.replace_range(offset..offset + remove, &replacement);
    }
    out
}

/// Insert `clauses` into each given function's signature in `text`.
pub fn insert_clauses(text: &str, edits: &[(FnLoc, Clauses)]) -> String {
    insert_clauses_and_text(text, edits, &[])
}

/// Insert `clauses` into each given function's signature in `text`, and each of `insertions`
/// (byte offset in `text`, text to insert there).
pub fn insert_clauses_and_text(
    text: &str,
    edits: &[(FnLoc, Clauses)],
    insertions: &[(usize, String)],
) -> String {
    // (offset, length to remove, replacement), applied from the end of the file backwards
    let mut changes: Vec<(usize, usize, String)> =
        insertions.iter().map(|(offset, text)| (*offset, 0, text.clone())).collect();
    for (loc, clauses) in edits {
        let sig_line = &text[loc.sig_line_start..];
        let indent: String = sig_line.chars().take_while(|c| *c == ' ' || *c == '\t').collect();
        // The precondition of a trait implementation's method is the body of a spec function.
        // One left from when the precondition was not known is replaced or removed.
        let mut requires: &[String] = &clauses.requires;
        if let (true, Some(requires_fn)) = (clauses.requires_in_fn, &loc.requires_fn) {
            let body = match requires {
                [] => None,
                [one] => Some(one.clone()),
                many => {
                    let parts: Vec<String> = many.iter().map(|c| format!("({})", c)).collect();
                    Some(parts.join(&format!("\n{}    && ", indent)))
                }
            };
            let doc = format!("What this implementation requires of a call to `{}`.", loc.ident);
            let known = body.is_some();
            changes.extend(requires_fn.change(text, &indent, &doc, body.as_deref(), known));
            requires = &[];
        }
        if requires.is_empty() && clauses.ensures.is_empty() && clauses.returns.is_none() {
            continue;
        }
        if let (Some(ret_name), Some((start, end))) = (&clauses.ret_name, loc.unnamed_ret_type) {
            changes.push((start, end - start, format!("({}: {})", ret_name, &text[start..end])));
        }
        let mut block = String::new();
        let mut section = |keyword: &str, lines: &[String]| {
            if !lines.is_empty() {
                block.push_str(&format!("\n{}    {}", indent, keyword));
                for line in lines {
                    block.push_str(&format!("\n{}        {},", indent, line));
                }
            }
        };
        // A signature that has a `requires` clause gets the conditions added to it.
        if let (Some(end), false) = (loc.requires_end, requires.is_empty()) {
            let lines: Vec<String> =
                requires.iter().map(|line| format!(",\n{}        {}", indent, line)).collect();
            changes.push((end, 0, lines.concat()));
            requires = &[];
        }
        section("requires", requires);
        let ensures = if loc.kind == FnKind::TraitDefault { "default_ensures" } else { "ensures" };
        section(ensures, &clauses.ensures);
        section("returns", clauses.returns.as_slice());
        block.push_str(&format!("\n{}", indent));
        match loc.kind {
            // `const X: T = value;` becomes `const X: T ensures .. { value }`.
            FnKind::ConstWithValue { type_end, semi, braced } => {
                if !braced {
                    block.push_str(&format!("{{\n{}    ", indent));
                }
                changes.push((type_end, loc.body_open - type_end, block));
                let close = if braced { String::new() } else { format!("\n{}}}", indent) };
                changes.push((semi, 1, close));
            }
            _ => {
                // Replace the whitespace between the signature and `{`.
                let before = text[..loc.body_open].trim_end().len();
                changes.push((before, loc.body_open - before, block));
            }
        }
    }
    changes.sort_by_key(|(offset, _, _)| std::cmp::Reverse(*offset));
    let mut out = text.to_string();
    for (offset, remove, replacement) in changes {
        out.replace_range(offset..offset + remove, &replacement);
    }
    out
}
