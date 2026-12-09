//! Locating functions in Verus source and inserting specification clauses.

use proc_macro2::{LineColumn, TokenStream};
use quote::ToTokens;
use verus_syn::{Fields, GenericParam, ImplItem, Item, ReturnType, Signature};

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

/// Where one function is in a source file.
#[derive(Clone, Debug)]
pub struct FnLoc {
    pub ident: String,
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
    /// Byte offset of the `{` that opens the body.
    body_open: usize,
    /// Byte offset of the start of the signature's line.
    sig_line_start: usize,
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
}

impl<'a> Collector<'a> {
    fn function(
        &mut self,
        item: &impl ToTokens,
        sig_start: &impl ToTokens,
        sig: &Signature,
        body: &verus_syn::Block,
    ) {
        let (Some((first, last)), Some((sig_first, _))) = (extent(item), extent(sig_start)) else {
            return;
        };
        let unnamed_ret_type = match &sig.output {
            ReturnType::Type(_, _, None, typ) => {
                extent(typ).map(|(start, end)| (self.source.offset(start), self.source.offset(end)))
            }
            _ => None,
        };
        let ident = sig.ident.to_string();
        let ordinal = self.found.iter().filter(|f| f.ident == ident).count();
        self.found.push(FnLoc {
            ident,
            ordinal,
            sig_line: sig_first.line,
            first_line: first.line,
            last_line: last.line,
            unnamed_ret_type,
            body_open: self.source.offset(body.brace_token.span.open().start()),
            sig_line_start: self.source.line_starts[sig_first.line - 1],
        });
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
                    self.function(f, &sig_start, &f.sig, &f.block);
                }
                Item::Mod(m) => {
                    if let Some((_, items)) = &m.content {
                        self.items(items);
                    }
                }
                Item::Impl(i) => {
                    self.helper_block(i);
                    for impl_item in i.items.iter() {
                        if let ImplItem::Fn(f) = impl_item {
                            if f.semi_token.is_none() {
                                let mut sig_start = f.vis.to_token_stream();
                                sig_start.extend(f.sig.to_token_stream());
                                self.function(f, &sig_start, &f.sig, &f.block);
                            }
                        }
                    }
                }
                Item::Macro(m)
                    if m.mac.path.segments.last().is_some_and(|s| s.ident == "verus") =>
                {
                    self.macro_body(m.mac.tokens.clone());
                }
                _ => {}
            }
        }
    }

    fn macro_body(&mut self, tokens: TokenStream) {
        if let Ok(file) = verus_syn::parse2::<verus_syn::File>(tokens) {
            self.items(&file.items);
        }
    }
}

/// Every function with a body in `text`, including those inside `verus!` blocks, inline
/// modules and `impl` blocks, in source order.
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
}

impl Clauses {
    pub fn is_empty(&self) -> bool {
        self.requires.is_empty() && self.ensures.is_empty() && self.returns.is_none()
    }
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
        if clauses.is_empty() {
            continue;
        }
        if let (Some(ret_name), Some((start, end))) = (&clauses.ret_name, loc.unnamed_ret_type) {
            changes.push((start, end - start, format!("({}: {})", ret_name, &text[start..end])));
        }
        let sig_line = &text[loc.sig_line_start..];
        let indent: String = sig_line.chars().take_while(|c| *c == ' ' || *c == '\t').collect();
        let mut block = String::new();
        let mut section = |keyword: &str, lines: &[String]| {
            if !lines.is_empty() {
                block.push_str(&format!("\n{}    {}", indent, keyword));
                for line in lines {
                    block.push_str(&format!("\n{}        {},", indent, line));
                }
            }
        };
        section("requires", &clauses.requires);
        section("ensures", &clauses.ensures);
        section("returns", clauses.returns.as_slice());
        block.push_str(&format!("\n{}", indent));
        // Replace the whitespace between the signature and `{`.
        let before = text[..loc.body_open].trim_end().len();
        changes.push((before, loc.body_open - before, block));
    }
    changes.sort_by_key(|(offset, _, _)| std::cmp::Reverse(*offset));
    let mut out = text.to_string();
    for (offset, remove, replacement) in changes {
        out.replace_range(offset..offset + remove, &replacement);
    }
    out
}
