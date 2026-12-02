//! Locating functions in Verus source and inserting specification clauses.

use proc_macro2::{LineColumn, TokenStream};
use quote::ToTokens;
use verus_syn::{ImplItem, Item, ReturnType, Signature};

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

    fn items(&mut self, items: &[Item]) {
        for item in items {
            match item {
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
    let mut collector = Collector { source: Source::new(text), found: Vec::new() };
    collector.items(&file.items);
    Ok(collector.found)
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
    // (offset, length to remove, replacement), applied from the end of the file backwards
    let mut changes: Vec<(usize, usize, String)> = Vec::new();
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
