//! The cfg `verus_keep_ghost_body` in the crate's own source.
//!
//! The verification pass sets this cfg and the erasure pass, which builds the binary with
//! `--compile`, does not. Code under `cfg(verus_keep_ghost_body)` is therefore verified and not
//! compiled, and code under its negation is compiled and not verified. Verus's own macros emit
//! the cfg for ghost code; their output is not in the crate's files. `findings` scans the local
//! crate's source files with rustc's lexer (comments and string literals do not count; raw
//! identifiers and NFC normalization are compared as rustc does).
//!
//! Assumption: an identifier in a cfg of the crate comes from the local crate's source text,
//! from a `macro_rules!` copy of its tokens, or from a proc macro (outside Verus's guarantees).
//! Macros of other crates are not covered. The unstable feature `macro_metavar_expr_concat` can
//! build an identifier in a `macro_rules!` body, so `findings` reports crates that enable it.
//!
//! The allowed form (`allowed_ghost_field`) is the one of the attribute syntax for ghost fields:
//! `#[cfg(verus_keep_ghost_body)]` on a named struct field, outside macro invocations and
//! definitions, whose type is `Ghost<_>` or `Tracked<_>` and implements every auto trait. Both
//! types hold only a `PhantomData`, so the struct without the field has the same values, size
//! and drop behavior, and with every auto trait implemented by the field's type, the struct
//! implements the same auto traits in both passes (otherwise a trait method call can resolve to
//! another impl in the erasure pass). Code that names the field is erased or does not compile
//! in the erasure pass. Of rustc's derives, only `Clone`, `Copy` and `Debug` compile for such a
//! field.

use crate::verus_items::{BuiltinTypeItem, VerusItem, VerusItems};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::LocalDefId;
use rustc_infer::infer::TyCtxtInferExt;
use rustc_lexer::TokenKind;
use rustc_middle::ty::{TyCtxt, TyKind};
use rustc_span::{BytePos, FileName, Span};
use rustc_trait_selection::infer::InferCtxtExt;
use std::collections::HashMap;

/// A token of a source file, without whitespace and comments
struct Tok {
    kind: TokenKind,
    lo: usize,
    len: usize,
    /// Is the token inside a macro invocation or definition, or inside an attribute?
    in_macro_or_attr: bool,
}

/// The kinds of delimited groups that `tokens` tracks
#[derive(Clone, Copy, PartialEq)]
enum Group {
    Plain,
    /// the brackets of an attribute (`#[..]`, `#![..]`)
    Attr,
    /// the input of a macro invocation, or a macro definition (`macro_rules!`, `macro`)
    Macro,
    /// the parameters of a `macro` definition (its body follows)
    MacroParams,
}

/// The tokens of `src`, with whether each is inside a macro invocation or definition, or an
/// attribute. (A group is taken as a macro's when an identifier and `!` precede it, or
/// `macro_rules`, `!` and an identifier, or `macro` and an identifier; taking too many groups as
/// macros only rejects more.)
fn tokens(src: &str, start: usize) -> Vec<Tok> {
    let mut out: Vec<Tok> = vec![];
    let mut stack: Vec<Group> = vec![];
    let mut last_closed = Group::Plain;
    let mut pos = start;
    for token in rustc_lexer::tokenize(&src[start..], rustc_lexer::FrontmatterAllowed::Yes) {
        let len = token.len as usize;
        let lo = pos;
        pos += len;
        if matches!(
            token.kind,
            TokenKind::Whitespace
                | TokenKind::LineComment { .. }
                | TokenKind::BlockComment { .. }
                | TokenKind::Frontmatter { .. }
        ) {
            continue;
        }
        let is_ident = |t: &Tok, s: Option<&str>| {
            matches!(t.kind, TokenKind::Ident | TokenKind::RawIdent)
                && s.is_none_or(|s| &src[t.lo..t.lo + t.len] == s)
        };
        let n = out.len();
        let back = |k: usize| if n >= k { Some(&out[n - k]) } else { None };
        let in_macro_or_attr = stack.iter().any(|g| *g != Group::Plain);
        match token.kind {
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                let b1 = back(1);
                let b2 = back(2);
                let b3 = back(3);
                let group = if token.kind == TokenKind::OpenBracket
                    && (b1.is_some_and(|t| t.kind == TokenKind::Pound)
                        || (b1.is_some_and(|t| t.kind == TokenKind::Bang)
                            && b2.is_some_and(|t| t.kind == TokenKind::Pound)))
                {
                    Group::Attr
                } else if b1.is_some_and(|t| t.kind == TokenKind::Bang)
                    && b2.is_some_and(|t| is_ident(t, None))
                {
                    Group::Macro
                } else if b1.is_some_and(|t| is_ident(t, None))
                    && b2.is_some_and(|t| t.kind == TokenKind::Bang)
                    && b3.is_some_and(|t| is_ident(t, None))
                {
                    Group::Macro
                } else if b1.is_some_and(|t| is_ident(t, None))
                    && b2.is_some_and(|t| is_ident(t, Some("macro")))
                {
                    if token.kind == TokenKind::OpenParen {
                        Group::MacroParams
                    } else {
                        Group::Macro
                    }
                } else if token.kind == TokenKind::OpenBrace
                    && b1.is_some_and(|t| t.kind == TokenKind::CloseParen)
                    && last_closed == Group::MacroParams
                {
                    Group::Macro
                } else {
                    Group::Plain
                };
                stack.push(group);
            }
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                last_closed = stack.pop().unwrap_or(Group::Plain);
            }
            _ => {}
        }
        out.push(Tok { kind: token.kind, lo, len, in_macro_or_attr });
    }
    out
}

/// What `findings` reports
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Finding {
    /// The identifier `verus_keep_ghost_body`, not in the allowed form
    Cfg,
    /// A source file without source text, which cannot be scanned
    UnreadableFile,
    /// The feature `macro_metavar_expr_concat`
    ConcatFeature,
}

/// The spans in the crate that the module comment rejects: the identifiers
/// `verus_keep_ghost_body` in the crate's own source files that are not in the allowed form,
/// source files that cannot be scanned, and the feature `macro_metavar_expr_concat`
pub(crate) fn findings<'tcx>(tcx: TyCtxt<'tcx>, verus_items: &VerusItems) -> Vec<(Span, Finding)> {
    let mut spans = vec![];
    let concat = rustc_span::Symbol::intern("macro_metavar_expr_concat");
    for (feature, span) in tcx.features().enabled_features_iter_stable_order() {
        if feature == concat {
            spans.push((span, Finding::ConcatFeature));
        }
    }
    let name = rustc_span::Symbol::intern("verus_keep_ghost_body");
    // the named fields of the crate's structs, by the position of the field's name
    let mut fields: Option<HashMap<(BytePos, BytePos), LocalDefId>> = None;
    // (the source map's lock is released before the queries below, which may load files)
    let files: Vec<_> = tcx
        .sess
        .source_map()
        .files()
        .iter()
        .filter(|sf| {
            // (the command line is trusted)
            sf.cnum == rustc_span::def_id::LOCAL_CRATE
                && !matches!(sf.name, FileName::CliCrateAttr(_) | FileName::CfgSpec(_))
        })
        .cloned()
        .collect();
    for sf in files.iter() {
        let Some(src) = &sf.src else {
            spans.push((Span::with_root_ctxt(sf.start_pos, sf.start_pos), Finding::UnreadableFile));
            continue;
        };
        let start = rustc_lexer::strip_shebang(src).unwrap_or(0);
        let toks = tokens(src, start);
        let span_of = |t: &Tok| {
            let lo = sf.start_pos + BytePos(t.lo as u32);
            Span::with_root_ctxt(lo, lo + BytePos(t.len as u32))
        };
        for (i, t) in toks.iter().enumerate() {
            let text = &src[t.lo..t.lo + t.len];
            let ident = match t.kind {
                TokenKind::Ident => Some(text),
                TokenKind::RawIdent => text.strip_prefix("r#"),
                _ => None,
            };
            if !ident.is_some_and(|t| rustc_parse::lexer::nfc_normalize(t) == name) {
                continue;
            }
            let field_name = allowed_attr_position(src, &toks, i);
            let fields = fields.get_or_insert_with(|| named_struct_fields(tcx));
            let allowed = field_name
                .and_then(|f| fields.get(&(span_of(&toks[f]).lo(), span_of(&toks[f]).hi())))
                .is_some_and(|field| allowed_ghost_field(tcx, verus_items, *field));
            if !allowed {
                spans.push((span_of(t), Finding::Cfg));
            }
        }
    }
    spans
}

/// If the identifier `toks[i]` is in `#[cfg(<it>)]` outside macro invocations, macro
/// definitions and other attributes, followed by (other outer attributes, a visibility and) the
/// name of a field and `:`, the index of the field's name
fn allowed_attr_position(src: &str, toks: &[Tok], i: usize) -> Option<usize> {
    let text = |t: &Tok| &src[t.lo..t.lo + t.len];
    let kind = |k: usize| toks.get(k).map(|t| t.kind);
    if i < 4
        || kind(i - 4) != Some(TokenKind::Pound)
        || kind(i - 3) != Some(TokenKind::OpenBracket)
        || !(kind(i - 2) == Some(TokenKind::Ident) && text(&toks[i - 2]) == "cfg")
        || kind(i - 1) != Some(TokenKind::OpenParen)
        || kind(i + 1) != Some(TokenKind::CloseParen)
        || kind(i + 2) != Some(TokenKind::CloseBracket)
        || toks[i - 4].in_macro_or_attr
    {
        return None;
    }
    let mut k = i + 3;
    // other outer attributes
    while kind(k) == Some(TokenKind::Pound) && kind(k + 1) == Some(TokenKind::OpenBracket) {
        let mut depth = 0usize;
        k += 1;
        loop {
            match kind(k)? {
                TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => depth += 1,
                TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                    depth -= 1;
                    if depth == 0 {
                        k += 1;
                        break;
                    }
                }
                _ => {}
            }
            k += 1;
        }
    }
    // a visibility
    if kind(k) == Some(TokenKind::Ident) && text(&toks[k]) == "pub" {
        k += 1;
        if kind(k) == Some(TokenKind::OpenParen) {
            while kind(k)? != TokenKind::CloseParen {
                k += 1;
            }
            k += 1;
        }
    }
    let is_name = matches!(kind(k), Some(TokenKind::Ident | TokenKind::RawIdent));
    if is_name && kind(k + 1) == Some(TokenKind::Colon) && kind(k + 2) != Some(TokenKind::Colon) {
        Some(k)
    } else {
        None
    }
}

/// The named fields of the local crate's structs, by the position of their names
fn named_struct_fields<'tcx>(tcx: TyCtxt<'tcx>) -> HashMap<(BytePos, BytePos), LocalDefId> {
    let mut map = HashMap::new();
    for item in tcx.hir_crate_items(()).free_items() {
        let def_id = item.owner_id.def_id;
        if tcx.def_kind(def_id) != DefKind::Struct {
            continue;
        }
        let variant = tcx.adt_def(def_id).non_enum_variant();
        if variant.ctor.is_some() {
            continue;
        }
        for field in variant.fields.iter() {
            let field = field.did.expect_local();
            if let Some(span) = tcx.def_ident_span(field) {
                map.insert((span.lo(), span.hi()), field);
            }
        }
    }
    map
}

/// Is the struct field `field`'s type `Ghost<_>` or `Tracked<_>`, implementing every auto trait
/// in the struct's typing environment?
fn allowed_ghost_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    field: LocalDefId,
) -> bool {
    let ty = tcx.type_of(field).instantiate_identity().skip_norm_wip();
    let TyKind::Adt(adt, _) = ty.kind() else {
        return false;
    };
    if !matches!(
        verus_items.id_to_name.get(&adt.did()),
        Some(VerusItem::BuiltinType(BuiltinTypeItem::Ghost | BuiltinTypeItem::Tracked))
    ) {
        return false;
    }
    let parent = tcx.local_parent(field);
    let param_env = tcx.param_env(parent);
    let infcx = tcx.infer_ctxt().build(rustc_middle::ty::TypingMode::non_body_analysis());
    // (`Freeze`, `Send`, `Sync`, `Unpin`, `UnwindSafe`, `RefUnwindSafe`, and any other auto
    // trait in the crate graph)
    tcx.all_traits_including_private()
        .filter(|t| tcx.trait_is_auto(*t))
        .all(|t| infcx.type_implements_trait(t, [ty], param_env).must_apply_modulo_regions())
}
